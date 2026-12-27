import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def s41596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114816699) (lf 57349) (lf 57349)) (node (lf 18144022421519) (lf 1144021517937393688) (lf 18144022421519) (lf 18144022421519)) (node (lf 16443154597) (lf 7822176177757792567324) (lf 16443154597) (lf 16443154597)) (node (lf 1531274456545771588) (lf 1112511167710609488) (lf 1531274456545771588) (lf 1531274456545771588))) (node (node (lf 92919001325701) (lf 3211535) (lf 92919001325701) (lf 92919001325701)) (node (lf 123705863905425) (lf 1008913530592428078) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738221977645) (lf 1035913684256079900) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725987057693) (lf 87970325725196) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 7674638247921714299016) (lf 3506497) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 26940786663461) (lf 1144037463741677664) (lf 26940786663461) (lf 26940786663461)) (node (lf 11806208975238779568160) (lf 7379562422871689527354) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1843409) (lf 103364428267546) (lf 1843409) (lf 1843409))) (node (node (lf 12416393353) (lf 3391859) (lf 12416393353) (lf 12416393353)) (node (lf 97318524477583) (lf 1026926277821235264) (lf 97318524477583) (lf 97318524477583)) (node (lf 745483) (lf 1112492472791433248) (lf 745483) (lf 745483)) (node (lf 202317723467824) (lf 8191291214212866113584) (lf 202317723467824) (lf 202317723467824)))) (node (node (node (lf 1335431) (lf 16980353213) (lf 1335431) (lf 1335431)) (node (lf 105014166282395) (lf 878294296917508126) (lf 105014166282395) (lf 105014166282395)) (node (lf 2023615) (lf 6641611578635998052380) (lf 2023615) (lf 2023615)) (node (lf 1761367) (lf 7674476113383164837896) (lf 1761367) (lf 1761367))) (node (node (lf 1206988891270258698) (lf 3277083) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1859747) (lf 1144021519816441908) (lf 1859747) (lf 1859747)) (node (lf 103916399665309) (lf 1008893186003435550) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298167940976408625308) (lf 9395814412) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 12147990675) (lf 3244363) (lf 12147990675) (lf 12147990675)) (node (lf 97318121808009) (lf 1080947483117223960) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953526449) (lf 1080987063925211232) (lf 12953526449) (lf 12953526449)) (node (lf 15369789605) (lf 792721500045443104) (lf 15369789605) (lf 15369789605))) (node (node (lf 85232590957989897410068490) (lf 3391869) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11215908654132681343016) (lf 6346382606463792283672) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832738501) (lf 1112510065246175268) (lf 14832738501) (lf 14832738501)) (node (lf 2056439) (lf 999906875724578884) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221568645) (lf 16980517089) (lf 13221568645) (lf 13221568645)) (node (lf 8191210140627843104918) (lf 878296496611885096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526453) (lf 8855274910680699322396) (lf 12953526453) (lf 12953526453)) (node (lf 15101141145) (lf 7231916385199915925512) (lf 15101141145) (lf 15101141145))) (node (node (lf 87420906365063) (lf 3408169) (lf 87420906365063) (lf 87420906365063)) (node (lf 99517145063587) (lf 1026927930309902400) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808194401697964) (lf 9298113868637915480104) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202699579551) (lf 8191147080333092323342) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 2080579607) (lf 3408215) (lf 2080579607) (lf 2080579607)) (node (lf 102266259734690) (lf 1144000076923781148) (lf 102266259734690) (lf 102266259734690)) (node (lf 11953940565910645915652) (lf 1112510063367127048) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175112393) (lf 8117504229121800667168) (lf 16175112393) (lf 16175112393))) (node (node (lf 51131384569883) (lf 107213659177000) (lf 51131384569883) (lf 51131384569883)) (node (lf 132503030833321) (lf 6641611576436974796824) (lf 132503030833321) (lf 132503030833321)) (node (lf 14027448463) (lf 882808885621522483) (lf 14027448463) (lf 14027448463)) (node (lf 7852564565) (lf 122059750096976) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 10625756950164884652056) (lf 878307491996762156) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 138001394393243) (lf 9298113862040845713436) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967087323) (lf 8191345235418162102280) (lf 14967087323) (lf 14967087323))) (node (node (lf 114908697059465) (lf 3408183) (lf 114908697059465) (lf 114908697059465)) (node (lf 1368103) (lf 1026937276360065108) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 9298167914032467279916) (lf 12953575599) (lf 12953575599)) (node (lf 15101321437) (lf 122055320911886) (lf 15101321437) (lf 15101321437))) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (node (lf 12684992653) (lf 837764098355052588) (lf 12684992653) (lf 12684992653)) (node (lf 1477220814650114056) (lf 135799216062478) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8523751531) (lf 8191291207615796346916) (lf 8523751531) (lf 8523751531))) (node (node (lf 10805813389) (lf 138551552508028) (lf 10805813389) (lf 10805813389)) (node (lf 417827) (lf 6420178592157042720796) (lf 417827) (lf 417827)) (node (lf 132505178546321) (lf 13153894451) (lf 132505178546321) (lf 132505178546321)) (lf 2023655)))) (node (node (node (node (lf 548869) (lf 68727731888189) (lf 548869) (lf 548869)) (node (lf 52231030448159) (lf 878300893853155356) (lf 52231030448159) (lf 52231030448159)) (node (lf 516135) (lf 9297915703657241051164) (lf 516135) (lf 516135)) (node (lf 14832804051) (lf 16577593424) (lf 14832804051) (lf 14832804051))) (node (node (lf 6198790635083801870468) (lf 3326223) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8264866511433774596240) (lf 107214061633582) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723839311901) (lf 1134992876326813724) (lf 68723839311901) (lf 68723839311901)) (node (lf 12839492374438441861148) (lf 8117360102938608271372) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 1204243) (lf 3195205) (lf 1204243) (lf 1204243)) (node (lf 26940786647049) (lf 1144039662764933220) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691421873) (lf 8412616123096857378880) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913040483) (lf 107762474844186) (lf 6913040483) (lf 6913040483))) (node (node (lf 10805780617) (lf 3539315) (lf 10805780617) (lf 10805780617)) (node (lf 855780697969049742) (lf 1144019868133081152) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1794253) (lf 1112510064977739808) (lf 1794253) (lf 1794253)) (node (lf 16174948529) (lf 122057602613296) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 1597603) (lf 8523604031) (lf 1597603) (lf 1597603)) (node (lf 105014166282383) (lf 878304192522305566) (lf 105014166282383) (lf 105014166282383)) (node (lf 9076653869361316282518) (lf 7822203199355556839452) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967038163) (lf 8117206978352254140424) (lf 14967038163) (lf 14967038163))) (node (node (lf 112711552868493) (lf 3440927) (lf 112711552868493) (lf 112711552868493)) (node (lf 55528357404707) (lf 963877535123947578) (lf 55528357404707) (lf 55528357404707)) (node (lf 139100906021021) (lf 8855211866882985787432) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332690001951) (lf 122055186694156) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 12147957893) (lf 3178833) (lf 12147957893) (lf 12147957893)) (node (lf 11342749833) (lf 774704907478728732) (lf 11342749833) (lf 11342749833)) (node (lf 1597507) (lf 806234502379896840) (lf 1597507) (lf 1597507)) (node (lf 1099004218327990436) (lf 7231970441589584003104) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 120409073901723) (lf 3359103) (lf 120409073901723) (lf 120409073901723)) (node (lf 11216124835161333661736) (lf 6198817661073102192664) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1695823) (lf 16577232932) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 114362363281476) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1351813) (lf 139654890127584) (lf 1351813) (lf 1351813)) (node (lf 1318945) (lf 878307491728326696) (lf 1318945) (lf 1318945)) (node (lf 12953526425) (lf 7379562406379015110684) (lf 12953526425) (lf 12953526425)) (node (lf 117661972889752) (lf 96766150443016) (lf 117661972889752) (lf 117661972889752))) (node (node (lf 113811198697607) (lf 3440941) (lf 113811198697607) (lf 113811198697607)) (node (lf 99517413531813) (lf 1135014321366990912) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 7084333445201925619756) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161129118) (lf 882783596988366862) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 2080563207) (lf 3539287) (lf 2080563207) (lf 2080563207)) (node (lf 128655344124066) (lf 837756401773658142) (lf 128655344124066) (lf 128655344124066)) (node (lf 8412670170696942895236) (lf 9127780360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131956832239816) (lf 122056528871456) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 51131384569869) (lf 107214867136570) (lf 51131384569869) (lf 51131384569869)) (node (lf 106114751733905) (lf 783709906099617816) (lf 106114751733905) (lf 106114751733905)) (node (lf 53331750412361) (lf 1112510066856788028) (lf 53331750412361) (lf 53331750412361)) (lf 16980549845))) (node (node (node (lf 747680011046158471) (lf 3178761) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 88521357631633) (lf 1026927928967725100) (lf 88521357631633) (lf 88521357631633)) (node (lf 9224227824150620029082) (lf 9298122869240100470812) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070931) (lf 5903651734897633214476) (lf 14967070931) (lf 14967070931))) (node (node (lf 88520417976457) (lf 3359035) (lf 88520417976457) (lf 88520417976457)) (node (lf 6912598055) (lf 1135023667417153620) (lf 6912598055) (lf 6912598055)) (node (lf 12819325087) (lf 8855247898978539700270) (lf 12819325087) (lf 12819325087)) (node (lf 15101321425) (lf 8117288053041151606810) (lf 15101321425) (lf 15101321425))) (node (node (lf 1261038684137005078) (lf 3424613) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 103915460010125) (lf 1026915282704957484) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646789) (lf 9530433550) (lf 1646789) (lf 1646789)) (node (lf 8523751471) (lf 7231970450385677025328) (lf 8523751471) (lf 8523751471))) (node (node (lf 121506840682637) (lf 878296495538143256) (lf 121506840682637) (lf 121506840682637)) (node (lf 1466531) (lf 7822131141761518780444) (lf 1466531) (lf 1466531)) (node (lf 8855378520966094717072) (lf 114354578571315) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 206716307161144)))) (node (node (node (node (lf 286739) (lf 14020088513050675216444) (lf 286739) (lf 286739)) (node (lf 52228882915343) (lf 954870333855924252) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515687) (lf 7379472334386467536924) (lf 1515687) (lf 1515687)) (node (lf 14295916741) (lf 14764925020) (lf 14295916741) (lf 14295916741))) (node (node (lf 7379454317793767399558) (lf 3522835) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8265006124671490523280) (lf 900827139937992756) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723570745373) (lf 8264898036627138740254) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890928845) (lf 8117414146134136815628) (lf 123709890928845) (lf 123709890928845))) (node (node (lf 1237139) (lf 3342661) (lf 1237139) (lf 1237139)) (node (lf 10920724715757726105608) (lf 1144040762276560998) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12953575585) (lf 9298059838636526469184) (lf 12953575585) (lf 12953575585)) (node (lf 15369789603) (lf 8117504225823265783834) (lf 15369789603) (lf 15369789603))) (node (node (lf 17044376608787) (lf 3424633) (lf 17044376608787) (lf 17044376608787)) (node (lf 62125695688749) (lf 1008923973939626070) (lf 62125695688749) (lf 62125695688749)) (node (lf 1925327) (lf 12013797408) (lf 1925327) (lf 1925327)) (node (lf 1007699) (lf 936852081955356732) (lf 1007699) (lf 1007699)))) (node (node (node (lf 2483101701) (lf 17114587327) (lf 2483101701) (lf 2483101701)) (node (lf 122606218076311) (lf 963877533244899358) (lf 122606218076311) (lf 122606218076311)) (node (lf 3825639449) (lf 8855220867485170778140) (lf 3825639449) (lf 3825639449)) (node (lf 14430150857) (lf 8117261021547782684680) (lf 14430150857) (lf 14430150857))) (node (node (lf 918828892453732493) (lf 3277089) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 55528894308389) (lf 1080971125435793466) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557073053) (lf 7084360464600666636328) (lf 106115557073053) (lf 106115557073053)) (node (lf 105785658228184424664186958) (lf 7231844330904412749838) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 810733705035399300) (lf 3293521) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 6789194545579406164104) (lf 864776900026302492) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1728707) (lf 1112496869227397128) (lf 1728707) (lf 1728707)) (node (lf 13208400238163494748198) (lf 882793492593016864) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 981886983818403986) (lf 3506559) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106114751783081) (lf 8264852997332330070040) (lf 106114751783081) (lf 106114751783081)) (node (lf 5436465167) (lf 96761721282608) (lf 5436465167) (lf 5436465167)) (node (lf 2007157) (lf 990906273405468742) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1006706695) (lf 139654084690112) (lf 1006706695) (lf 1006706695)) (node (lf 35736342749209) (lf 1026927928699289640) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638710399003) (lf 8265042150715703230492) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376104027) (lf 103363220307976) (lf 6376104027) (lf 6376104027))) (node (node (lf 927837191354318991) (lf 3260721) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 125906229502117) (lf 1008916280780783688) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523358271) (lf 783720901215895596) (lf 8523358271) (lf 8523358271)) (node (lf 53332690051153) (lf 107761669537806) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 10268893319) (lf 3342685) (lf 10268893319) (lf 10268893319)) (node (lf 33538393350157) (lf 1080950781652107294) (lf 33538393350157) (lf 33538393350157)) (node (lf 98530627489893313900199942) (lf 98415686500364) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131956832010408) (lf 8117360116132747804708) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 103914654638235) (lf 109964250185800) (lf 103914654638235) (lf 103914654638235)) (node (lf 8855301943827497320616) (lf 8265006119719660945432) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1513271052884099144) (lf 16577429564) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16443416757))) (node (node (node (lf 9740205143286557491204) (lf 3326217) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 123705863954585) (lf 1135014320024813612) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738222026781) (lf 8855446047466539712540) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846119067) (lf 8117261023746805940236) (lf 16846119067) (lf 16846119067))) (node (node (lf 114909770817677) (lf 3178813) (lf 114909770817677) (lf 114909770817677)) (node (lf 15503532199) (lf 1080981571400237142) (lf 15503532199) (lf 15503532199)) (node (lf 17114325151) (lf 900815591039369262) (lf 17114325151) (lf 17114325151)) (node (lf 123710025113761) (lf 90170288537626) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10805780631) (lf 3359079) (lf 10805780631) (lf 10805780631)) (node (lf 34637904994319) (lf 1144008873016803372) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027399305) (lf 84667093377050) (lf 14027399305) (lf 14027399305)) (node (lf 8523702319) (lf 8117450194722365145136) (lf 8523702319) (lf 8523702319))) (node (node (lf 14832607389) (lf 954870333587488792) (lf 14832607389) (lf 14832607389)) (node (lf 11363716799950966136882) (lf 8855148809891132719132) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5839167571) (lf 120958292295750) (lf 5839167571) (lf 5839167571)) (lf 8389615707)))) (node (node (node (node (lf 1204357) (lf 16980598973) (lf 1204357) (lf 1204357)) (node (lf 86441664369572614550798358) (lf 1035935127148740636) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1466535) (lf 8855211860285916020764) (lf 1466535) (lf 1466535)) (node (lf 16443416773) (lf 14899142750) (lf 16443416773) (lf 16443416773))) (node (node (lf 221195) (lf 3522841) (lf 221195) (lf 221195)) (node (lf 1351843) (lf 1035935128759353396) (lf 1351843) (lf 1351843)) (node (lf 106115557187765) (lf 8265006123018195828766) (lf 106115557187765) (lf 106115557187765)) (node (lf 8265136760400524181660) (lf 8191237151226128269324) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 14161240211) (lf 3342663) (lf 14161240211) (lf 14161240211)) (node (lf 11342766245) (lf 139651063988344) (lf 11342766245) (lf 11342766245)) (node (lf 106115557105825) (lf 8412724220483030745172) (lf 106115557105825) (lf 106115557105825)) (node (lf 64328208785445) (lf 7231862355198526914592) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 85231410240267290920763402) (lf 3539321) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35737416605737) (lf 1135030261064368224) (lf 35737416605737) (lf 35737416605737)) (node (lf 1053962173398220994) (lf 1112496871106445348) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2056437) (lf 120958896275516) (lf 2056437) (lf 2056437)))) (node (node (node (lf 4630814725) (lf 17114833089) (lf 4630814725) (lf 4630814725)) (node (lf 122606218043535) (lf 1080971123556745246) (lf 122606218043535) (lf 122606218043535)) (node (lf 8120705081) (lf 8855247889082935050268) (lf 8120705081) (lf 8120705081)) (node (lf 14430052505) (lf 87970057289736) (lf 14430052505) (lf 14430052505))) (node (node (lf 9961448981879698046982) (lf 3195173) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 88255274378863047984037892) (lf 900827140743299136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971885) (lf 8265042157312772997160) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025162911) (lf 8117306060842591354894) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 954862087519223940) (lf 3424597) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12550774947) (lf 1026906486611935260) (lf 12550774947) (lf 12550774947)) (node (lf 11953940565910847266882) (lf 936823494652878856) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15504023721) (lf 107762877497376) (lf 15504023721) (lf 15504023721))) (node (node (lf 33537319477275) (lf 109964249595915) (lf 33537319477275) (lf 33537319477275)) (node (lf 132504104607919) (lf 8264898033328603856920) (lf 132504104607919) (lf 132504104607919)) (node (lf 778319) (lf 11811577904) (lf 778319) (lf 778319)) (node (lf 8121131061) (lf 14764703814) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1543626759) (lf 3227907) (lf 1543626759) (lf 1543626759)) (node (lf 53328528777241) (lf 1135014319756378152) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819341499) (lf 8265096193911231774748) (lf 12819341499) (lf 12819341499)) (node (lf 8255168603) (lf 107761266884616) (lf 8255168603) (lf 8255168603))) (node (node (lf 97316511015053) (lf 3473717) (lf 97316511015053) (lf 97316511015053)) (node (lf 8412490009117514285188) (lf 109964249989192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228243487) (lf 8855337969871575646252) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348688) (lf 8191291195521168441358) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10671546503) (lf 3318163) (lf 10671546503) (lf 10671546503)) (node (lf 12685025453) (lf 837761899331797032) (lf 12685025453) (lf 12685025453)) (node (lf 44535120453701) (lf 9396215820) (lf 44535120453701) (lf 44535120453701)) (node (lf 1007723) (lf 7674728330355460833316) (lf 1007723) (lf 1007723))) (node (node (lf 14832345243) (lf 125357412974692) (lf 14832345243) (lf 14832345243)) (node (lf 8855301943827363070096) (lf 1008889887468552216) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 123709085556881) (lf 1112503470323793988) (lf 123709085556881) (lf 123709085556881)) (lf 1040503))) (node (node (node (lf 84122371432583) (lf 3260685) (lf 84122371432583) (lf 84122371432583)) (node (lf 106113677893777) (lf 878307492130979886) (lf 106113677893777) (lf 106113677893777)) (node (lf 68723570860085) (lf 8855464061865049227292) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057755) (lf 720652910891106316) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 114910844559497) (lf 3375425) (lf 114910844559497) (lf 114910844559497)) (node (lf 15503581351) (lf 1026943873429831776) (lf 15503581351) (lf 15503581351)) (node (lf 35738222010417) (lf 7379562419573154644020) (lf 35738222010417) (lf 35738222010417)) (node (lf 15101304993) (lf 96767358402586) (lf 15101304993) (lf 15101304993))) (node (node (lf 10268893321) (lf 3441009) (lf 10268893321) (lf 10268893321)) (node (lf 4228243471) (lf 900818891184865332) (lf 4228243471) (lf 4228243471)) (node (lf 745551) (lf 12013748250) (lf 745551) (lf 745551)) (node (lf 13503584177088205799470) (lf 990888681219342384) (lf 13503584177088205799470) (lf 13503584177088205799470))) (node (node (lf 18144022454295) (lf 1035935126880305176) (lf 18144022454295) (lf 18144022454295)) (node (lf 12416622757) (lf 6420223628153316507676) (lf 12416622757) (lf 12416622757)) (node (lf 8043744303020015894674) (lf 573491) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523833403))))) (node (node (node (node (node (lf 90117) (lf 16846119099) (lf 90117) (lf 90117)) (node (lf 52229017165847) (lf 878294296783290396) (lf 52229017165847) (lf 52229017165847)) (node (lf 9002857885867424759972) (lf 8264898035527627112476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531287651155091538) (lf 13959299123) (lf 1531287651155091538) (lf 1531287651155091538))) (node (node (lf 92919001391241) (lf 3244303) (lf 92919001391241) (lf 92919001391241)) (node (lf 123708011454617) (lf 1026927929101942830) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738221977629) (lf 1080949680529866780) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718556701) (lf 7231862344203410636812) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 7674638256168252850316) (lf 3522881) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 22542605918217) (lf 1035953271707844708) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806208975238779502624) (lf 8855337977568157040698) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15101206689) (lf 7674728324857902694426) (lf 15101206689) (lf 15101206689))) (node (node (lf 1253513) (lf 3424627) (lf 1253513) (lf 1253513)) (node (lf 105015240155279) (lf 1035933477075992640) (lf 105015240155279) (lf 105015240155279)) (node (lf 12175328519692063621130) (lf 87965628260384) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1974481) (lf 114361021104176) (lf 1974481) (lf 1974481)))) (node (node (node (lf 1597575) (lf 139104664395965) (lf 1597575) (lf 1597575)) (node (lf 122606352326811) (lf 878296495940796446) (lf 122606352326811) (lf 122606352326811)) (node (lf 1368215) (lf 6862972507520915324956) (lf 1368215) (lf 1368215)) (node (lf 52232641470535) (lf 76974940848136) (lf 52232641470535) (lf 52232641470535))) (node (node (lf 9887652997285959254020) (lf 3375389) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1351717) (lf 878307492936286266) (lf 1351717) (lf 1351717)) (node (lf 139100906021045) (lf 6420241649148895789096) (lf 139100906021045) (lf 139100906021045)) (node (lf 1826911) (lf 8117504218126684389388) (lf 1826911) (lf 1826911))) (node (node (lf 10537345157) (lf 3260747) (lf 10537345157) (lf 10537345157)) (node (lf 11879653541) (lf 83572548370456) (lf 11879653541) (lf 11879653541)) (node (lf 12953526433) (lf 135804584968243) (lf 12953526433) (lf 12953526433)) (node (lf 16443547845) (lf 7674638256163890004000) (lf 16443547845) (lf 16443547845))) (node (node (lf 102815008792731) (lf 3416479) (lf 102815008792731) (lf 102815008792731)) (node (lf 11216124826914795126824) (lf 7084252369413516525592) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 13758931085) (lf 11006271524) (lf 13758931085) (lf 13758931085)) (node (lf 2023651) (lf 13153910852) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1155205) (lf 16980517057) (lf 1155205) (lf 1155205)) (node (lf 8191210140627843104910) (lf 878297596123529256) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12416622761) (lf 837755300651417628) (lf 12416622761) (lf 12416622761)) (node (lf 123159665344712) (lf 792708305905909768) (lf 123159665344712) (lf 123159665344712))) (node (node (lf 96216999387271) (lf 3424553) (lf 96216999387271) (lf 96216999387271)) (node (lf 125905424130211) (lf 1035935129564659776) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298023808194401697948) (lf 8855446054063609479208) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371954918371161194702) (lf 96766553096206) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 5838675991) (lf 3424599) (lf 5838675991) (lf 5838675991)) (node (lf 128654538801314) (lf 756691608480841758) (lf 128654538801314) (lf 128654538801314)) (node (lf 8412670172896167502018) (lf 1112511162878771208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175112361) (lf 8191291205416773091360) (lf 16175112361) (lf 16175112361))) (node (node (lf 33537319477261) (lf 107213927612460) (lf 33537319477261) (lf 33537319477261)) (node (lf 106114751766673) (lf 7379481339386699038744) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972559) (lf 882808889044140092) (lf 14966972559) (lf 14966972559)) (node (lf 7852564533) (lf 122060555403356) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 10625756967207516225564) (lf 900827139401121836) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819325083) (lf 9371900838335818137628) (lf 12819325083) (lf 12819325083)) (node (lf 14832853203) (lf 120955406614536) (lf 14832853203) (lf 14832853203))) (node (node (lf 97317584773263) (lf 3424567) (lf 97317584773263) (lf 97317584773263)) (node (lf 2751782947) (lf 1035944475614822484) (lf 2751782947) (lf 2751782947)) (node (lf 12953575583) (lf 1080958476622889004) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212113) (lf 6936696432321592819738) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 18143619768329) (lf 3539297) (lf 18143619768329) (lf 18143619768329)) (node (lf 103915728511141) (lf 900814493138354220) (lf 103915728511141) (lf 103915728511141)) (node (lf 1477224663142137864) (lf 990890333842407438) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7584178223) (lf 114360215797796) (lf 7584178223) (lf 7584178223))) (node (node (lf 12684894365) (lf 139651064135806) (lf 12684894365) (lf 12684894365)) (node (lf 417811) (lf 6862900449926877265948) (lf 417811) (lf 417811)) (node (lf 132506252353681) (lf 13154803780) (lf 132506252353681) (lf 132506252353681)) (lf 2023639)))) (node (node (node (node (lf 155655) (lf 68727329235005) (lf 155655) (lf 155655)) (node (lf 17044242358287) (lf 878304192388087836) (lf 17044242358287) (lf 17044242358287)) (node (lf 93696104730989123072213014) (lf 9371702679952213475356) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295916741) (lf 1112511168515915868) (lf 14295916741) (lf 14295916741))) (node (node (lf 7379382255801213173892) (lf 3358995) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8265006124671624773784) (lf 1135014320159031342) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 33538661785629) (lf 1144000075715772444) (lf 33538661785629) (lf 33538661785629)) (node (lf 12839492372788973043740) (lf 96766418878476) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 1812127763) (lf 3227973) (lf 1812127763) (lf 1812127763)) (node (lf 31338833158153) (lf 1080990367493259366) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575613) (lf 8486403099391829803072) (lf 12953575613) (lf 12953575613)) (node (lf 7181475939) (lf 936833390257684506) (lf 7181475939) (lf 7181475939))) (node (node (lf 12416458905) (lf 3252619) (lf 12416458905) (lf 12416458905)) (node (lf 1450033) (lf 109960827437128) (lf 1450033) (lf 1450033)) (node (lf 1925325) (lf 999887084515123232) (lf 1925325) (lf 1925325)) (node (lf 1007733) (lf 882808885755805756) (lf 1007733) (lf 1007733)))) (node (node (node (lf 873787397950718084) (lf 14093884496544902398014) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 122606352326799) (lf 878307491057238046) (lf 122606352326799) (lf 122606352326799)) (node (lf 1515577) (lf 7895990175650529263644) (lf 1515577) (lf 1515577)) (node (lf 14967038103) (lf 78074452492296) (lf 14967038103) (lf 14967038103))) (node (node (lf 774704907479523460) (lf 3178785) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 29140078370853) (lf 1008913531397734458) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557138605) (lf 7379481348182792060968) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825498701855) (lf 7231817309306648477710) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 14295441541) (lf 3211601) (lf 14295441541) (lf 14295441541)) (node (lf 12416589993) (lf 783712106733486108) (lf 12416589993) (lf 12416589993)) (node (lf 565315) (lf 846775145363636232) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 846764695573987360) (lf 1892455) (lf 1892455))) (node (node (lf 837756402579759250) (lf 3383707) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 97318524526761) (lf 6641539518842936737816) (lf 97318524526761) (lf 97318524526761)) (node (lf 5436465223) (lf 846773490995847216) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 8191345268403510935620) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1613957) (lf 139654890127552) (lf 1613957) (lf 1613957)) (node (lf 18144022470681) (lf 900827139132686376) (lf 18144022470681) (lf 18144022470681)) (node (lf 12416524441) (lf 8265006121918684200988) (lf 12416524441) (lf 12416524441)) (node (lf 123159665246360) (lf 7231970428395444469768) (lf 123159665246360) (lf 123159665246360))) (node (node (lf 783713206245908614) (lf 3178801) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 125905692598437) (lf 1144021520621748288) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592315) (lf 7379481350381815316524) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918370892693662) (lf 7674728318260832927758) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 5838725143) (lf 3178845) (lf 5838725143) (lf 5838725143)) (node (lf 1417261) (lf 864777999537930270) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 16577003528) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131956832239784) (lf 7231916400593078714404) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 10478164998020239958042) (lf 105562780467211) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 132503030800529) (lf 8264952076524132401176) (lf 132503030800529) (lf 132503030800529)) (node (lf 62128917192777) (lf 12616958003) (lf 62128917192777) (lf 62128917192777)) (lf 16980549813))) (node (node (node (lf 1122313) (lf 3211529) (lf 1122313) (lf 1122313)) (node (lf 106113677910173) (lf 1035935128222482476) (lf 106113677910173) (lf 106113677910173)) (node (lf 1548349) (lf 9371909845535072895004) (lf 1548349) (lf 1548349)) (node (lf 16846151899) (lf 6936669403027247153164) (lf 16846151899) (lf 16846151899))) (node (node (lf 97316510998665) (lf 3391803) (lf 97316510998665) (lf 97316510998665)) (node (lf 11342766243) (lf 1144030866671910996) (lf 11342766243) (lf 11342766243)) (node (lf 17114325179) (lf 7379562416274619760686) (lf 17114325179) (lf 17114325179)) (node (lf 1843423) (lf 87971265249306) (lf 1843423) (lf 1843423))) (node (node (lf 1261038683667218440) (lf 3457381) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 846773498580074636) (lf 1080958478233501740) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13490495625) (lf 16577052686) (lf 13490495625) (lf 13490495625)) (node (lf 7583948847) (lf 103365904662576) (lf 7583948847) (lf 7583948847))) (node (node (lf 121508719763613) (lf 878300893584719896) (lf 121508719763613) (lf 121508719763613)) (node (lf 1466515) (lf 7895918118056491204636) (lf 1466515) (lf 1466515)) (node (lf 8855446076609906966672) (lf 114361222430790) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2056315)))) (node (node (node (node (lf 548883) (lf 1711436586065559612) (lf 548883) (lf 548883)) (node (lf 52228882882575) (lf 963877533110681628) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515671) (lf 7822194192156302082076) (lf 1515671) (lf 1515671)) (node (lf 14832804037) (lf 16577691740) (lf 14832804037) (lf 14832804037))) (node (node (lf 7379454317793767399556) (lf 3375385) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1335331) (lf 954870335466537012) (lf 1335331) (lf 1335331)) (node (lf 95507501207548606221221916) (lf 7379481342685233922078) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 139103322218653) (lf 103363488743436) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 1269907) (lf 3162439) (lf 1269907) (lf 1269907)) (node (lf 10920724719606218145800) (lf 131954482544752) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115557171377) (lf 8855446071655795523656) (lf 106115557171377) (lf 106115557171377)) (node (lf 8634112179769926238370) (lf 114359544709146) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 32437673631771) (lf 3449251) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737416622121) (lf 1144031962760986710) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794243) (lf 10738393120) (lf 1794243) (lf 1794243)) (node (lf 811091) (lf 990895278289109052) (lf 811091) (lf 811091)))) (node (node (node (lf 4630585349) (lf 1148555360443547838) (lf 4630585349) (lf 4630585349)) (node (lf 105014032031887) (lf 1008913529518686238) (lf 105014032031887) (lf 105014032031887)) (node (lf 8120639541) (lf 783712105122873372) (lf 8120639541) (lf 8120639541)) (node (lf 14430150809) (lf 84671522357256) (lf 14430150809) (lf 14430150809))) (node (node (lf 918828892453707908) (lf 3293473) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 55528894341157) (lf 107214866939962) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472877) (lf 7084387486198430908456) (lf 139101174472877) (lf 139101174472877)) (node (lf 105784551419033653416149022) (lf 720654010402734094) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 954848893111255172) (lf 3342673) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 11745468579) (lf 900805697045331996) (lf 11745468579) (lf 11745468579)) (node (lf 1859779) (lf 74771488727048) (lf 1859779) (lf 1859779)) (node (lf 135255434215590) (lf 7674728328156437577760) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 981886983952621714) (lf 3539327) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 97318524493969) (lf 8855148807692109463576) (lf 97318524493969) (lf 97318524493969)) (node (lf 6375989319) (lf 936845484885434416) (lf 6375989319) (lf 6375989319)) (node (lf 8389599349) (lf 999913472794427462) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1543577607) (lf 138554573062336) (lf 1543577607) (lf 1543577607)) (node (lf 53328528793625) (lf 1035935127954047016) (lf 53328528793625) (lf 53328528793625)) (node (lf 11585104751533025091634) (lf 8855337961075482624028) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6241869907) (lf 7674728314962298044424) (lf 6241869907) (lf 6241869907))) (node (node (lf 927837191354310790) (lf 3309873) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 125906229436549) (lf 1026930679290298440) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228341807) (lf 8855247897879028072492) (lf 4228341807) (lf 4228341807)) (node (lf 53332690051105) (lf 990869989521670158) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 14429659287) (lf 3162463) (lf 14429659287) (lf 14429659287)) (node (lf 33538124849165) (lf 1134993977180651550) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217785703672605851654) (lf 1112510063635562508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131956697792680) (lf 96768029491236) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 121506840682651) (lf 116561319952468) (lf 121506840682651) (lf 121506840682651)) (node (lf 8855234388183685070992) (lf 8265042148516679974936) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1513271053890756686) (lf 107764152582212) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1135041811574325428))) (node (node (node (lf 9740205152082650513412) (lf 3178765) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 106113677910161) (lf 1144021519279570988) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723839311931) (lf 1008892086491807772) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956933029675162) (lf 84671790792716) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 114910844559501) (lf 3195197) (lf 114910844559501) (lf 114910844559501)) (node (lf 11745419427) (lf 117660831383638) (lf 11745419427) (lf 11745419427)) (node (lf 1581121) (lf 8855446057362144362542) (lf 1581121) (lf 1581121)) (node (lf 15101321377) (lf 7231916395095520575514) (lf 15101321377) (lf 15101321377))) (node (node (lf 10268893321) (lf 3424615) (lf 10268893321) (lf 10268893321)) (node (lf 4228259887) (lf 900815592649981998) (lf 4228259887) (lf 4228259887)) (node (lf 14027399305) (lf 98416626024474) (lf 14027399305) (lf 14027399305)) (node (lf 8523669551) (lf 8191237171017337569328) (lf 8523669551) (lf 8523669551))) (node (node (lf 121508719730829) (lf 963877532842246168) (lf 121508719730829) (lf 121508719730829)) (node (lf 11363716797751741530148) (lf 711654511084814364) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 5704933395) (lf 122052099489843) (lf 5704933395) (lf 5704933395)) (lf 8389615675)))) (node (node (node (node (lf 1335429) (lf 139105067049149) (lf 1335429) (lf 1335429)) (node (lf 86441664369572614550798350) (lf 1080971123422527516) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1466519) (lf 774704905868115996) (lf 1466519) (lf 1466519)) (node (lf 1745093) (lf 16577708126) (lf 1745093) (lf 1745093))) (node (node (lf 1155085) (lf 3162395) (lf 1155085) (lf 1155085)) (node (lf 15235063971) (lf 1080971125033140276) (lf 15235063971) (lf 15235063971)) (node (lf 106115557187757) (lf 8265042151815214858270) (lf 106115557187757) (lf 106115557187757)) (node (lf 9298167940976811344028) (lf 107761535320076) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 10537345171) (lf 3457353) (lf 10537345171) (lf 10537345171)) (node (lf 11879653543) (lf 756688309945958424) (lf 11879653543) (lf 11879653543)) (node (lf 12953559217) (lf 9298185950421209350228) (lf 12953559217) (lf 12953559217)) (node (lf 1603345245797105732) (lf 7674584212968361459744) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 85232590831888008332066826) (lf 3187075) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 62125695672361) (lf 1144037460319125600) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027432133) (lf 90164651515940) (lf 14027432133) (lf 14027432133)) (node (lf 2007267) (lf 122058407919676) (lf 2007267) (lf 2007267)))) (node (node (node (lf 9463472261) (lf 17114734817) (lf 9463472261) (lf 9463472261)) (node (lf 122608365592719) (lf 107212987891742) (lf 122608365592719) (lf 122608365592719)) (node (lf 3825541145) (lf 7822257242551085383708) (lf 3825541145) (lf 3825541145)) (node (lf 15101239497) (lf 8117306057544056471560) (lf 15101239497) (lf 15101239497))) (node (node (lf 9961593097067773902854) (lf 3227941) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 88255274414891845003001860) (lf 954870336271843392) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139100905971869) (lf 8855337967672552390696) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862815) (lf 8191093037137563779086) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 954862087519273092) (lf 3473749) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 15772000419) (lf 1080949682140479516) (lf 15772000419) (lf 15772000419)) (node (lf 11953868501719538221060) (lf 936847137911209992) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175128777) (lf 936836688792567840) (lf 16175128777) (lf 16175128777))) (node (node (lf 51129505521691) (lf 107212585435160) (lf 51129505521691) (lf 51129505521691)) (node (lf 132503030849681) (lf 6420241640352802766872) (lf 132503030849681) (lf 132503030849681)) (node (lf 6375989263) (lf 12013928496) (lf 6375989263) (lf 6375989263)) (node (lf 8389566565) (lf 14898937926) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 4764852231) (lf 4764852231)) (node (lf 53330676293661) (lf 1144021519011135528) (lf 53330676293661) (lf 53330676293661)) (node (lf 105016045559963) (lf 8412670146501176623132) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376087579) (lf 9127378952) (lf 6376087579) (lf 6376087579))) (node (node (lf 114908697059469) (lf 3506485) (lf 114908697059469) (lf 114908697059469)) (node (lf 8412526037914533249156) (lf 1135017070347386952) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341871) (lf 8265096202707324796972) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348640) (lf 114358739402766) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 14429708439) (lf 3342687) (lf 14429708439) (lf 14429708439)) (node (lf 11879686285) (lf 864783497096069160) (lf 11879686285) (lf 11879686285)) (node (lf 40136939708425) (lf 16577036300) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925347) (lf 8191237164420267802660) (lf 1925347) (lf 1925347))) (node (node (lf 103914386186381) (lf 126456924602470) (lf 103914386186381) (lf 103914386186381)) (node (lf 1466419) (lf 1080947481506611224) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 990899676335603763) (lf 132505178579089) (lf 132505178579089)) (lf 974951))) (node (node (node (lf 92918464454791) (lf 3293453) (lf 92918464454791) (lf 92918464454791)) (node (lf 123705863938193) (lf 900827139535339566) (lf 123705863938193) (lf 123705863938193)) (node (lf 33539064438813) (lf 1026906485001322524) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555816989) (lf 7674566187574735667212) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 114910844690577) (lf 3408193) (lf 114910844690577) (lf 114910844690577)) (node (lf 15503515783) (lf 1035951072684589152) (lf 15503515783) (lf 15503515783)) (node (lf 35738221944865) (lf 8412580087702768582708) (lf 35738221944865) (lf 35738221944865)) (node (lf 15101305041) (lf 7231970438291049119770) (lf 15101305041) (lf 15101305041))) (node (node (lf 10805780617) (lf 3457393) (lf 10805780617) (lf 10805780617)) (node (lf 11879702695) (lf 1008905282241953844) (lf 11879702695) (lf 11879702695)) (node (lf 876623) (lf 16577151002) (lf 876623) (lf 876623)) (node (lf 13503584177087937364014) (lf 999895880608301104) (lf 13503584177087937364014) (lf 13503584177087937364014))) (node (node (lf 18144022454287) (lf 1080971123154092056) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685058213) (lf 6862945485923151052828) (lf 12685058213) (lf 12685058213)) (node (lf 1744981) (lf 1466438) (lf 1744981) (lf 1744981)) (lf 17114833147))))) (node (node (node (node (node (lf 155653) (lf 9372081034554964132026) (lf 155653) (lf 155653)) (node (lf 34636831121423) (lf 878296495806578716) (lf 34636831121423) (lf 34636831121423)) (node (lf 516153) (lf 8855193845887406506012) (lf 516153) (lf 516153)) (node (lf 1531287650685304900) (lf 13960110160) (lf 1531287650685304900) (lf 1531287650685304900))) (node (node (lf 110511187435657) (lf 3260687) (lf 110511187435657) (lf 110511187435657)) (node (lf 123708011454609) (lf 1035935128356700206) (lf 123708011454609) (lf 123708011454609)) (node (lf 68723839311925) (lf 9298239962830412316700) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492374438441861204) (lf 90169349013516) (lf 12839492374438441861204) (lf 12839492374438441861204))) (node (node (lf 7674638256168252850312) (lf 3547567) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 26940786663433) (lf 125357412778084) (lf 26940786663433) (lf 26940786663433)) (node (lf 11806208975238511067168) (lf 7822320312737077985344) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1843361) (lf 8117450182627737239578) (lf 1843361) (lf 1843361))) (node (node (lf 1515673) (lf 3473779) (lf 1515673) (lf 1515673)) (node (lf 11745419407) (lf 1080969473349779520) (lf 11745419407) (lf 11745419407)) (node (lf 1695949) (lf 936836688792412192) (lf 1695949) (lf 1695949)) (node (lf 1974449) (lf 8191345257408394657840) (lf 1974449) (lf 1974449)))) (node (node (node (lf 1335443) (lf 1139548161054572732) (lf 1335443) (lf 1335443)) (node (lf 88521357582479) (lf 878297595452440606) (lf 88521357582479) (lf 88521357582479)) (node (lf 2023591) (lf 7084333436405832597532) (lf 2023591) (lf 2023591)) (node (lf 52232641372183) (lf 6051171642093026263048) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 95118293082253) (lf 3490077) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741763391523) (lf 900827140340645946) (lf 24741763391523) (lf 24741763391523)) (node (lf 103916399599773) (lf 7084324435803647606824) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332690034775) (lf 114358605185036) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 12147990681) (lf 3293515) (lf 12147990681) (lf 12147990681)) (node (lf 101716168319113) (lf 711654512695427100) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953460897) (lf 2023475) (lf 12953460897) (lf 12953460897)) (node (lf 16443547813) (lf 8117360113933724549152) (lf 16443547813) (lf 16443547813))) (node (node (lf 102814874558611) (lf 3441021) (lf 102814874558611) (lf 102814874558611)) (node (lf 11216124835161333678124) (lf 7379400274593406222360) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14832738445) (lf 12013830180) (lf 14832738445) (lf 14832738445)) (node (lf 2056419) (lf 8117504248913009967172) (lf 2056419) (lf 2056419)))) (node (node (node (lf 11074117765) (lf 16980385985) (lf 11074117765) (lf 11074117765)) (node (lf 8191210140627843072142) (lf 878300894658461736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12416622745) (lf 9297996768450533867548) (lf 12416622745) (lf 12416622745)) (node (lf 1008923978503880856) (lf 8117360100739585015816) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 96217938927759) (lf 3457321) (lf 96217938927759) (lf 96217938927759)) (node (lf 99517413499043) (lf 1080971125838446656) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401632412) (lf 9298167911833444024360) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8265145767599913156766) (lf 7231970431693979353102) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 2080563219) (lf 3473751) (lf 2080563219) (lf 2080563219)) (node (lf 128655344124076) (lf 774706006990356510) (lf 128655344124076) (lf 128655344124076)) (node (lf 7822338331541218279556) (lf 9127223304) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369576617) (lf 114359947362336) (lf 15369576617) (lf 15369576617))) (node (node (lf 51129505521677) (lf 107214061830190) (lf 51129505521677) (lf 51129505521677)) (node (lf 132504104607917) (lf 8264925054926368129048) (lf 132504104607917) (lf 132504104607917)) (node (lf 122059751022734) (lf 103358791122995) (lf 122059751022734) (lf 122059751022734)) (lf 7852433461))) (node (node (node (lf 10134610055) (lf 3547567) (lf 10134610055) (lf 10134610055)) (node (lf 10625756967207516225560) (lf 954870334929666092) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 16845889723) (lf 8265105201110486532124) (lf 16845889723) (lf 16845889723)) (node (lf 16846135515) (lf 122054918258696) (lf 16846135515) (lf 16846135515))) (node (node (lf 114909770817679) (lf 3506487) (lf 114909770817679) (lf 114909770817679)) (node (lf 3154452519) (lf 1080980471888609364) (lf 3154452519) (lf 3154452519)) (node (lf 17114341567) (lf 7379508373079091216430) (lf 17114341567) (lf 17114341567)) (node (lf 15101321437) (lf 7231844337501482516506) (lf 15101321437) (lf 15101321437))) (node (node (lf 31338296188937) (lf 3375461) (lf 31338296188937) (lf 31338296188937)) (node (lf 97318390243469) (lf 963864887921655852) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399365) (lf 9529876494) (lf 14027399365) (lf 14027399365)) (node (lf 8523751527) (lf 120957285662756) (lf 8523751527) (lf 8523751527))) (node (node (lf 14832378013) (lf 878287699444989976) (lf 14832378013) (lf 14832378013)) (node (lf 1482931) (lf 7084261378811794538524) (lf 1482931) (lf 1482931)) (node (lf 8855446076609906966728) (lf 13154312260) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 206716307161204)))) (node (node (node (node (lf 286727) (lf 1711436586065756252) (lf 286727) (lf 286727)) (node (lf 52228882915351) (lf 878307490923020316) (lf 52228882915351) (lf 52228882915351)) (node (lf 1515699) (lf 6420241642551826022428) (lf 1515699) (lf 1515699)) (node (lf 1745107) (lf 14764703795) (lf 1745107) (lf 1745107))) (node (node (lf 7379454313395251101828) (lf 3391763) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8265006124671624773776) (lf 878304193998700596) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723570810925) (lf 9372080982320913285148) (lf 68723570810925) (lf 68723570810925)) (node (lf 12839492374438441811996) (lf 7231970430594467725324) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 5570256915) (lf 3260741) (lf 5570256915) (lf 5570256915)) (node (lf 31339370061833) (lf 126456924405862) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691323553) (lf 8855337980866691924032) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778806307) (lf 990876586591436826) (lf 6778806307) (lf 6778806307))) (node (node (lf 12416393353) (lf 3375481) (lf 12416393353) (lf 12416393353)) (node (lf 26941189365801) (lf 1008922874427998292) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695939) (lf 1112511164489383968) (lf 1695939) (lf 1695939)) (node (lf 958547) (lf 8117450201319434911804) (lf 958547) (lf 958547)))) (node (node (node (lf 1089541) (lf 17114816735) (lf 1089541) (lf 1089541)) (node (lf 122608365609119) (lf 900827138461597726) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362543157) (lf 8264925057125391384604) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951382) (lf 6051225685288554807304) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 918820095555379332) (lf 3211553) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 24741763391493) (lf 1026927929907249210) (lf 24741763391493) (lf 24741763391493)) (node (lf 106115557138589) (lf 8264925063722461151272) (lf 106115557138589) (lf 106115557138589)) (node (lf 52232909938719) (lf 84671925010446) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 14295670937) (lf 3244369) (lf 14295670937) (lf 14295670937)) (node (lf 11879653513) (lf 810733704497758236) (lf 11879653513) (lf 11879653513)) (node (lf 581699) (lf 1112492471180820488) (lf 581699) (lf 581699)) (node (lf 6913024071) (lf 8117414157129253093408) (lf 6913024071) (lf 6913024071))) (node (node (lf 981871590655615122) (lf 3408255) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106114751783085) (lf 7084261376612771282968) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376005711) (lf 882803945067020336) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 120959433146436) (lf 1728691) (lf 1728691)))) (node (node (node (lf 13221798021) (lf 139654889996480) (lf 13221798021) (lf 13221798021)) (node (lf 35736342749213) (lf 954870334661230632) (lf 35736342749213) (lf 35736342749213)) (node (lf 864792845361676440) (lf 8855301932278463594524) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123159531028632) (lf 846751501434454024) (lf 123159531028632) (lf 123159531028632))) (node (node (lf 927828394321764486) (lf 3211569) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 125906229469349) (lf 954873085252239432) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592303) (lf 8264925065921484406828) (lf 4362592303) (lf 4362592303)) (node (lf 9371950412022486253726) (lf 8117450176030667472910) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 10268893331) (lf 3195229) (lf 10268893331) (lf 10268893331)) (node (lf 33538393350181) (lf 963857191340261406) (lf 33538393350181) (lf 33538393350181)) (node (lf 56630687899719) (lf 1112477078286237708) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080990369708572840) (lf 792723699068698660) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 10805813403) (lf 107215269789760) (lf 10805813403) (lf 10805813403)) (node (lf 132504104607889) (lf 8855247886883911794712) (lf 132504104607889) (lf 132504104607889)) (node (lf 12396716473473078771784) (lf 12617932860) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16443547861))) (node (node (node (lf 40134926082057) (lf 3227913) (lf 40134926082057) (lf 40134926082057)) (node (lf 88521357598865) (lf 1080971124496269356) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738222026805) (lf 8412724189696705167388) (lf 35738222026805) (lf 35738222026805)) (node (lf 14967070875) (lf 693631313126834188) (lf 14967070875) (lf 14967070875))) (node (node (lf 114908697043081) (lf 3440955) (lf 114908697043081) (lf 114908697043081)) (node (lf 11745435815) (lf 1008923977362178134) (lf 11745435815) (lf 11745435815)) (node (lf 12819226783) (lf 8412616113201252728878) (lf 12819226783) (lf 12819226783)) (node (lf 15101321377) (lf 7231862351899992031258) (lf 15101321377) (lf 15101321377))) (node (node (lf 10330428900450345598984) (lf 3506533) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1433647) (lf 94567664648236) (lf 1433647) (lf 1433647)) (node (lf 13490495625) (lf 720660606197432346) (lf 13490495625) (lf 13490495625)) (node (lf 8523702375) (lf 882802288686039088) (lf 8523702375) (lf 8523702375))) (node (node (lf 12684861581) (lf 878307490654584856) (lf 12684861581) (lf 12684861581)) (node (lf 1482805) (lf 8264852999531353325596) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906933904) (lf 114357195898950) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 8523849851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1711436585662906428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 52231030431759) (lf 1008913529384468508) (lf 52231030431759) (lf 52231030431759)) (node (lf 2023609) (lf 8264916049926136627228) (lf 2023609) (lf 2023609)) (node (lf 16443482325) (lf 14898937907) (lf 16443482325) (lf 16443482325))) (node (node (lf 106507) (lf 3408153) (lf 106507) (lf 106507)) (node (lf 10699552943005363372067) (lf 1008913530995081268) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 95509714830349899919622172) (lf 8264952079822667284510) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139103053717661) (lf 7674728317161321299980) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 1728659) (lf 3211591) (lf 1728659) (lf 1728659)) (node (lf 97318121824421) (lf 1135039060579942512) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115557171361) (lf 1080973869785677896) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876069) (lf 120956614574106) (lf 1876069) (lf 1876069))) (node (node (lf 50029725442067) (lf 3473785) (lf 50029725442067) (lf 50029725442067)) (node (lf 62125695688745) (lf 1080987065535823968) (lf 62125695688745) (lf 62125695688745)) (node (lf 1925315) (lf 16577200160) (lf 1925315) (lf 1925315)) (node (lf 111830139851395718072385586) (lf 12617039932) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 2483134469) (lf 17114833137) (lf 2483134469) (lf 2483134469)) (node (lf 122606218076303) (lf 1026927928028200990) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362543145) (lf 9297942725255005323292) (lf 4362543145) (lf 4362543145)) (node (lf 15101255881) (lf 7231844327605877866504) (lf 15101255881) (lf 15101255881))) (node (node (lf 1171471) (lf 3326241) (lf 1171471) (lf 1171471)) (node (lf 88253503491431971867082756) (lf 1135014320964337722) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472861) (lf 7379535391378320605224) (lf 139101174472861) (lf 139101174472861)) (node (lf 105785658228184424664121374) (lf 7674566188674247294990) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 954862087519273106) (lf 3375445) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12550791341) (lf 954848892573876252) (lf 12550791341) (lf 12550791341)) (node (lf 1613893) (lf 98415418064904) (lf 1613893) (lf 1613893)) (node (lf 16175128805) (lf 8117450185926272122912) (lf 16175128805) (lf 16175128805))) (node (node (lf 1286173) (lf 107214463729675) (lf 1286173) (lf 1286173)) (node (lf 132503030849705) (lf 711652312061558808) (lf 132503030849705) (lf 132503030849705)) (node (lf 647239) (lf 1112503468981616688) (lf 647239) (lf 647239)) (node (lf 8121131109) (lf 13959299142) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 2617319431) (lf 3162371) (lf 2617319431) (lf 2617319431)) (node (lf 53330676293663) (lf 1080971124227833896) (lf 53330676293663) (lf 53330676293663)) (node (lf 94905178124558541550665754) (lf 9298059818845317169180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8255152219) (lf 8117450172732132589576) (lf 8255152219) (lf 8255152219))) (node (node (lf 79724190736521) (lf 3391797) (lf 79724190736521) (lf 79724190736521)) (node (lf 6641602578041397330052) (lf 1035937878545055816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341791) (lf 7379562415175108132908) (lf 4228341791) (lf 4228341791)) (node (lf 53332689952801) (lf 9530032142) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10671546515) (lf 3211615) (lf 10671546515) (lf 10671546515)) (node (lf 1351112876781576228) (lf 1144001176435408926) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 98531217821735768159698950) (lf 9395658764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 7231970443788607258660) (lf 1925227) (lf 1925227))) (node (node (lf 10537361549) (lf 117660831580246) (lf 10537361549) (lf 10537361549)) (node (lf 8855301943827497320592) (lf 8855337958876459368472) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1513271053890756680) (lf 135802839941188) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2023543))) (node (node (node (lf 9740205152083657170950) (lf 3195149) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 88521223381137) (lf 878300895061114926) (lf 88521223381137) (lf 88521223381137)) (node (lf 33539064504365) (lf 9298167905236374257692) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810525) (lf 6936696424625011425292) (lf 1810525) (lf 1810525))) (node (node (lf 97317584773257) (lf 3309885) (lf 97317584773257) (lf 97317584773257)) (node (lf 15503515811) (lf 1135024766928781398) (lf 15503515811) (lf 15503515811)) (node (lf 35738356260913) (lf 1008901982096457774) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305041) (lf 7674638252865355120666) (lf 15101305041) (lf 15101305041))) (node (node (lf 1253527) (lf 3285391) (lf 1253527) (lf 1253527)) (node (lf 3288719375) (lf 1080959577745129518) (lf 3288719375) (lf 3288719375)) (node (lf 1646729) (lf 936833390257528858) (lf 1646729) (lf 1646729)) (node (lf 6912860207) (lf 107763951239216) (lf 6912860207) (lf 6912860207))) (node (node (lf 8117414157133615939724) (lf 1008913529116033048) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916265447589) (lf 9297870667660967264284) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107619411) (lf 122057803939910) (lf 6107619411) (lf 6107619411)) (lf 8523833451)))) (node (node (node (node (lf 1597573) (lf 16980549853) (lf 1597573) (lf 1597573)) (node (lf 88521357615255) (lf 107212853674012) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564839) (lf 9297933718055750565916) (lf 1564839) (lf 1564839)) (node (lf 2007253) (lf 7231754255613330292744) (lf 2007253) (lf 2007253))) (node (node (lf 1206980094170578948) (lf 3195163) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1368227) (lf 107214464286772) (lf 1368227) (lf 1368227)) (node (lf 106115557187741) (lf 8855337962174994251806) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298167940976811278492) (lf 936825693676290060) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 12147957907) (lf 3162443) (lf 12147957907) (lf 12147957907)) (node (lf 11342766217) (lf 810731505474502680) (lf 11342766217) (lf 11342766217)) (node (lf 12953559201) (lf 1035945570093285462) (lf 12953559201) (lf 12953559201)) (node (lf 1603345245797105700) (lf 90170691190816) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 85232590957989897477251082) (lf 3219847) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 62126769446957) (lf 5829873772398985314328) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832771277) (lf 936838887815667748) (lf 14832771277) (lf 14832771277)) (node (lf 2007251) (lf 936856480001867844) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1122437) (lf 17114734785) (lf 1122437) (lf 1122437)) (node (lf 7010483411371519295630) (lf 1135014319085289502) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8120639529) (lf 8264979100320919928860) (lf 8120639529) (lf 8120639529)) (node (lf 15101239449) (lf 8191093033839028895752) (lf 15101239449) (lf 15101239449))) (node (node (lf 9961593105863866925062) (lf 3309861) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 88255274414894044026257412) (lf 963877535526600768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100905906333) (lf 9298059825442386935848) (lf 139100905906333) (lf 139100905906333)) (node (lf 140202699612375) (lf 90169483231246) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1237015) (lf 3490133) (lf 1237015) (lf 1237015)) (node (lf 15772115117) (lf 85771571626012) (lf 15772115117) (lf 15772115117)) (node (lf 11953940559313576148996) (lf 1112503466297262088) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175128745) (lf 990879885126320160) (lf 16175128745) (lf 16175128745))) (node (node (lf 33537051025421) (lf 107212853870620) (lf 33537051025421) (lf 33537051025421)) (node (lf 106114751766697) (lf 7084324427007554584600) (lf 106114751766697) (lf 106114751766697)) (node (lf 647183) (lf 11812134960) (lf 647183) (lf 647183)) (node (lf 8389566549) (lf 8191345275000580702288) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 4764917767) (lf 3326211) (lf 4764917767) (lf 4764917767)) (node (lf 53330676293657) (lf 878300894926897196) (lf 53330676293657) (lf 53330676293657)) (node (lf 12685107355) (lf 8855392004271011168284) (lf 12685107355) (lf 12685107355)) (node (lf 6107586587) (lf 8117504215927661133832) (lf 6107586587) (lf 6107586587))) (node (node (lf 88520417992841) (lf 3522869) (lf 88520417992841) (lf 88520417992841)) (node (lf 8412526040113556504708) (lf 1144024269602144328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 9298113870836938735660) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457250336) (lf 8191345238716696985614) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 14429642887) (lf 3440993) (lf 14429642887) (lf 14429642887)) (node (lf 12684992677) (lf 1008898685172187176) (lf 12684992677) (lf 12684992677)) (node (lf 44535120453641) (lf 882803942785318926) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056427) (lf 107763145932836) (lf 2056427) (lf 2056427))) (node (node (lf 121506572230797) (lf 131954482741360) (lf 121506572230797) (lf 121506572230797)) (node (lf 434227) (lf 6198817663272125448220) (lf 434227) (lf 434227)) (node (lf 132506252353737) (lf 990899682174271556) (lf 132506252353737) (lf 132506252353737)) (lf 974935))) (node (node (node (lf 110511187370119) (lf 3326221) (lf 110511187370119) (lf 110511187370119)) (node (lf 123708011454621) (lf 954870335063883822) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570860077) (lf 9298185919634883772444) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057749) (lf 8117288045344570212364) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 6493974569610265067656) (lf 3440961) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8486285992611741450374) (lf 123158389522528) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35737953509409) (lf 8855337974269622157364) (lf 35737953509409) (lf 35737953509409)) (node (lf 123709890896033) (lf 846761397039104026) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 12416458905) (lf 3482023) (lf 12416458905) (lf 12416458905)) (node (lf 12819243183) (lf 900825488254632000) (lf 12819243183) (lf 12819243183)) (node (lf 647179) (lf 1112485875721568288) (lf 647179) (lf 647179)) (node (lf 1974385) (lf 11811733552) (lf 1974385) (lf 1974385))) (node (node (lf 34636831121435) (lf 107212585238552) (lf 34636831121435) (lf 34636831121435)) (node (lf 134702859460773) (lf 7084306414808068325404) (lf 134702859460773) (lf 134702859460773)) (node (lf 51132995625029) (lf 974918) (lf 51132995625029) (lf 51132995625029)) (lf 16980599019))))) (node (node (node (node (node (lf 286725) (lf 2072701) (lf 286725) (lf 286725)) (node (lf 52229017165839) (lf 878297595318222876) (lf 52229017165839) (lf 52229017165839)) (node (lf 466967) (lf 756690507358601244) (lf 466967) (lf 466967)) (node (lf 1531287651155091524) (lf 13959618640) (lf 1531287651155091524) (lf 1531287651155091524))) (node (node (lf 110512261177481) (lf 3293455) (lf 110512261177481) (lf 110512261177481)) (node (lf 7084274890716363292816) (lf 1080971124630487086) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723839311917) (lf 9372026939125384740892) (lf 68723839311917) (lf 68723839311917)) (node (lf 12839366271999406669852) (lf 7231916387398939181068) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 7674638256168252833928) (lf 3178821) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 31339370061861) (lf 1135032463510175844) (lf 31339370061861) (lf 31339370061861)) (node (lf 11806208974138999439392) (lf 8265042170506912530496) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15101206689) (lf 8191237158922709663770) (lf 15101206689) (lf 15101206689))) (node (node (lf 101715631349897) (lf 3506547) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819226767) (lf 105562780926016) (lf 12819226767) (lf 12819226767)) (node (lf 1679555) (lf 936847139521822752) (lf 1679555) (lf 1679555)) (node (lf 16174948529) (lf 120958090969136) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 1597587) (lf 8523833439) (lf 1597587) (lf 1597587)) (node (lf 122606352326807) (lf 878300893987373086) (lf 122606352326807) (lf 122606352326807)) (node (lf 2023575) (lf 7379481341585722294300) (lf 2023575) (lf 2023575)) (node (lf 12618104422856248672278) (lf 7231763262812585050120) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 112710479126669) (lf 3359007) (lf 112710479126669) (lf 112710479126669)) (node (lf 55528088969251) (lf 954870335869190202) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100906021037) (lf 7379472340983537303592) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701911) (lf 120955675049996) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 14295474329) (lf 3342667) (lf 14295474329) (lf 14295474329)) (node (lf 12416524453) (lf 756690508969213980) (lf 12416524453) (lf 12416524453)) (node (lf 7121298999747529801888) (lf 806232303356608520) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15369543845) (lf 96767761055776) (lf 15369543845) (lf 15369543845))) (node (node (lf 102815008776339) (lf 3539325) (lf 102815008776339) (lf 102815008776339)) (node (lf 11216124835161333678120) (lf 8264843990133075312664) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 990906280989720716) (lf 11006828580) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2056403) (lf 8191291225207982391364) (lf 2056403) (lf 2056403)))) (node (node (node (lf 13221601413) (lf 16175079617) (lf 13221601413) (lf 13221601413)) (node (lf 8191210140077751713934) (lf 878304193193394216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953526441) (lf 9371783744745506291740) (lf 12953526441) (lf 12953526441)) (node (lf 123159665344664) (lf 8191147077034557440008) (lf 123159665344664) (lf 123159665344664))) (node (node (lf 96217938911367) (lf 3506473) (lf 96217938911367) (lf 96217938911367)) (node (lf 125906229436579) (lf 107215269593152) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808193998979228) (lf 6641611587432091074604) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9371954918371161194654) (lf 103363622961166) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 5838659603) (lf 3490135) (lf 5838659603) (lf 5838659603)) (node (lf 128655344107682) (lf 810734804009386014) (lf 128655344107682) (lf 128655344107682)) (node (lf 8412634141899923931268) (lf 12013600776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16174882985) (lf 120957017227296) (lf 16174882985) (lf 16174882985))) (node (node (lf 51131384602653) (lf 107214464483380) (lf 51131384602653) (lf 51131384602653)) (node (lf 132503030833297) (lf 8855220865286147522584) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712209) (lf 936852081955274803) (lf 1712209) (lf 1712209)) (lf 16980549861))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 10625756967207516209176) (lf 1008913530458210348) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 16845856923) (lf 963856090218020892) (lf 16845856923) (lf 16845856923)) (node (lf 14832853147) (lf 78074720927756) (lf 14832853147) (lf 14832853147))) (node (node (lf 114910844559503) (lf 3522871) (lf 114910844559503) (lf 114910844559503)) (node (lf 6912548903) (lf 116561319755860) (lf 6912548903) (lf 6912548903)) (node (lf 12819325103) (lf 8264952088618760306734) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212065) (lf 720660607472500762) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1261025489527685128) (lf 3391845) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 103915728511117) (lf 1008900884195442732) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 12013649934) (lf 14027399365) (lf 14027399365)) (node (lf 7584145455) (lf 122056797306916) (lf 7584145455) (lf 7584145455))) (node (node (lf 103914654638221) (lf 878288798956634136) (lf 103914654638221) (lf 103914654638221)) (node (lf 1532083) (lf 7379409283991684235292) (lf 1532083) (lf 1532083)) (node (lf 8265082710607389065360) (lf 16577495108) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1693419988264583224)))) (node (node (node (node (lf 548871) (lf 1711436586065756220) (lf 548871) (lf 548871)) (node (lf 34636696870927) (lf 900827138327379996) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564857) (lf 6641602571436743295004) (lf 1564857) (lf 1564857)) (node (lf 14832804051) (lf 14765416540) (lf 14832804051) (lf 14832804051))) (node (node (lf 7379454317793297612932) (lf 3490067) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8265006124671624741008) (lf 878307492533633076) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 68723570810909) (lf 7379454321087469649950) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890978005) (lf 846753700457709580) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 10109185075051814371347) (lf 3293509) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 10920724719606218145828) (lf 1135033563021803622) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12953575601) (lf 900825486644019264) (lf 12953575601) (lf 12953575601)) (node (lf 15504023779) (lf 10335338522) (lf 15504023779) (lf 15504023779))) (node (node (lf 1269787) (lf 3408249) (lf 1269787) (lf 1269787)) (node (lf 35737416622125) (lf 1135023663994601556) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794255) (lf 10737836064) (lf 1794255) (lf 1794255)) (node (lf 1007715) (lf 107764756545596) (lf 1007715) (lf 1007715)))) (node (node (node (lf 872488965) (lf 17114816703) (lf 872488965) (lf 872488965)) (node (lf 87421577519247) (lf 954870333990141982) (lf 87421577519247) (lf 87421577519247)) (node (lf 3825639465) (lf 8412499009715336232988) (lf 3825639465) (lf 3825639465)) (node (lf 15101255893) (lf 7674539163777948139528) (lf 15101255893) (lf 15101255893))) (node (node (lf 918828891648401540) (lf 3244321) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 55528357437477) (lf 1035935129162006586) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472885) (lf 8855220874082240544808) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825364418591) (lf 6051252710184853962766) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 14295670941) (lf 3260753) (lf 14295670941) (lf 14295670941)) (node (lf 12416524425) (lf 837755302262030364) (lf 12416524425) (lf 12416524425)) (node (lf 1614019) (lf 882803942382665736) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 103364830920736) (lf 6912794663) (lf 6912794663))) (node (node (lf 981886983952629915) (lf 3441023) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 97318524526737) (lf 7379409281792660979736) (lf 97318524526737) (lf 97318524526737)) (node (lf 663631) (lf 1112496871911751728) (lf 663631) (lf 663631)) (node (lf 9224480056518695862450) (lf 122058944790596) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1105927) (lf 1144052859925168320) (lf 1105927) (lf 1105927)) (node (lf 53328528793629) (lf 1008913530189774888) (lf 53328528793629) (lf 53328528793629)) (node (lf 1531963) (lf 7822320292945868685340) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 8117414143935113560072) (lf 1794139) (lf 1794139))) (node (node (lf 927837190414786694) (lf 3244337) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 125905424130181) (lf 963880284506996808) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592287) (lf 8855220876281263800364) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 8191237152325639897102) (lf 1843297) (lf 1843297))) (node (node (lf 10671562903) (lf 3277149) (lf 10671562903) (lf 10671562903)) (node (lf 26941055082509) (lf 1008893187614048286) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768226848834) (lf 1112492471449255948) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 126459139653800) (lf 7674638258362913259556) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 88521223397517) (lf 109960827043851) (lf 88521223397517) (lf 88521223397517)) (node (lf 7084346957107568115856) (lf 7379562404179991855128) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1513262256791076936) (lf 12617441340) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16443547829))) (node (node (node (lf 9740061028098481635332) (lf 3260681) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 106113677910169) (lf 107213927415852) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222026797) (lf 8486511165991677591580) (lf 35738222026797) (lf 35738222026797)) (node (lf 14698569883) (lf 7674539165976971395084) (lf 14698569883) (lf 14698569883))) (node (node (lf 97317584773261) (lf 3522875) (lf 97317584773261) (lf 97317584773261)) (node (lf 11342766215) (lf 1026938375871692886) (lf 11342766215) (lf 11342766215)) (node (lf 17114325167) (lf 8855337970971087274030) (lf 17114325167) (lf 17114325167)) (node (lf 15101321425) (lf 7674584209669826576410) (lf 15101321425) (lf 15101321425))) (node (node (lf 1261038684137005064) (lf 3539301) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 26941189316623) (lf 1135001673762045996) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712329) (lf 792718200235491354) (lf 1712329) (lf 1712329)) (node (lf 7181492271) (lf 7674728336952530599984) (lf 7181492271) (lf 7181492271))) (node (node (lf 14832345229) (lf 900827138058944536) (lf 14832345229) (lf 14832345229)) (node (lf 93091568025198314593337380) (lf 8412426952121298173980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855446076609772716176) (lf 135803645329478) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8389615723)))) (node (node (node (node (lf 1106053) (lf 16980599005) (lf 1106053) (lf 1106053)) (node (lf 86440483642843358226989070) (lf 1026927927893983260) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564851) (lf 8412490002516081475612) (lf 1564851) (lf 1564851)) (node (lf 1810645) (lf 14899634270) (lf 1810645) (lf 1810645))) (node (node (lf 122891) (lf 3490073) (lf 122891) (lf 122891)) (node (lf 11208532131) (lf 1026927929504596020) (lf 11208532131) (lf 11208532131)) (node (lf 95509714830349899516968988) (lf 7379562407478526738462) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9298167940976811344076) (lf 8117450174931155845132) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 10403111059) (lf 3227975) (lf 10403111059) (lf 10403111059)) (node (lf 92919941079177) (lf 138551552344184) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953559225) (lf 9298239987019668127816) (lf 12953559225) (lf 12953559225)) (node (lf 55531981545509) (lf 122056126218266) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 50029859659795) (lf 3506553) (lf 50029859659795) (lf 50029859659795)) (node (lf 62126769446959) (lf 123154966970464) (lf 62126769446959) (lf 62126769446959)) (node (lf 1925339) (lf 882803944261713956) (lf 1925339) (lf 1925339)) (node (lf 2023669) (lf 114361826410556) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4630618117) (lf 17114833121) (lf 4630618117) (lf 4630618117)) (node (lf 122608365592731) (lf 1035935127282958366) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362543129) (lf 9371729701549977747484) (lf 4362543129) (lf 4362543129)) (node (lf 15101255833) (lf 720650711867850760) (lf 15101255833) (lf 15101255833))) (node (node (lf 25840603750407) (lf 3391779) (lf 25840603750407) (lf 25840603750407)) (node (lf 88255274414894044227608610) (lf 1144021520219095098) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 103915996946589) (lf 7379562412976084877352) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202833862871) (lf 87970459942926) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 954862087250788484) (lf 3391829) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 15772016813) (lf 1008892088102420508) (lf 15772016813) (lf 15772016813)) (node (lf 55531042054213) (lf 135798813409288) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023753) (lf 8191237162221244547104) (lf 15504023753) (lf 15504023753))) (node (node (lf 18143888236557) (lf 107215269134347) (lf 18143888236557) (lf 18143888236557)) (node (lf 106114751783057) (lf 6346436649659320827928) (lf 106114751783057) (lf 106114751783057)) (node (lf 5302181903) (lf 1112510066051481648) (lf 5302181903) (lf 5302181903)) (node (lf 8121131093) (lf 999920069864292422) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 4764803079) (lf 3195139) (lf 4764803079) (lf 4764803079)) (node (lf 35736342732825) (lf 107213658980392) (lf 35736342732825) (lf 35736342732825)) (node (lf 11585104751532957909018) (lf 9371846795140289593372) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869851) (lf 8191237149027105013768) (lf 6241869851) (lf 6241869851))) (node (node (lf 88520417992845) (lf 3424565) (lf 88520417992845) (lf 88520417992845)) (node (lf 8412526040113757855906) (lf 1080973874818842696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341883) (lf 8855301941074556616748) (lf 8523341883) (lf 8523341883)) (node (lf 53332555735073) (lf 8117504219226196017166) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 14429642899) (lf 3277151) (lf 14429642899) (lf 14429642899)) (node (lf 11879686309) (lf 810740301567524904) (lf 11879686309) (lf 11879686309)) (node (lf 1646665) (lf 12013633548) (lf 1646665) (lf 1646665)) (node (lf 876643) (lf 103365099356196) (lf 876643) (lf 876643))) (node (node (lf 12684861595) (lf 123158389719136) (lf 12684861595) (lf 12684861595)) (node (lf 8855301943827497287824) (lf 8855446045267516456984) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 114912724066449) (lf 936856486645727300) (lf 114912724066449) (lf 114912724066449)) (lf 991351))) (node (node (node (lf 9740205152083657170948) (lf 3244301) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 106113677893785) (lf 878304193596047406) (lf 106113677893785) (lf 106113677893785)) (node (lf 33539064504349) (lf 9371954881531346681884) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555817045) (lf 7231844329804901122060) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 114909770817673) (lf 3350935) (lf 114909770817673) (lf 114909770817673)) (node (lf 11745419399) (lf 1144031966183538774) (lf 11745419399) (lf 11745419399)) (node (lf 35738356162593) (lf 1080959576134516782) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843421) (lf 8191147086930162090010) (lf 1843421) (lf 1843421))) (node (node (lf 88520954929289) (lf 3309935) (lf 88520954929289) (lf 88520954929289)) (node (lf 3154436111) (lf 864790094165835828) (lf 3154436111) (lf 3154436111)) (node (lf 647235) (lf 999883785980239898) (lf 647235) (lf 647235)) (node (lf 13503521123394619293742) (lf 936845484885590064) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 1302559) (lf 1026927927625547800) (lf 1302559) (lf 1302559)) (node (lf 12685090997) (lf 9371657643955939688476) (lf 12685090997) (lf 12685090997)) (node (lf 14430150867) (lf 135804584968262) (lf 14430150867) (lf 14430150867)) (lf 8523833435)))) (node (node (node (node (lf 1204359) (lf 16980549821) (lf 1204359) (lf 1204359)) (node (lf 88521357615247) (lf 1135014318951071772) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564823) (lf 9371720694350722990108) (lf 1564823) (lf 1564823)) (node (lf 14832804037) (lf 630578719320277000) (lf 14832804037) (lf 14832804037))) (node (node (lf 1206988890263601156) (lf 3244315) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15235080355) (lf 1135014320561684532) (lf 15235080355) (lf 15235080355)) (node (lf 103916399665325) (lf 8855446048566051340318) (lf 103916399665325) (lf 103916399665325)) (node (lf 9298154428528259072156) (lf 990868890010042380) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 14295441555) (lf 3195211) (lf 14295441555) (lf 14295441555)) (node (lf 101716705222821) (lf 864774701003046936) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115288670369) (lf 9298185957018279116896) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789637) (lf 7231916398394055458848) (lf 15369789637) (lf 15369789637))) (node (node (lf 85232590957988797898440714) (lf 3375485) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 62126769446953) (lf 6198808653873847435288) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027432077) (lf 990890335318802468) (lf 14027432077) (lf 14027432077)) (node (lf 2007219) (lf 990899676335620164) (lf 2007219) (lf 2007219)))) (node (node (node (lf 11074084997) (lf 17114603713) (lf 11074084997) (lf 11074084997)) (node (lf 8191075032088930599054) (lf 1144021518340046878) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8120639513) (lf 8412553052910864777244) (lf 8120639513) (lf 8120639513)) (node (lf 14295834777) (lf 90169080578056) (lf 14295834777) (lf 14295834777))) (node (node (lf 9961593105864873598986) (lf 3375401) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 88255274414894044227608580) (lf 1008913531800387648) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7084401006900703232156) (lf 8265096200508301541416) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202699579599) (lf 7231916388498450808846) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1677910035) (lf 3359063) (lf 1677910035) (lf 1677910035)) (node (lf 12550791331) (lf 1134992877669023772) (lf 12550791331) (lf 12550791331)) (node (lf 97926681115941660810297348) (lf 990890333439754248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503794345) (lf 10737991712) (lf 15503794345) (lf 15503794345))) (node (node (lf 51129237069837) (lf 107212988088350) (lf 51129237069837) (lf 51129237069837)) (node (lf 97318390276241) (lf 8855211858086892765208) (lf 97318390276241) (lf 97318390276241)) (node (lf 14966989007) (lf 16577331248) (lf 14966989007) (lf 14966989007)) (node (lf 8389566517) (lf 120960238452816) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 10625612834976808796184) (lf 878304193461829676) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 16845873339) (lf 954848890963263516) (lf 16845873339) (lf 16845873339)) (node (lf 8255135771) (lf 114358336749576) (lf 8255135771) (lf 8255135771))) (node (node (lf 97316511015049) (lf 3359031) (lf 97316511015049) (lf 97316511015049)) (node (lf 8412526040113757855876) (lf 1008922877850550356) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575611) (lf 8855446056262632734764) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401323032608) (lf 120955809267726) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 7895918115861830975622) (lf 3490145) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11611185293) (lf 1080956279210246184) (lf 11611185293) (lf 11611185293)) (node (lf 44535120437257) (lf 98415820718094) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584178279) (lf 11006427172) (lf 7584178279) (lf 7584178279))) (node (node (lf 121508719730843) (lf 13087408248) (lf 121508719730843) (lf 121508719730843)) (node (lf 483379) (lf 6346391615862070296604) (lf 483379) (lf 483379)) (node (lf 123709085524113) (lf 1112510067393658948) (lf 123709085524113) (lf 123709085524113)) (lf 2089207))) (node (node (node (lf 92918464454789) (lf 3162383) (lf 92918464454789) (lf 92918464454789)) (node (lf 106113677861009) (lf 963877534318641198) (lf 106113677861009) (lf 106113677861009)) (node (lf 68723570860061) (lf 9371972895929856196636) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 8191075021639542636556) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 7674566190327676371080) (lf 3473729) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1384489) (lf 1135030264486920288) (lf 1384489) (lf 1384489)) (node (lf 11806208975238779568176) (lf 8855446060660679245876) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101304993) (lf 8117414153830718210074) (lf 15101304993) (lf 15101304993))) (node (node (lf 1319065) (lf 3359091) (lf 1319065) (lf 1319065)) (node (lf 11879702671) (lf 963875883037933632) (lf 11879702671) (lf 11879702671)) (node (lf 876635) (lf 846764694902824992) (lf 876635) (lf 876635)) (node (lf 7583965233) (lf 8117504237917893689392) (lf 7583965233) (lf 7583965233))) (node (node (lf 52229017165851) (lf 1135014318682636312) (lf 52229017165851) (lf 52229017165851)) (node (lf 16443220149) (lf 7379454319987958022172) (lf 16443220149) (lf 16443220149)) (node (lf 64327672045637) (lf 2023494) (lf 64327672045637) (lf 64327672045637)) (lf 16980598971))))))
set_option maxRecDepth 524288 in
private def p41596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23ce2d784951cda226c27d88f29cdb0d2c1a68f5f1f6a036c80f48f38b5e23cc7364ee78cda06ca736c5a921e6396a479c5a90af23ed406d859f019a034400f80170046013c1b68fe3074a2334467899d131623cc4a6886d092e0fb41af83371ebe166418480310cc201bc7dc81610d1617ec09b489b892a16bc2d48f3b01b6167c43ec7830dde17aa24ac495036a21f47958e8f036e071477e8f93046a43ba43ec87d046a39b477381bd1cf121f60da887d1cf243ac736487d836a070c0e481bd1e7a43bc77344959f2a12540fb82351d4215dc79f84fb0b5e15f42bc80a110f621cc43a89591336267446988f5113622b41d283a9092e097c7da8f0f06da0fb40cd810910fa396c02f80e11fbd21f60b083091ebe012409881370c2e07d224ac4950aef0d4475044958b5243944ce88cd1e7e13ec1d2836d01a6017c72d8ea121ca267446683a9061216a41d2836d01a6008c0108017003e0bfc2be8577005e02846ff8dfb1ebe21ec43e895911ee23d44888497092a0fb422782db06921c5439087250e4e165c3ae87af1f4615042fd86290bf1441e47b887ca20b0584038510382c204c2372c6610b4a07bc37290faa2030d7c05950ff92ea22c2736c1c3037239b2867c349219e0d1287ec99d129943ee30b8698a1f30d7c16a50f781a243d6069805f020d438633090e0a1e7017c06a80cca1e314bc2d180470e4e151a877c113196143b602f80dd0199439675085a90afa21d487280a100be070c06680dd1e7d43ae08990e98cda06b2873c5a501ae07a405650e590ea396c75090e3805e027a870c6e10d91437e2c4858521bb1f8c3ef86c2a1b7162c1c2829d068543660058072a1af07ac14850d5805e01ca869c133095a04da868c82121a122864ba88a0a1a3185c0f8869aa19f0a641b550cd85320d22865c041011d432640c881f0f5d431e14c82d8a18b05fc861c61b026543062888523085142fe2c390bd87d60fa401550bb92b2234a85cc22b0d89420601b9080a16f0cbc0c0808ea10b012c2d09084a16b08941148428a167168c05946cb809a1522363c6cb0b1e1b1a858c5910b2e1b12857c0410ad61522856c07110ff21fc4cd8868a1571e0c2f550a982fe0a42853c413081e091a852c6e70d39249e4938582a147242449550a1806e427e04f85cf213b21f447b8932a137027c84cc87700e6425e4c5886ca0cf111c04749a9a0ce26a284ad04b07e111561ef819308a9424e0dd909187be1152847c413081e08f2846c9ab1351422e32d82110335422683f809ea10f2204484c99d121142163098544a1073f9c4395081813a14ec83fc87d11ee244283ec9171316220a83dc953133624a2481c903120a269a83cc1830115235e4c988d691d326ac47448d58e121c6a430c8d708a62184476485f90be23541f85053a0a60fc283bc56f0bc941d60c4808aa0e7062414550718c121eba82ac7d708664152837c17f026141b60c18136a0d704b434c493f8fae1edc09187e720ce24fa7f9c30f08163fcc45f48dd85ca4192432c86511b90fc61ee83f09cf7268c49b4e779cf239dc2ac8e7aa0d341740b5506793562632832c43d20b71f5c82d5063a0b20c4a462c97d1189418647e89919326264282fc16d20bb225c4cb505b86261f9c82cc8c512fa265282bc43d0fae0f743dc82ab20ab1f9c1f79053a092263a121c617027108fe11f841f0485218e2f88863127a180a828c99d1159413e4328902a09b1bd434c497f93462252433c86712fe1e52825c8fb2093268c46a48df90ce237c205504791fa230e4c988c292e326ac4b8504582d2410e2058ff3112525ee4be897aa0831ea4214503f8aea0624047503d8ab234d244bc863112d40ee1f387df10021eba819c7db0e1240ca201c3e5080540e60c1808ea06f1fcc229c3df08a540d6157830e9c4326ac49f4e1d9c4238742ac8e1ea067153439850318df205fc0f28290a05f0a641a14cb3852e0bf2658c667035911de5fe8cb108ee32ca816c7c9104940ae26685052053102c7f988f8a04f187c34c50258446408e08981aca043011c056501f808a3f8a80ec1e12037010c05650198a42143c214490b9316242a80bc5a5008607bc0564fd9808e3f6280ac0470b4602ba809c365015d404601a834f013e0e8c43a899d1199403e06680cf011a022c0ad84ed201b112c7ed485b813e21dc42d890b0a79402e43c900992ea253a803c17b026122f64ac88bc88b7116c11081aaa00b0dd47ff4fe1806a3f8404fc095013d3ff60798ffca00700e4184855b2003015c0394fff812e02f27fec35b1fc53fee1bf80ce9ff3008400d8ff7865a02327fac6270f2a25044d189809227266c4894ff39356237a7f8c36d0efa0f4a7f7c05b01793fb6194808c9fd721cc7f4c99b10fd05de0bb84289fcf266c44d4fe5913a26744404fe38b3e02ba7f0c2b910ee22ee4c588ba9fbf170406745ef8b1616442f345ed8bda16142f74fdd8cfa1ef4408495f92c2257a091c5f10c4d046e08d812300553f6e3f082f108510b3e275880108d10b0e16182cf00553f662d185469faf133c12a85049fab1f7c7e9c2f90e6533ee219843919f53f4631681530c993f3e384871c9f9b0efc052836a9f9710b41ee82b309020fba7e4c32b063610a268ec7db0fba34727e3c42d08da13fa7e2c39d071e33da3f2c7d70fc9) (q (ReplayFast.packedGroup 6 0x1e5248ec9850f29160e491858291cb24842c148e3923e160a470c9250b0522de48e858288172394205489191c6102a445c8e108150a5645b8294821f222c087488f911e043a446c891021d215e446810e802b215c00a485d90ba005242cc8590029215642a80149fdf16dc04b8feea15f14bc85746cb8a5e1b2a419c7df106517e629885f88a8b14bc2a24fd38fc23f4a399c7e10e653f2e3e18fca8e2714cc38945438a5e150a2a5c52f0a95152629785488a8f14bc2a3462d8fc618b2842c52f210944f62e0913c9a3b1f5c68e4fd98a5e3f628dcc0e306fe087c0688591205d25d62fd869892af25d44ab51b7804a0ce40d851b586ae40ba8d9c42902fa0fe409851b1921221aa8d7c35705b146b63c28850a3570c8c16c516d8cca45b28d4c4670f5d409e2d09026a34b038c8d251a78b0a163c34c51a58a4a1bfc3c28291051a08a41128fc903160f5c1c090b4a3470e04214497792b225da85cc5c3217146860b08646a33f1c7c39187aea33b0d5c1bf8299068240bc2c8875d08d203428cdc5c30cc21b9c85c51998a5e15a4842518d82f646328cbc51f231d45f607a857522f9465602482d8817b016c04b852d10d6220448a807100e602ec05e8551028613641728ff2a3271ffc1a35191812e21ac4408071017605840fb8288a31f01848c75187812a461a8c5c0e92315463e0318428a31b46340994ff3a1aa01c421d8ff2a31b007c044518b8b4a07a401d80aca31317ec8c251838ab200dc8c185d0a30f00bc8c3487191ee21c28c3d1832301461631081610c8932c60e98cb0a30724ac43a809ca30315742e8517f86961d541b68342a2fb0624049c32d0123024400b8092a2f714bc2d08613009a15128bcc05721a945de2b7864a85bf0c9c21442d785be006c16b51758f8e20928b9c441089204c28b8c443026145be1178428a2db198c3d7497f8b6a25fa8b5c5750115239e19784289163102c48288e6913b267444e457d84ce01d42be88b0a2c3011416d511b804a04da828c4470a4d40363ad911a9e5b10a4033838501a52536828894c9e1719343a9900d0e913bfe3a987510e1e1cca771c5b51e153a46297859b0a8939d6336823522c139ae7718e751cd606ec7484ee39dc606dc0e28efe9dc73cb40df8ee2a2d321ac43ac99d10e91bee37d85e4a2cf1ba42f251658a5e01342a342cf87ce0b3a4a7c27310a124364a789751219458e3308698a2c306b400f80cca2bf087c877515d8e0e45428adc387085139f602f803d011111a61f384e908d139c6271852708260902734ce69038606e40e38e709cd339f40e481c11cd139f673e81bd1dd145661f38468a2af13ec1d251558eba1eba03bc5b500ed454e0c4828ea25b0784896514f86be452614c834692e7264c4b948d3802e234a884c5f70f5d26064c08794a157010c0ea8113027123ce01082d891a7008416a487d8a5e15b4842457d92ea21ba03bc0771f29125611a90ea80ef442478587011e1612542cf85a9215501d603b800100e91256785914f1f4621f4785878322923a847dc81c90aee15f401b80a310ea26744358dfb1bfe3c2c2d484950456039487680cd0bda013c03380650aae23cc8608161051d125624a91491d423ee40e485770afa00dc051887b12b2234c78588070b523cfc27d83a9074a0db48aa856f22a617928aacb3b01a208d40fa515385fe37fc1c585d71092214c3a887531062149c38784110e6545462b785eca29f16a48a6c7830b364532467c41f0a4d21b6436898b119d452678586f522923c2a8a6c5650bc9452e30f852f0096152a8a4c59d0b5241de3c19076a28f21e48a2d0ff04cd450e4c8895ca157036c85549439326250a8a0c29905b544fe299875b0b3144ee3ae913aa27b017c07080cca2771d6c3d7513980be035406750a58cc2429289bc0d5202d44d602f803b01aa0232899c933116b23dc45a513189f6098a897d0c110a544b60bf8288a257113c1a451298882149a893c52f008215ac2a3512580420d22785c5af1f6925fe2d78f0a926f25fc49b512383de4402890c59f01e2407288fc1610265447633681aea2370a841a451198f361e9441251178ae617b2880c0452201445629987aea22700940985111814a04c2887c35f205d443614c8340a2170a6416a4495892a44262de8ed49f23073c7c880aca1f7112429350e5826e0fb415f4fdfa1820a3a7c8c58903593c2e2dc8fb2892b16bc785849501ae3ed42cf87070b5242aa785cf9510fa12542d785771f6a03942d4822b0de24394068899d06da23341d284f31cdb05fc14748f39d42396c017807091a300640d8489b8b4a077433390fa892b125443ec5b91f7512562d7849510fa06d444d88f31f21226e43e81b5092a16bc44d823511a223ce06d859f2035234679d81b91e15226e43e81b5092a16bc2d4889b0372071c46880db0b3e033400b80ac91a33c2c8778fb090fb234424a85af1f22167c06d85a910f9234624a88f303ee08ec11a82391e7e3c3c27d85af1cda15f42bc8dff1bf63ed406d859f21f23d7c8848e5b00be00ec7ef8fe306da0e1419983a508522334468899d12ea2274458819b04be04240b0802b0112111c4e651098b5215f42bc803106120ea446688cf11a226744c58975113a21b4458819b04c6002c36780730aae179a87cc35f203d3bf6022829921f1) (ReplayFast.packedGroup 6 0x24340c3530988661f9a983c69d0d321f243fe87aea60b17ec29d530389d206c2980c953101d4bfe10386d325494bf60c392991112254297dc75d0b314be602385a325ef03ac1ad80aea5eb011c2d186130ad21512979c6e10d2d4bc632788b6a5df0fb415a529d863a239a0c6c18d25394bb60c6817922b54bae2ba805f011602340c68179063a456c214823301954ba62dc88b6a34703348d180cea4db49b405152e78a6e2b02972c1a3069140e61949038a2b70e148ad52e3847208ec21452e18c42153a8d1c4ed23454b7e36590cb059a04d296ec5fb030f1b4c0c352db83b24b6608981b0a5af21ac96ac875237143960b0806d21c90af6084801102720fb415e52d38d121d64968c867133e203a967c16104c14b363be8750a5970b1c01552c98c364b1e39386caa58b0984961c109223d4b060ff865b03354afe37b8696a57b1ccc3a5516f80ca019c214465f846645ba32ec65d0cbe180c95dc93d124124ee2f887090c061c744b3893aa57316d42a849418be2189c3018e7b12814ace04592b3011d4ade45889490c4e048c3298686a56b195c0fd920103354ace1968102a56306048c752af80420b6a956c185255705d421452a982ca22c44a452a783ee02ea952d29925470984950d0ff11094a7e01e9038a01f0764807529d82e610a294dc5bd01754a662dd820701754a5e0899295807a4a4e30b818302654a4631485f8a51f016c2db81fb036e4a3605d8feb01394a2e395874ea35f0a648d7528980a201c2943d26d01394a161a1834705da4a0e2738388a503035c80e527f869e027a93ec2a10e2549ee9358fee812703d4049527986f60d0a93bc5bb042202fa93ac1310fa204ca939c7ff08d143b611585c321d949c630b8134a4df110c20151bb831246ea936d07f0a7949ae4408875013d49a609881330fa2100a09dc13b0569499e4718954a4cb19c423381b0a4c73f243a8526185fe01ca861c04b2185497e1a790e324bb4964439525b8c3221fc03752599fd2186291dc5bb2475495e08a85f8a4870d3c184924322f104ee1f681358276006409a5255869e0c24929d0e322d24352928c00d1fc1493e0c58290a49b0d2c04f524b8cde1eba924c21f239d491e02482d9004a04ca8e5c21f2396473a91ed23d013949161a79003248745a487152419102220c43a8909212e485e90b90e2a47f1c740b4889912dd431602590c4a47b21dc84b8070a477084405d52398c42192a918d231075148de7f58feea46b220443a80a0a4671c14429523189e60a3a917c705245b214c428922b8ff620ca914c4eb244f2004419522592b2225248ec71d12ce2472911c0cd00ca10a28eac2a1068d18662de91d48c17182c30c87ae833f195c0cf41878ca21a1a0bbc18702ed4886488921fa20e027290ec551243714ec90cc913120d485e01b855b22f24856157853ca427139c8ac5211825e0b728f7c0410c3647ba907c875013948360218138a41701141b280aaa4131c14326520781ae405a902c80308d105660aa81590055480e7f480baa403228444280baa3fb05fc8fe51ff85fe0e8a8fec705051147ee00f808aa3f303a480e45478a8e15148fbc60b0f9a1c7c3d751f5a2b24032895d12b033d47ce30d8544a3e30db47ff51ef8ad615128f6c343068a0a4c2278859113e067a895c293225547ae2ab9084a3d346c429e51e78b0a02b28f2c1890121477e02291dea3c71c1414651e1a31e02228efc35f015547761ad80aaa043168c81051db8a4a0a3a8ecc35b2029475e0f080aaa3ab014480251d38e0a192a8e8c6210c85473e0e69022a39b1cac3108554a397163c1bf80d0a393194449351c78cae06728e2c1cd201d470e00d8342a3831c14292817f051546fe3958554a36701248d951bd92ee1dda8ddc03f064202228cbc50d232d46e6017809ca29716848a55187844e10a28c0c051017505f60b8817d085142de4198850a11701447ff50818b220d0a83bc8731fd241561ba80bea01f044c0994ff3813e00047ff4fd18652023a7e3c3751fdd39d6108896b1357002c05d49a380a226864398fe91ffd26760178ff29337017c8074993812a420242dc03710b5262e3f18fd0931316ac8c349878b5646024c2c7b920a9260e1ab91b893031c0483b497d807a42da4b5c09921151cc63ed87308a7714ac29d453f8a5614fa2a0c52b0a8114e629585388a7b14ac29e445787be115a313c7dd0c4d048e3ee81228fd31f5c3f447e78fae1f9a415c7d9105515562968554834302640d04199813206620cfc099033d067604c819c8a9f14b42a745538a5a154a0cdc099033502fe04b80be87df0f741f743f387ba0fca05cc097017102ee04b80ba8aa314b42a8496989963f1a04ec0950139028604a80a0814702540514961839a457a482c5c31ce92236482888c91df24144774899920a226248fc993123d22464c988909273264c4b448f7932624e242ec8f710b9222647b888891c726744714015933a005245cc99d1171223e4b0888e928f25844a3493d92c224f2452c9611149259e4be896a923725f448d49599346260214ac9a30529215e4d1885692a7268c4d049259346259a475c9a311d5043e4d5810e914f26ac45348f592b223d242cc98b10b1245e4c58916916f266c45b485593362152491c99b12a51e564c487949243261c3ca491f9306))) (q (ReplayFast.packedGroup 6 0x21dc84b88731226015c2da8071230a15428a9c0f70e06454a8b2c59b22c94bee2d785d0a3871d6448e508181b20dfc8e180af002e006c84080cea3870dfc2c2858b23864bea1fec3fd0f5d520e27d83a881e7167c0799012a86f1ba4a1b54818cae06ec0cd547f80760d847f1547d8386028aa3dc0330abe14ea89cc05f01aa43ce89c90f327a151e601b853aa7c3244c7f4805b279602ec31093e08df7167437d5477853211741a3547580ae154aa39c6e30bcd25d60da8974a8e316744c0546f819a0a3c0328067218151b638085eca8d71c0432654698e02179a90fc1c50d12487c4a8500ba1060272303d00b01411806303878d0c0110c62188168880f052c091416f8cfa1ef4303416782de101c0b35467805e516aa32c5a30a894dfe0ee937ea8c715bc7c154619cea21ca8d0c6212341517e2af80510b6221cc43b8fe9212e3ffc05d80732832050426c82e508764112a2ec1bd1ce9152e023854aa8b701442d89369a6d201c2a2cc57128af060c32654559316190aa29c0570ab601c288dc04922360b72a28c30f289f41643f3544d85320b728a0d14106d5512e3c385e4a74b0fcc82493a4a89317c430153a5931e4e92a23c2ab1eb9493643a924ca88b0edc1a15443855e3c72a20c1b7276d50fe0ff8be6a87b24944c7543b8abe173aa1cc017255d50de2df85e6a86b16bc3bf85d0a867012409b802505b54c76265931ca86316dc9e5542f8b62173aa16c211230150ae022835f015d50a61a980a296732ccc59a85371671509e2e080cca84b07c409a54238f6e1f9aa10c5a503e602caa0fc12b023e00aa5b1cb670b962d8aa0ec05126ce01ca121c3e507d6090aa0dd4071d1547a60a7824682a300cc8f49418829b05440a6802aa833157c0198070a82f00dc04f54158b623ffa856c5b100a242b47ff520d87ca0fac906541383d65046410869a9ceb3f9c7f485bb1ce9503e43a892b0ba15036392836a917722ec44f540b8fc6191a70fc05100b6387a943c037250d055e0ab802aa813185c34d5407a80e3dac1a98f52a80f0d441a78f56a80b0d3474240b980a202e2823c4cd07260b9482354038c2a45b2a00c5b1017d4ffe2d885d0a6131ee498453fd8aea192a9fdc037211214ea9fcc5ab0ba14fde01893f580a201ca9f9c5970b1202cc9f8c01b068d4fbe024813090b714ac42d53ed80ae4e3a9a2c3a500ee42ec9a253eb8e920cc41658346a7d30e9499e8fee92d73f944b553e79ace3fbc6fd53e5a31e023a9f1c0512407480c43953e183ee1b129efc9ab03354f7601d80e90115402e8058686a7b719442d688e2a7b321dc43a890b125614ec2e785fb0d9e1a6a350c05b0aa51a6e34d85890d414f5e2cf80db01594f562c58348a7a700dc9b553d181160234176818ca79f0dfc9e6c51907a94f2e02d8550a7931c1428e8290a78f42742e953c5805e014484580bb21aa01c426c8141071a0b944ce53c38ab24d3a0c0c18107ee04c29e0c58b0b1211740d893bf804a0d1a9dec0570aa14eee851853aa77306fc9dbc0370139479e01d91e72271411e21a9046a76b044c9d9c45d03614ec63da87e4a0cb01b483249639132258a9d7c02b217a0bcc21450478626411c282416d8282094c0b653ad84da031412253ab802e008416e53a98ab2173a9d3c59d0dfa17aa9d2c7b90fcd4e8e26f9158a7431ef421b939f890a0fc29cec7b702d241743f3539b89a214029ccc4cf0a0111a60d18468a72f133c9cac4390fce4e4e8308500a7231c14323538f8b6217449ab8ffe809b013414c87272355467636885cc9307260c8ce538da68e261a332c3570532165c3338665205e0d1c1be9158a7170d94059538989e220ca809c04520254e1e84b9318a623015c328931091b3231446c5303a606408a9c2c70902ca230618788c10e394e0e02b80330a5621ac48a892b00e215442e781630daa096404e899310ee250448587c10a794e06071822b051d46960f291a4a6ff199c34c537d86da3fba460c92511814dee2cb8698a6f31f9c83084fea6ef010c9bac1ef01654dce336937183aa408a9b7d36d213a4d3a9b6c02f26d7071404e5369a69a173a9b3d20310d140960e69024a6cb1c9c8a5536390b221da9b0c5c3045603329afc22b05194d7629283d8a6b7480c49453598dae07ec2d893530b9d4d5e4448932a6ab22dc494535392523fa48c0535183f602ea9a7c6d70b9d4d364388932a69700549a4c85711154d1e48b892ca68b24c42e85343a13a027a9a0c65711c54cfe93a87aea67b3fa4465533b8b76081c05f53399fd24c6a99bc01f011d4cd63368244a667168c8f753319102242429d532f806616dc2ad9181210e14f2986c7cf261946f6320902691c346f44705267a4ce1aca8b5c18322d54cb63ff9158a657058409b53298056048416e52fb81b24bea993c2ff07a54bee1ad92faa64b21c40395219a43214f2991c6eb0c8d4c8611c80cca5f70dfc05780cf0b1600841a1466b8cd64bea98fc0430b4647ca98ec8b113314c6e02d85b701754c66019853b223e01c2988c6550ca600cc2ad855100e2050c98853178b7a460288fc5fb223d4c568809268a627029409953118a7614f42a885530bfe1c247fa530f8aea0242986c2d1080547ce2b491f2a1e743cc2769138a61702941a1490d921a14ea97bc03b25ed40162de9004921b) (q (ReplayFast.packedGroup 6 0x24a44418917110221d40538e590efa378c6f38e9b020652649fc85d31eba155c367803f0652062404791d30c9a018403186210bee43042aa862d0e561d3c39287210f5e20b44268819102e3e3c7d691ff86a2072405051d78b5e016c3c28f7506ea3ffc7f48929110e42ec4408875014e39643be91d71d3652649fc8f5d0aae0ca4a5e51d78f0a3dd41ba85af0efa475c79c91ff06960e9427d94d2a3ff029c72c803b0efa02bc2e985a52679475e2d780a71cb21e147ba877d0ba650d42ab818923ae47fc048515fa2be3a6c0538e59294300ec02f80d522d548c62ba8e58a3cb022c3a38088a2bf16bc0538e590f0a3dd43be915f119a24aca1a85d30aae1b3ca508f5d069e536432693fd0bee4794a6d8f38a3cb1b3c0538e590f0a3dd43be90ed01ba18b48f2815b05fe48c2a6dc6d70c2e3eb2a6cc0a703063962a50c7851eea457c49594350aae029c72c805f207300fc81c515f8f0a3dd443a915f1eba526601a927ea2bf21d40538e590f0a3dd414c94a1014206d4a4c835d1f1e07240de81c31f5a3c248af8f38a933029c72c8329007e017c16a82d907f61d047c7808d0386037479c40a78efa029c74d802f0f063ea47d18987295a24ac43a9499013d4ece33393b2a9af185c32654cf90461ebaa4cc7851eea029c74d83511f1e0d2ca4c54c38852456c22c8340a9770c241a783a8a93711740d553b583ae4ed2a4cc7851eea0bfc1848f5d07f60124885542d90425262a15c3f5064e0b529ebc1d520354dd61a69482a67b1b5c7d652598c320dd488140a9a4b224a2053c7851eea029c76880a90c3148e62dd942c81531df47f489290f0602a2881d33d074502c60788361016143e60229374a1c307cc2d2804309ef0d8405942658dae174a053c2651e1213dc2cf80a684cb075413250b181b643e227bd42b01b6029e27b8f390f0a3dd413280a70d9e1df40548933116a4384a6744f783c209961328f3901ae477c27b426584ca1bdc05342658f0a3dd405386cf0efa3eb427b804527ae02a4495893321fa227445a90b12472528c7c7826507f606eca4082610212440a91cc045016616240fb90231e1243860ff86eb1f5d42c61af84f6814f1e147ba877d09ee011491c80db01ae3ea479c80a7216207dc8708fad0dae02a449988b52946533c7c7937586d202ca870c0a7224613da858c0a7247213dc02290b11f5a4dd406b8f3901b63ea405283692976526c36a8faf0b86198487088350d3952ee7c78f390372530aa4dcf390f0a3dd47c784fb17da312c421869d0cc2199c7d781ff1e1142c627b835f0efa48e406d80d71e7202a449988b51f521b5c05384f7008a1e147ba80b3299e42c47d781ff03aa3c22858d23901b61df405484f7008a029c0598fa91f4624a448985ab0aba4ef431081ed03aa42c436382cf229d02a6a6b8fa8814f48e406b8f3901b63ea427b85850b12169405380a91f5a1b5ca4d94d917da3ce43c28f7520463c240ff8faf0d9220d441e8c4b09f652eaa6cc1bb20463c22a4dd23901ae3ce406d8fa90b4a3eb436b80a9014e13dc3c28f750efa07dc06294d7125624cc87e88b529463e3c13281bb182a30b41c7826284cb3c24a4d8651008a0fec08990ab026217ec0b0868504ca201c27984c6a47313dc022877d285616142c5859f0b4a3ea47d6835f221e477c1c283870532453c0da844f0b5e48e40fb81a31e12195c0ce88a1125e535e4c38fa2a4731df46f18de7019a3e8c02780650aba261c2148929064e244c16c82d50aa21d042229238a85750ac27b54d588960cc2a68d34d0ba913de7ae80310f0a3dd4184877d09ee036ca688fa889ef13dca6a8fa90b82167ca3454d58f0a3dd47ae803106121df4a68cfa3295f015c2ae94ae90bf1bc42f344fd8b3e50da27bcf5d00621e147ba83090efa155c27b856f1f5213f474d94d11da2217ca6a8faf202e3eb436b8f3926c23e8c02794afa95e261aa6ac55729a23b4442f86d1202e3eb2a69c3611f1d53463c28f7500620c243be94b090bf035c79c85dd8daa1b5c7d786e51f5913f63c28f751f520c243be94ad1f4513de3a38f5d0aae00c43c28f7506121df427e85e109ed13f62ab80310f0a3dd4184877d16ba177427bcfa90baa24b484b807300ae3e8a15ac031061217544958931125a22e485d90970752520c03984fd09ee00340298055056a0ae444587c310bd533e0da913103da3e3aa66c5d3125621d444e809d000a4b02a65c34b205d53262318340a98f162c1a354c5889e453aa61d0ef1e115306220918ea97f165401545cda6aa1732840c35b2101016602c8201017552f60c18090a6cf4d9c03854bb9f1e0fec26348f3802e23caa5cc5b528e952de01f91aea96b256c44480baa9670d0401281b0a96316c402885d1295f4d3403954ad8aba261c9a691789fc700ec7f154ab836600941a054a9a16a032a8ebc1890d9e475c74d83511f1e1474a53c1e30521435e28c90d6a3af0d2c01d80e923ad045e08b821d035952961b081e70155528e0e39130a94300f41a5834f06a23d747c782990652527e1fd82d4a93b0d74817549b9e123ebc0eb8494a933078c28e84c6a92f0c5c14b82d4a92b06fc0cd54938da252462d685d2a70716ac9c1548f80821522a46c43307e5522e1ef84d51161522617394878e121cc2a42c45d06894f862db93e0a30b) (ReplayFast.packedGroup 6 0x5372a09c7b50fcd4eb6017947c830300f40c0498381c6260a9bbc4ed2759043e1f1810e911f0f8c447488d87c6223214ac3e10529215e1f18856930b0f744c25291886653f293fc03f292d3e4606b8f90a4fb1344a7b46a18b6e1a828f9c4d729d9479e3dc948ca2ff0d74a3b508381da51fa83dc6ff282540e606a91e6809b0d5c0264fe5809647ca334c669252137ce2d2937683e716940f94de9895e53ea6e3c04728c9152e2d1854a9b8b1d6c93e41a19fca06826d9cd8b0ba136c607a8dab8a320f626cdc5bd2115362e851853c9b0b15d43a94d7783b24a5a6b8c4e91adb053c1224d3989c20e22699c715218d348e194809087b71944359419f8b7a14ac04b819f0ca236140cf86511a6634e42b883db2afa363a1edc5bd006e14ac04b83e307c20084027885510b221cc44188e5013e45fc7ff419f9ada34cc0c18d390ae200f40cf83db1a4635dc0898d711b1603dc381957d039a088414894c1026135c66b6852b012e07149b1805b1be535b669981831a7215c401e819f0a56025c6b693d3038a21ec9b188f5009e016c0458d7101f219b46d89569276a37126b6cd331a721ba40c185710b7a00dc295809707c60f846cd8859110602ec0fb8d6c9b37013c02d95809adb067c69c8d330a56025c9b181b5039255fc6b64d85a7a61b4c10388731fd2248c45b80bf1b071dc435a4d7f8ed21ad26bac6510da21d8c3b8949320f61ad26b7c7631ffd34e669c8d330b7a00dc295809707c60f840c18de900b621649b18883036a07240e290050176371c6c28db303ee146407a82869a7334cc01e809b012e02d4abc81831a7209240e2957b2aea4aca69cc1832af2067c2de80370a56025c1f183e11b0635c48128575012637cc6d886d10efe174c4958875002a49fc02790391b3534ce6b78d33033e16f401b852b012e0f8c1f080512aee21649b18d75110606d40e481130176420c6e34d339a7255e4699421d8226116c28c81cd276a11741ac85972a3a0d1c25f8345043a008400d83f7275d35be2de80370a56025c1f183e11a8a014442c819f26c6220c0da81c9038a186405d81f71ada56146b795711b5535b66b695711afd5616381817f01f60a22ac1c1f72ae15606abe8d82a2d700f48b54ff781f23fdaabfc0f7051155a61a8956884430734110951d09be0a2aabec0f720e955ee295804f26c607146c155798b6200dc295809707c60f8402d855910aa4d8c48389290a7619fc2e755778b6200dc295809707c60f84028885526c6241c494947b293719fca1d508383ee526a0cfc1bf2772420c0cf55758aae55d49e98875125654a46f455758aae14ac4c993b70bf621cc7f3819f1ae2360cab9c03d02f647120cfc3e307be067a9b1c3e307c200dc9b193b6aae3044ca4d556f8dce1a62a4fc049293d25d6a3c8975276d55b62958992aad7217449950b3808e42ca877c1d921dd55a61ef83dd0386559e27d8492aacb015ca0c55638b561574a3a52f38cc24bca22dc1d108b555861ac845906fa0d02aafc459068941d601e9074aabb16fc37d555b86ea4042aacc18d011d4a4e0c19292aaaf099484e94d8aaab017c06e9074aaa700a41a1555180760d6c07580aaaa9f06b42c780ccaa9b241c4888fe910e24f12aa5c0512321552608e802aaa8f16b436885ceaa8b17ec9fd552f8b5a54baaa1c051253146ae02491aaaa831c548ca553f8ca21a2288ac531222954f62d2937703de010c0898667215604cc34f87cb088a0d7c201553b809e4c62a9cc113263154de2b490f0aa6b075424a51658ace4592993c36d264d45963939164aa6714b432885b3116d40963369024aa631caca3a53538b624d4c9a7537f920e24444858fe910e224b47ff8073072a1742902c5a526fd06a60d49204aa5f1b542e7552d8f0e1bea9e5c55b279552d610385bb0da61944a5a552b822606caa94c5b1269d549e2dd80baaa4b17eca3c51f1a3e20d0a992d3251221548e38185ecaa431e1c2f652e98ca24ba2a8fc34f01454a9610392a490bf16fc42f44fd81da15cc27e551d822606aaa8dc62b0d8954663f98810aa1b1f0c1f84e6b8f765432734ce691cd5545e3548406aa2b121c40755138f6a544621e87e6aa1f123415983eeaa1b1fcc23e880eaa1710fca115509887a1fa2a74c4d729d1541e0a18168a06f23a481b48618fe621841f753798f724de2a82c06d0625540e3d987e6aa030b9418754ff8f7e0fc2a7ec7b907dd53ee22094f98f96100aa7bc7ed105553d62d893e3a7c646e2a79c953131d4e563d99394a92b195ca4a9083014153c62fd8540a9df208434e54ed8ff220aa96bc02f00a24b5c03954eb8e2a4a1aa74c7f90d5620aaa73c32901f9410e821816aa9cb230c18754e3a12e01baa70c9d700553e4610f81cf1f2202b400f858501994f4627693d09fc703b47f154df8c2e191283cc03d20f15376418822d0d91029e3c180a6a96b52d435954db9112256a949c03d266e4a4aa6cc1c50141534e0f68132833307ec0db80bf110221d444e809d000a066299ec03f07ea0c9416a51d7874610d41d2515f9f1e0d4474d40a79f523e8c8af8ed1014e4cf28abc361284117761a69156814f475c0538e5901d23ce42d7805b0f0a3dd41ba8fff1fd224a43be85dd0ba507ce0f990f8a67b3ea43c28fa322be3b448eb85af00b63dd41ba8fff1fd2)))) (q (q (ReplayFast.packedGroup 6 0x76c71980990cae06ec9698c92ac2b38fc01c94351256242429d853d0e321c5c49489230a5617ecae18e33013219d42d78d491a8a585432e96198eb2238ab0bc30703f205aab0ac5fb2b8638cc33a8d491a8a1b9473286d50d664aee2f892bb2891544e29e87150a7617eca8952258e2a07ca863c2ff03e701141af90c6800714ac2d79435125658540008003000a0d7c6f98e631926396c3ac857f06be37cc73186d7286a24cc45a8929122624c485d892b1212227487e877f0b5e35246a285510aa61cb43b781f31ca213eca5181c7074e052c34382670bfe17c421d922502d507cea2681f30e2a14e2b0ad435126242ec49589090efe16bc022852b0a7a14ec38a85fb2a26394427d835f05320b6417f83a706da443c6f987550b16398c8808c9303aa02647195513808a0da40f683fb265704e401282dc9927238c9ed864f0cae3994719823526e107ce2f885fb1a9235140f98c932b02398c0a58e330bfe07fc7fa4c9383e6398ca408c92a5b3075496c4c93ab0238ca5c4c71528992e1e024802a9707272c7118e8b00662e0c7428309170b1dfca578ea09707272c7118e8b1d0235546ac894d05463a84458c033286a24ac484853d0a761f0449690971252244c49889770efe16bcab29475277a1cb4397871d02ca058c2f8896512de22c48e18e2110ce0dcc3bc88270c4d2dfe13081092655272e6498e0919262534b0a8dbf007603542958dff0b561dfca1a892913962df61b095fc939734946ca87df0faa108420a87e10fc6374429384fb16fe272c5c28b8717122df45c187410e8e1db43968b8116b622dc3da95130bea1fdc433898cac2b356c6495613a2fe58462cb93b4a9433f9ca404fd1807e15d47e84c9399265284752560f89c612c4293560d8aea0ca489a560b86d257f2b04c3eb07ca04dab03c0052901324ea508c92a1e715d487956058efe2772b00c76d0d6957f60f680aaaafb41643f44c93929a3a2cabe8ea11d163a04af68e85007216ac6ab805f129a14ac29d85fb2bfa1dfca1a8931125242ec49196051d521b542ba95e912fa0bfc9ba8e931926456caf296010c42075c3598e729927248c74090f70b1e4ed473995990cb607fc35a87711925581601c853b0bf6355c02f85c301a60e141c38575031a57a494e96038c561922b00c03d02e6044409955fd929a57b474280390a7617ec7508e8b1d0216ac6ab94351252248cafe8ea90daa57bc197831d0cbe39cc35986210aea57fe0c18648abfb355cafdc05f047208ec94e95e8abf31acc3108648a5c31cac97055f787f604449f74325864a0c5c21455f58aea1d3aaf9c1d7036157c60a78428abdf017caf455598aea5562af6c05f2bd5578e14c95e2abd70ca4af4c575253d579e015811122b557960b9811102bd069e067858d0b22170c0158349019605560aa81a6abc70d74a4f55e183fe37baaefd2290691577632f90eeabaf1b0442655c1807e0c94ae055cb804a0b52a26c35d289950961fd94249bdf06e48984d3d89de13844264d379a6e34f42ad8dee9a6f157c2ac8d36a40b195c902494dab96575caed46cd8d9a18dc364468d84ce253434655db9f6a156c72f55d98222045431651238b4a448aa01c1d5022601141b483fb21f202ac0988589030a4dc406095d8a40b06ec3435071a8061bdc40b881d20e24812a9ec6172a79576608980450b0e16240159371052e197aaebd4a12b963a92aeac369293d0b7e18c82deaba716541a455cb8ab2157cae58e5aaba317ecae7c1610c915736333869eab975284adc55c980be45aaadcc5591d414fce94e929e91a356e434c46b383fe196c35941db86c211740ed93c127e6234405955c78226075409955c58226075c9f752678ca21b4c93354038b4a077437b9402ab330264acc552b8cda54aaae1c6f7240957061fc82d4ab7f1c943d755bd89d20902addc4e30a4d069e27481a7048143ce02f80d5007643ca411d4030d32208c8b655b9a80620748b654038d3a500c34d52db8cce4b6a965c2d3259556de1f283e905b94986027926111e556d6a9581f4a643019499055b38cae06fc34455b180ce468a83fc0a320fe14eaad7c0e3070608a406555ad87b2565c14855ab8a3e0cac1ec4e7d82f639f2ad4c0372b4f4d0c2e855a58d761b0432355a380ca08e4315811102ea057aad0c1c5030d567e2da93bcab3b362ca97559b8b5a566632d88b6a2370fec88d82d72b2f058417f8074ab2b196c0ff819cab270fac1f381b0ab23157c02482d705ba0bfc01293ef027205842fd8075236251eaac7c0cd045e468aac6c5590ba1562e2ac93f8aaeb1dfcaba55898e021792ac3c6e90d91561633393b4ab03044c0eb804907f604e2abfc671249541d602f80dd20e955f6485957b925a50d2909c34724260d0aabcc3f922b555de11a90eea9231b54a4855758b5e174a851c53b21461752ab8c0250355513602483fb289955a69e3809caa2b170c11580d0aa1f007401482d4a9fb1f3c2015223a16a488aa7dc7e302b610a2a76c7e10e95537642a8868a98300dc2ac8d8b27f1525ea998928a92b14f4a46d0a32a8d35d61fd82d68af715ec6ba45478ad2151a95ac1bb256951fe3dd95149fe716c47f9547d837e52529e1c5ab278505462af8150a73b10fc9ce53978f664e5a7fbc5731fed4f2e2db93caa8ef1eeca8754658de6) (q (ReplayFast.packedGroup 6 0x3f7e3828fdea9430784148540383c204ca0c5c00310de062c9628e488317062c9628e5aa40f035c0578585294a3e4411586ed26c2008405785890b161b241a38801242522563f187df0d8d062e2d580d7049214ac0c592c51a8a35243bf92071cc61b44328890d125624a487e804302fe07847c894a51c663944acc81c10eae1d643448687101617f44ac8705112a059c5d353299256551a0c5c0d7258a351c6a58e6504561bb49b095150b864c8403393290316456a994cd4b1a8e3f7a962c03b0aea5552437d5b910dd4b0e94e8177012121be4378e8a928b079409948bb82fe078c1fd813490df21bc00188bb128925264a4923f913205a24a2c9451d4d4676496919d212e400a5c2c3090efe52ba4a2c5af128a3a141848033170925166aa8d59006614ac15189452a8e24ac494890928f614f42fd87c10bfa05fc02491c51ce6272cacc519d806624ac484853d28f61f0449690971252244c02b93bd0aa6559403981430e120c3491f49459d4200cc02b9435125624a449689091226425ca3d853d0aa61f044a68709128a259c38e48bb90de22ec00150d982fa1932821c92912562424a3d85fb125a2e0e84b891320850ad631082b4929b4ef4ab28143024522ee6ac8d55129a3aa45c1801f11763a8473980990cb61dfc6584ee3a8f64ef42fd8621272132c62d680330a561744a57892b12520c2448488e3122651ec29e870b277a1f0431191c297071dfc4a68ea90b5a1744496909717063a148018ea09707253475485ad0ba224ac484947b0bf624a46ab8d5b0df214ac4b081e502fe01244048e73026a1a6c8d381332b320fe401281110eaa456c06992730691272e3ab91c2929b466c3108ea10b564ef448b957a90df21bc711490d8b5a467245dc21f1961131e2638335098522be410885290df000c2bec0dd2b9104eea7c8134800725344e5800317063e0c7a28e5f1dc600cc7e094031ec60c24021813b1f7e1b4c4378f9709f6071c48685fb115e3c4c08981d5026605842be48af8da607fcaf088ad115e227484b90d9290121be09d8fbf10de076c789486f83da1b4c021803303fe06ec48685fb117621ac437889d21fe4b14a4048bb86123824702807502c24ca209dc043061200cc30b81ef2b863c4c0ff865b21c23e5c27d81b9027621ac437889d21fe066c961825e827701d40398161001a002c09d88bb2581500e019804522463efc36994031f2e13ec0e3890d0bf65284789811303aa04cc0b08267115a22bc48490972632015c7da54a18066578445688af113a242484b92c10a7a002c1d354039c12381401994032a2653147898907001607fca5054c58066544c8d8807300e20bfc0b09384a987489429e54338a56244c98888b6a84b1d54a62538583da0fecaea9323804a4fba771ce5f1e8a1b947df95351e263b8c7b19323122221c48018fb4a647195c04c8e071c061a8c019852b0a7a14ec38b8fb5200616d44358869116e227448987592b3e3fd40a3814b29013b8ea9a8f130cae0264ad180431c123814019852b2646241c488887106be0a647da8ee300ae22dc039875505fe40bcabc82d49feb17fc2fe8ff4a647568c41480431c12381429e871506be0a6416e83f90802456c89d910ea18f0bfcaf14b8380063a92458c07100e6058417f94329053183445848098c2e5092001c9cb129a2e0c0018f7d0006431c7a98f271c924e142d780331b7a36e46df892b125224b487e89091226248c84b947b0a7a4ef4a3a95650bf61c6438b8621028617c4397816102ca4c8c7c486d5056a3e1c98894c31ed6071c344880912b2222c10488290d69534e0ff865b0d694c8e31085fb2645431e7938e491efa0a8c8639385aa5e4f0c7c486e51f0d431e02b85af006624ac494892d1212244c84b947b0a7a51d4ab280730f821cbc9c24d25ab3e55943eac62102c20ad637b864680070ad400187d51e3a50d4496909720063cfa3eac2b500061f5479f48b1822a19a23ead43500ae00cc495892d1212425c29e83a780e60dce38a90c6856b000c15a87a30f2e109420a87e1006614d46ff837306621ca46d48309295e1df43a543739a4a1f5415188b0856b000c1d383730569530e0f6920d26510ad615a9434a653010c1b081ed016604d409990db07ee0094930c11129850ad6495890928f617ec4969097126242ec93091a1200605847dc86d70efe010c1849375056a3e5408894d2856b010c6fd8dfd1bf20c249ba82b51f2a0d2c0f680b3026a04cc2c583f7004a456c1a14373874e000ca1a8033125624b449988b91212425c45a947b0bf60dcc184807500e60584006813b9be607bc1a5813a86e737ccae183611de23d5c1b992d38dca3d9a930cda31b4e22c47af51a1aaca01d41848f5ea0874ef48d09564874f000ca1a877f208600cc49589090a7a1c544969097126242ec02292d309f60d7c14c81f324c20bfc1d3836d221e16542c5932901654b4e1518dcb1b9e22c47ca5043806624ac484853d0e2a51ec2fd892d212e0da488d48d18c2e1bdc4684c93903a1a5a1b9c6d52bc10c1e0dc82668007000c71c4301808a582a001c0030a5635146a48e3f00721dfca1a892b126224cc48490bb116a14f429d87170e32585473186d70bfa324c72884fb038e4dd42ee94a304ce0c1c18083730282410a649c6d721fa16bc6a48d4508d6) (ReplayFast.packedGroup 6 0x49147b18e071c06026c083857d06a23e5c1fd95e3289a1d145bc8985171515f601b85b5248a025487193fb10e621dc4899097121652e4acf853d0e1217c43e0871d238625b4a198862841315f4104500b836e402c8cd48f58c5a1922215c6eb0c564ff2104c081000602542958f451f6a16d421595ef05fe0ca418e832f1ec652644398659007a060ca4c8879201243fc4398fe710f623d445e834f1c0e380c01b80950a5646847df95a125d217f42ff85fb0eae1e5443388ef133e071432886d30d12481c10481ff1e26115c089813702660fb40eb95671f2d481ea51880ea343382470295dd234119663ac8659116d43de4a9888a885702040018e091c0a017c04d8fc10b8610ac87b80cd2bde020c19786eb27fa18ac8ad51a19e26466c08480110c2e4bbc09b519b836e4b02215ce091c0a57ea040c42b010215647be442b8efe10aa868c7c70e5117562fb862c8857000c04085570ab21754215855f1cb510ae21580dd0312024417f80dd00be3d7c6fd8dff20220c74197836d29513fb60c188089963060ca6b45d5810215642af8e5b000602042ac85d5069e017caf58f5e8bab000c04085591e7e00dc04f8875125652447dd85af04ca3ee443d85d321763cfc02f8cb11f2a1754a414cb18cc21b3c86845d585fe57a2040c003010217547f68cb0a2371934acb8752a20b09b43265043a6864fe27f6c5af1c923df47f6877d006e025429587052086173c5c1919b220a14f494389071226558c9de875f0c4222dc33d86a522363e1a8cdc037012a14ac435886910ea2424489809d28f2558c9de867f0ebe18847c388e323361a947c451058e2a0d2c01b917905fe0abc3a58f530e56558c48a8875121202748829478970700dc04f93fb10e621dc2fd8b82a237466c7c44fed806e16bc2e895a9125624b41a588751212425ca3c853d0e2a3fb47be51058bf644147c381c922363daa882c5fb12c2446c77c81bd1ed53fb62fd8037013a06d4a5692172aca0bfc7a98161248d32c62ea80810006026c0838f271c9216bc9b78f870dee3df49b780372706410c43a952f013a3e240da81b7120a3be22eac0030102175465885af0efe092488295a91fda46761a78f5ea20b396c71f93f9213a526281cc75d06853fb68ce85d09f23087c4a648a182fa0a2a2eac003010232c42d7877f006e1754a4c809d1ebe3c740db88a08bab21ec43b88752176425c49593f90baa396c79f8f5f23420974a5d4cb1810232c270cc441085132c6001877f0b5e00dc2e8892b125a21d44849097013e14f41a887151c323e440b0956519613e4601b85d11256242429e871510ea027c1a88cb10ba224ac43a8037121214f438a94790bf602740da809f069652b417f92469c335134728499baa8a1932040c57d0101032643a892b2869020600180c9006e02542958f271efa36ec2d58e19013a264c943918310ea17ec38a877d1256173ca9786cf1f1215d42e187530e92193432180810106266a70cc1b5036e071477c92971f0d03260018037019250d449588751212526404f853d1ebe0d4438a8cb1a89a3e52064c5af0006017c06495eb0efe228601b809527f2460c49588752932027c7788f1d280e071422e88a0924300dca6093f90e2a24ac92682d891434b6c7b240c98efe0254a60918301921c540de81b7289a3cba44fc9130c864b843a44583807e3fb20c5c6b90c9103262d5809527f2460c49581b710ea526478e4003800603242ab8e191242062caed442b807e5552199ccb11f21066e0f0813081933864021818b1c1238140018e1901ae066c215833300ce03240bf81e1298a0a1c27092228667035c19980cc8857035c06883338b0a40720cdc18b000638648738fbf1f223c4c32b80991c1238147038e031f06035c29581f7045608947e0901d02fe07842c380ab0b7240e406391051cbe00cc8ef8f63061252948ad83331f2e10ac01581c10212066c44f88a11216160c29d87570eb217ec2fe85ff10ce04d44c684430fce301a882d2c5000540e606b901d0b0a07840bf82250452439c7df8f911e26382470280cf2072007c0338e5f026604c48d990b508860fdc2208f6305223e5c184863b03822ffa70cc18b1d4938562e1822b01a525368bf845d03a2165c0d7486f8c3a100409b418b800621bc0c580430abe155caaa85591cb5248601d95548317000c437818b124225347c480430b5e035c7c890e71df23e1c04c865b0da2386448a892b121a38543af95631ef93866a528f6b0382092487e889d0d0e17ec0bf81e102661c140848ba718e6066c0a0939c929b36ec6df80d71299385638280d70a563e448738ef91f0e566c36893db120e2554a3d85fb02fe07849c882890c4207dc1ed492180862482658c0170032035c10f81cf2a9d248606b82491f2224842d6877f0ba2529465886d1233a3c3c7ca81c103c21c1459b4cb1a1ce3e447088e0d1e2a026432d8cb11f7124863bf8920929b170c115936126425454033838702fa3f7a490c52b0066544c7c891051c32385478b85af286a026432b892b125224b445b89091226425c3ab875928f617fc2fe8921128e25347dd510581ae529411586ed26c2545490385af009e0db41a585d1268a24b42799104aa27439c7e19435240e24b47dc835f212e400c7b25105851e425c88254c5819a007c0988441050d))) (q (ReplayFast.packedGroup 6 0x3d8c2d8969c85774a1c04d80ff006e14f4485892d122221c448788bd069638ac76d8ebd1272131417f8073001a0aec1f6942c898b23246b581e30a32589c1e8837b06fa05f437f88210516213c262912f044e489a464c77d25f5065646495ad032a0d2c01b969b0b62027443a892b2d3a50bc2e882af0d9e1df496b8e391a96351c0f185192bf62c9c1ea837d1f91065646495ad036a00dc2958095032a0aa415791e31c723d142d884a3283a560c77551e3832a0abc1548519006e14ac2de96a12bb6478c6a596a3843a38ca8f1c1b5283a07dc8f156a18a3240c20cacf1d1b520e2c10e8194ab5b5a841a58eb71c563b6c75e81e30a3246e4157887710ea2ccc593909712561d1c2d795ad0d9e50eab50ceb70a3240c449c569d9b4e368cb148e3ead373d8c72f82af25ad05162958051028a01cc4358909002a17cc29d48c9919200dc04e8875125621dc84b88732d365a7415792d72d3f16f44898fe91cbe1744b3c8e5aad3b00dc1c5949aa9bb5a5c715549b9b4e368c4ce8e3ea60b3fa484548a390521eba0a2c05100e621ac00a941d094605140e5810f1145232604d80ff0e2a0d2c1c588c9260a53742de80370a56065415482af2bb63c547198f1300a201cc43889111266526c29d55db812a06fc2518e62a9bb0874b2987e107660eec3a55305813603fc49ccd6b1dbe08740df8eac9193026c07f851903c60d2c01b838b2b0a576c2de8195055e23244838fe9285a41ec37f812d051607dca0e931b1cb5232601b930489470144a0e8073032253721aac13507fe589c8b684a3098a1a7c22f858b0f5e0d541a144a3826a0ffc40d84a30f5e0d041aac115003604ca0cac5bd006e14ac04a83551b4e368c7788e3f11920144b148939121214ec3e0871d0e1a1d5c00a819511c5576e04d80ff006e576c29d891110e25a6e71596999d7a0abcb4bd1791da95a56103931aad2700f4b48c08d25620242b47d68920320f62a5ec5752979216eb10885aac472424b1152478a7a14ec38a85fb248d5726367857528ad037e06f95c8ad1b1c5419687851b095a2e0eb9022ad130f941f482d4a703146c9c056878ae252f2b42c7e10ea15a0e2b89436ad0303e42b9832d297959fea94967da13a4f4ab3dc2ff07b159de29e853b0e2a17ecb3b55ab86fe56aa9d9c1df276559e67f787670d4159de024836307f607c49954e4f8386071472756758ade1beab39c0e72cd959c61ac9652accb53b4b32566f9f921d4ab36c56f282159ae2b796698dd217b2b33d0d505fe46bab32ce1905b5598e0a189409c330f9470c5661806e027c43b909727f617ec42d8715223715bc88d565f806e35d41fd949f0e2a009429e93ef122205844389288acbb1e1c2b785e8a81315bca04565b813e21d449588731fd216c4b0e918104a650bab2cd64727fd595e23087aeacab1e14b245653a76a165ca4256518f0a1d2a02ec54f0aa601744a0564fa11a20aab26c7152b2d592e3c28752ab2f0c8cacb56498a360f42b23c5b1125624a449688751fd2425c8dc918104964a22b22d5af01a200842c88348ac8707441435641839206f478850b78e963f4c38287a5216d4e06191878507b14c8e0e69322a6c3038ca8a83830dda08ac44a936100ce170c9c05451887a51429c0c17d2446147c9c0563f81c658f61bf9514ac771074399563981c6260c28c837f079d58de2dd88b6ac6b0d641e856338e521d3ab18c0210036022ab17c3232bc552de19094b6ac5b267404e562b862a0dec1e751bb864223cc07a91baa1531c0c85440b980a24a2486a816105fe0a1c05c83cea6cf01449b3421da76a164c10e4db187f636c2b14c86b11024f12b13c3e507ce12fab12c359079d04ee0bf81e50c2e04ec4a255ab86ae0f4a991c113236536c6991949e8dcf0d5c1a346918cc24f82049c17b01251a3e089857c8b8b00f40bd832d0112007c0f281310266018401185c50a3236c486b849f07ae0a1c373868f2be613b412345c583ca04c40999269088256ac1eb8291066e1b9c34786910b8a1662b11c53d2c431c548d7561f8dfa4e9c0f291a6aacf1464ab3561da1c645a49444d7586c635d2b0dc7df10a158562d895a6ac17088c0e8845d223926762de805110e621dc7f4909701763ffc4ce8070abf70a440a7828cabbb0d2c0da95acab8b1e24ae255db8bf641eaaeac4f110a1571607d9522a60b4c1483d55b986da0f429ddd3bb0ba1565e14c8357232955e6aa787c70ea5559e1ac83d485af1c943e582d6aa9f1d4c3a8870f0e5102e60fb836d017155160fb828a933b050426c8377133954fe3c2953b8e0e03ec8a855138b1a161c2f554d78e4a1c843d754a9830a18743264b7fa33607fc5bf54118f0651b2a04c7830ea54d0e403867d10a613cc133532187f65712977c50b25c320c4428511b8f061c0488d52c5880218743e95155869240348aa52c1803e54ea926c1c5240f1b4ca9f51c38b1645fa8d0c875013a06dcac28ef0971706f40db8f2e810307c4a0840038102000c7c1465d8cae19725bcc65910cd25b63828850928b1be4a04486382fe1be40f2869b051637a409a457d82fe185c4a243198ab645e2104c5b32b31000e10480810006381470495db1cbe3ed49228f6310c615f41a583511f2e0a640bf804903c60fecaf1942b02620c64930457d9c0e380c2be48639cbe) (q (ReplayFast.packedGroup 6 0x43bc1e8902f06821d749d148af8b7a014401b8f1d1de23d8cb4e92db204a43bc48481f70a7602ec9b385fb1fd205844948135285e1b3c34d92291bd22142450d0ef1e251c4675b8ebd1d5a3b7c347c0490d1d0d56012801b026102e6388835501720d2c1c58dd11d8e37343c388af1ca203e419688a0915f372c6e78037115e06d40e293a71f3136ae2dd93668e231c44b4080b88e231c4405c8355069600dc88d8dab264e15bc99f8e3303ae594c1d98b32a67f4a3c72d4dab81720d5438882ff0646446c3c392d7285a36aa88dc0370a5638ac4878993250e02742fd871510ee42a684b911a8e230d541a590a9267e01241fd9689293e35d401287110e2a1c9494381b5036e0714b2f81391c66398c6a5860f2cae4b6a99fc35501724cfc993928728871c54a04533f871602e41aa8787215200dc295809500a250b46d59363250e4b5c1578da72c5936ae124834b071606d40db81c51e2a383c7098dab267d50b60f893a78ade185c9c0c6f5234e1bea8b1c6e322c54cfe7318037276a4cfc43b909712164fd429e82af1b4e368c4ce533f806e4f4c04e91e9836e3c52854c0371c56243c943809d0e2a21dc6ba90972d3122862b983d307b21384b49435591420d52457d28725ae0274157899c86ab0d5479748a1aa7e02e2383c0fb006e587c9d385fb0b52228429d435581725a041aa44a38a3242a21aac0b902e60d540da81e31c724b5c94382ff0e2a0abc6ba8f1c86ab05cc3c38355115e0bfc96b953b1c710d56251878706960d548f48113276a594c22e93c124ca163c2cb866f07660ec41a384bf0bd6589c15083ff0f5e1c1c6ca51e9aa7e435e7a38ff1837e3baa1aac4a30f0e0d2c1aa8f471b2236540df8eeb276a36aeb29845d0226165c33786710cda0df4a8e8347048a006c37ec2a1029e4cfa251c1730f0e0d2c25188af05fe4b5c71c95850df922be1a583551c72597c96b9443250d128e0b98037012a22bc19195850f0e0d2c37e8e3909463c7237ec0fb0a321bf49d383d5051a435c2df837d23d122be3c3834b006e02541aa8e392cbe3c74ac284a39dd616f4028852b094614f448389111fd221c405d93f503220a9442e44a3855e0aa4251435581f636aa0b9c7872a763ada05cc0b91fe20d540b98f972cfe00dc7cc938103b222ba9c0c037252e22be780928f1f2905ce01b852b02e606d40eb8993013a17ec43a892b248e3c4c9478fb482e70cb40b995e32b063d8c457928682e70cb41a580372bc64e040b99287013a21d44959529115e3d920b9c03d036e071478a8e0f1c26044c9da965308ba49940c085970cde0df41bd834708520a840b9933ea7030cb42ba929286ab3fc41aa80b8879f19b49da435586aa0f3a8c6c03d006e03d40bd83d301120db40278fff110221d4484809d0a7606d42fd918c879f45f47974355865a0d2c1aa803d1e8a381470481e301ea05ec28c83cf01120a1c00f806300c213b40c0842886ab00dc2958355013a264c43a85fb1256491eae4942e915f0abc2ba8bfe86ab0cb4a5e81b5065a0d2c07a83551e8e06fc77595e9276a11740108597068d0d5607a8d951b220cb41a58355115e1424289918f2bd122be19683d106da491ca1786cf115d491e4948fe91fde3cfa1aac0f51b2a00f41a580370efa0eec1e693ff1256242429d85fb030604cc1aa80250eb60d0a7f8c0b91fe23b1c76d832d006e243c943809d0e2a21d449588c91b093fc67f880b8a32f02248cb83d89fe345f475b40b981723fc47cb924705463b1c2d880371b9e39446e59381241e58a2923c0b91fe2026c12480ff248e3b1a9c0c5b1006e591c856943aa48f3e5c9238e509fe3026c12480ff06964e0404d824901fe3fc4a1695832d364a1aac1c1b7038a3c4cac28fbea85b00dc2959247264e02744c988750bf624aca94942f1cc61b3c0405327836e071471995851cc5491e2d8834b006e5964b23877d285e228429e90ad013a4b5c43a82af098942b6127825926cd3fc671580371d7a243c943809d055e21dc84b9696921f06dc0e28ead2b0a3b7a0a2c53d0e2a012492382d9052e3fc205cc0b9028a3e5c4878ec69fe305f47f8850d07b13fc60b0827f2b7242b2487c5b100920c8c15180371b9e39446e596232c51051605c81451e5d228648389111fd221c4450414581723e5c76385b1069600dc7ab8e51028a14f4483891112163fa4438892d21164fd49ff836d05fe1df429283d0828b16c401b852b012a0aa415792d727ea128c0a290971e0224b481295471f350aee36785ce817358bc05c4195a7fe1df445040b9832a0aec05c942c91434fd4993908a817300dc29e890b125a244443889071fd20d2c05c8e391e8a01449fa85b127fe3ffc17f8ff0817300dc29e890b125a244443889071fd20d2c0f185190172397c48788a1250d50b601b853d1222441c438890b125a3adc7158edb0a3246e446495dd0d9e44be2d7943a857700dc29e809b01fe4a1c15d890b125a24444388909120e0d2c262912f114238247df821d037e3c4a450c90b125a4ffc3be942f0d9e16c40f185192c4e244443889071fd200dc45083d12ca60bfc9fa92279cc6478e0df8e32a25f3fa401b852b012a243c72f805127ea16f4ac280bb054a3c4c0c88854921f4ffc3be942f0d9e146445748a186da0dec1be908b017e352c0fb88a0898b) (ReplayFast.packedGroup 6 0x3baa88bd3350361357e25b8136894703ec25149759abe3d8a348c59d0d221b8c439890712e942de2fd9330862b0c7c18a8428a1530df4a6449ab83f626aca40508ba116070c0e48f46a1173cbc0e28f98a0f73e5c0e18f44a09b14f429d87150bf64caa822ce39038a398a815c17f10113fde79783531e39366eac18f449ac3185c8264d5f86a63e5a607c0f9222d2e0e7e98750927316ac9d4490f85421cca464d3af05ee10a2457c5ab287622862d58037012a24ac494892d10ea242484b92170a7a14eca19888f8f8217f44e5485b88ba52ca02ac2a700a91c468c992128d2316fc37186908e0f1d9c7f740f58876014484580bb05ca03d2251c1e309451716b4280631dfd067e33081e52add04fe9fc85ab2ac61d7ca1940939abe35843d740538126014c0cf813e87830f041da8342833f0cb40cf832d006e027c9fd887310ee21d42fd8913121624ac29e8715248e15d47da928b0d41134e01b84c5813e21cc4898fe92cf25852205cfe9122659e2171c1c32b063e5a09fc05301260cb409f819f81f25a1a09fcedb0b5e0cb401b809f10e621dc43a8913121624ac29e88c90e2a15d4af4874d009e1cac2a98ed480ab0b8c38688c080a7014c19180490126216a029c09300a60154b308787006e027c4398fe92a7e38e409f8e652532051602d8e5a827f15bc2df86e90bca16249f08e5a81eb050426c904480ab014c049803700aa03d472f8e39013e16c4850967f10e621dc9fd86d51fd2244c48580590a7a1f044a094311cb503d601b90e310e621dc489909712164fd429e82ff0e2a04fcb2d8e0301ea3ed43a585bd2a6104fe6c78f451b26517a02ac03700aa027c439887512565a7a087c29d0691015612480370a560254b0e90e300a221cc43b93fb1fd23f9c84b890b27ea14f421d805526c605146cd82e5033e3d8c7038fbf054e17f442a813f02d2224c46f810f09a613648e3419f90e6244c124945f0fb61a846fe414590ee242c29e87c1087617ec4398161049214ac33a81e5026a05147b182a710aa065e2f9813f02e7180c49b8168828b21d449588731fd2051207ad3fb006e438c43b890b0a7a1f04b0e909727ea10ec4398fe900a214ac04a877d2c2a3d8c70385bd06060a9c38b908b017621541bc81410be6102c445888f12b2065c3ac88b680ab00dc87188772c3a425c9fa82ff27f621cc7f4824900aa03d46cd836d02e61464b1a4173806e21dc485853d0e2a425c9fa82ff10e6244c3a5872b0d423ee40e4819f1b9e517c7cb40f58bf605840da8135006e21dc485853d212e4fd443a892b10e63fa4028852b01ea05162d8942f27b202ec3678de92a8903d67f480951ec60a9c42a929b03ee06444504055806e58748718877212e4fd421d890b0a7a21cc7f493fb00a214ac04a877d2c2a3d8c7038e030b7a0c0c153908b017621541bc81410be606449a44053812638ac07a8053006e028c43b890b0a7617ec29e87152151014e01b80f5014621d47158edb00a63adc02a8edf00eb16bc9b740558cea4e0c76a40539c563b6c01b80f5014621d44958173028a092401b80a310ee425c6b28d690716079426282ff077e0eac1de909b00ea2cc4595805500a610dc81544c5806e028c43a892b119221dc485853d0e2a21cc48984c482e73b6c01b80f5014621d44958e2b119221dc485853d10e6244c75e81730b8a051676f95471dc21bb42d781448b8b1714195813a8b8b1c54262c74b0e56558c76a41739db600dc05188751256232443b890b0a7617ec29e90971ad6359c0f1851920f63b7ca6e954705fe0ac477083d1181e05fc376837d06f60fdc8c3828a81eb03d40b981c3121e3b1a07ace2b1db603d41ac8ec7038606f40e48eb71d5a3b7c8128ee10b5a1be40a2cb831da903d601b8edb013e21dc485853d0e2a21d449588c927f617ec0da8d6b1ace03d476381c3037a072475b8ead1dbe4b6c23190250cce045c7e4813b0a3e42dc1e840f5921e3adc83d89388173070c04e409381720d4c1a580930f0e03d401e80f9065a15cc7fb83d307b25a14048806300c21384224968f1b4a463a07ac0b906a600dc1c580f5038622bc94387152b2e526c04e40f5812602e41a980f50e221e1ca9d8f1c81eb024c3c380b906a60d2c0e480f5028a0c8c1a58145009200dc8d787150a7a241c4888fe910e213146c98d8f1c7216f49e244c581f64d720a2cf1d1eca1c1c71f40f58f0e3adc75e80fb06464d72049c0b906a600dc29581450126070c07a8993250e02743e0871510e621d42628fe9122624ac2d8967f00b254bc4a09431296e3d7a07acebd29d652da049c32d06a60d2c04980f5006e4a1c04e871510ea24ac26285b127fe1df48c694b71e391316a5b8f6281eb0d2c1a98093037a07243c280f5065a00dc2de94b7231a1c547758f470a7a43bc48381f71fd24c6c79f40f59e3a3d9407a85c481270cb401e8eb71ace35ac75e80f502f6024c8dd8741232d051605c84c503860512262c0b906a622bc01b9287013a1c5443a95970989383619191ae915f3af4388c04906461a3eb109286828b02e41a981b5037a07243888785028a38e471f8e330d1e398a0a2c35308d60d2c01b85bd115e3efc7078f651e8e384c7088e0d064655340a248af8b7a01441a58037115e01241918299235e1c5429e89071fd202ec84581f706da))))) (q (q (q (ReplayFast.packedGroup 6 0x422c8dc48d1805e15742da85cf21161b3c8c291b8904f0af405c87d50aba16d441389291226567c310892d212e015c026861b0ad23a1401895cf00e1209e9a78ea69037012c30d85690a911f568cc80b981720af42ae85b51d364dbc3ea881b1f59208e0db8f04903707c46f38de306fe185c413858b0eb623423eac55d0b6a4dbc7d6802f0aba015c7c78617038646e443988771226425c3ea469f80920a641ab8323236a199416a875d0eb610043d7860f24ad15fe0f8861700920d8c19183fb10450af6752869f057a02542da852d2332366c7df837f06b24db4b2988731e263f9c32b88b70eaa3f9492383450b0a008422780d303ee471a15ecea51f2e070c34f804b005e025402b85b50a5a0dfc026919912ea3d8c9d6887b10e622f47f38fe50c3615a42c4858b0a921c5438f872311e215fc40d8f1303ea0af4895885490371a7c0258ea51f2e01348cc802f12ea4eb430d85690a921c8c38f87151fca16242c28fbf1ec63824702837f0386044c40d88b11f81206e43b909710f243fc43d88bd1c12015c369878510364394037826105fe07dc77f806701a523c67df8e091c0a14b445b95330cae3f0478988b1905222c43d748e5a37e1d4240dc877212e21cc48980572b3e01c431095ce8d3f02e47d4461f809607c4842861f229616843a0871f0e461d148b683d10d3e12bc40d8115027122c624a823508ce56d2411c139004a527a171c02f07f6012402b917900e20bfc0b09113293d051e19187271ae902e684080b9028e0b8a2c0c91110e2551403941478b0200cc2ad88232536051c9c191a11ec9208e2c080330ab6015c2da88231d4e4d3c4958929125a2424489909728f614f4ab180730bf61f6c1bf83592ca63a146aa8d571ab639cc15782b1013250cc3aa876f068a209c2508cc6904716d429681f11aae356c1bf95850c2e39cc41387550b161d6c41186cf0dc250eca5b8ea8904f0d649238345004a006c14e8459027204cc1fb92aa8b0300cc2ad85b511624dbcb0e42e3817214d4b1782e2817341ec70680b888a307fcb0040b98066156c228929b028e4e0c7ab887501711146019855b00ae16d42288ea7269e24ac494892d1212244c84b853d2ac601cc38a84978e56124e17f965088a3156c7428e930c2e11444838911122621c469244519ab2355433a80330ab651ec29e87c10e2e16043ac845112264aecacf4451a8f6156c019853d0f821c5c2c087591ab2355433a80570b6a21a447889292aca01cca97943b02ca058c18182af05623aa412c825d2aee125c2498e73101a114487b45819ab2355433a855b0b6a14b447289131246567c2f89449126a219cb0f80990b0239cc877957703ee3aa436a88270d69587e6ac8d55116e196432e8ea92aee39ca472cd591aaa19d42ad852d10d224a4ab2952f02c63aa44a09577277a39cc48b80990cba2392706c0490066156cb0f929b2706242429e87151c19587e019855b2c3b01246ab8d5b06fe0a641ab91b506460b5416c875d0eb6100438a87af2b3a20a4754507b8a6a41ec171c2e31ec541ee024855b00ae3a9483d93b7250e21dc38a90972ccd4636021836691630d8c458918d1d4d22c62ad805727062424458518d86c6015c0f8918d0e2a58740a848b187f600cc29e853b232e1c542fd81b5116245a49db561d82c22022afec2a90a7924369ed892b121957ee4c787e4abbb157471a55db8fb651d2ae4c807109156e62b4964aab5b24b44c3559b8e4e15a43a9559780ae15644958929125a242448990970a7a558c03987150e560bfc3a54147a53602542ac80390a5a015c9c188751212027c90b947b0a7a21a484b87190552244c49688552b3e54bc0a38940ab2326449d8554585fe5952334c0190cd1517e36a80129327146c06f8d471a9602544c9858b25e63994375885325de193432181530c523c2c38f90c8a5e71b5c06f80132a8a38ca4c9c51b01be351c6a585430a8a1c7c00c801b13263994375866916f343244294993aa661d54a2f488da5e619a440d42e3a1023ea417195831d4a025402b855b007216d42968f451c06381c7df936d038a4a1c4c9887310ee1c6438b85fd1226248c84b890b28ea567c038807328664c443b68163054e1d647fa88550f2a1b4c44681ff0d690b8e7d4958300ae156c33a80390b6a14b47a28e031c0e3a9404a82e3250e264c9db87190e2e21cc43b8913212e567c03885f12892058c49a8b791281560e06f8e5eaadf08d4a955555822657ca3ead59f0faa01c2aa6c72b05fe1d42aa2c37f06b25212a9dc43d061d216e33381df10b554c61ab9638a9d701042b59554a043075481054dd8a5e010485e54cfa04200f404581271b8d53260de94288027196c0ff81b7012a16e4805809d002621cc43a89232b3624ac35a8761292141e62b59078a85300d4a1454b7841224a2a59c18d0115526e52e82b114d1517e1bf9246a85b0ac44c253f98a324d221b3c3672bf94ea601f96889cff1b5c3688e7ea3d307148f4534986fe5892998c21f2c854a560f89294a65736446ca8428a53759f49e15297829e090240dc81b299d2d8e5b18b6aa5171f843cb87a32c65491e1ac8342a0831e8482051bba78e027a8cbc3fb209946361fd9590a09b01248265187836a422c94b8b8aa237446c0de81c91e29446e78081bf1f312e2e5c58f010386) (q (ReplayFast.packedGroup 6 0x162c8a743218832105c1f483e707120d02049c09304a6092c625409397a2093c5d140779b4a359c3bf837509f61eac3d4879f0f5a17749a28077119642ec7f489311ffe0994190809288370f9c1f28ca508ee02945ad407596b60ac45bb402d9b7601d40168d9086433c346b1402d9ace00b46fd42439fd64eda016c5b1048626840fd8b490696105c20d818f047a026c2e3805b251e2d4c002802d006a4ad469a83211b2e21f46cf4d358832106c07f80691dcd2d264d08243036e07ec2d880a110e63fa47f3931b13562d2469a80531ba621f46f84d35848626840db80a1169216c40fd88731fd202ec027887921fe105c20d818f047a00f42ab83e907d634d477383c7077e023c0b082610b9628e40154ee7937e42f269aca2321792d264d081fb048606dc4398fe9263653d469a49a1934237ec02d82430b623b9c4398fe9169202ea773cd79014206d47274b4983ee081c5a44b538ab2014a4d0cdfb00b6090c2d883e907ce0d2c0ca8d791a8e393c19081b51b4a0d0401a836d134202720cac09b0b62171c035802f0aba03fcb2381950b9e42b48dc4b4987ce0fac6bc8ee71c2d2d1e2ab83678c36371a121cd5704860d9c7278d7886cf07546bc42438486355c20b841b031e08f40fd8e0f06ce03ac6a393590abe4c7c6f1436780861ea43cf83e707ca2d245a383671b9a209423c8b528487355c02182429fef0d6c6f94f0d8ab221f46ae4e4f882e106c1f383eb03564cd4ac94e0da67221ca121c1ef048537d61ab83209bbb1c9c40d4195805e16c4439887710ea3fa484b892b03290c8619093a880eb01d46c84d5190ea2424438921696ff21cc43b8913212e15a42a9954d21a923461f483eb1b3501d66dd88d116fe354403a4d9b809600aa6a8ce0d0b8e366c7868d509ae7012c1f283eb005e186c09b813902c206d491e4d518a5e012c85e804f07ce35446fa802f2ade35cc0db91b910ee425c03881611a7f186cb044d2f9a7e34bc2ae8dd29a7f157c81e407596fe36ec03a8f0d1ba501d61f3807525b6171c72780df0cea37ec6a38d790ab206dc96a938280eb3fdc06f80751a5e377436b936d10ea24ac6e985ab0aba173a03ac0df00ea34fc94d8d3480eb157c03a85c720892dfe8408dba91a336ec2e388d116fe408406c9017208b01746f850218b8e35e46cd8d5700271b54017801296ff037c8408b7f1e1b171c02e4b7f8daa16b41f28d351aa235cc9b781c52372157c43988791ba63f9c87f804b0c362dfa6cdc0df1b3523466dd80df1a8e36ec4688e0f1c1a16b49b78f0d1fee03648108de29fef171c7274f0d9b7623447078e0d0b5a4dbcaa3892b1212171c1f2947b0bf642ac727c05d1aa13836706855d1bf5383606f85c71b37017469a48d187ce4b6a0eec1dd11a135d602f94dc9a4b10b45bcc46d212a25a24c9c03d030658224bac7bf2a3124d63df909491e30f9c1f28b2f165a11b459848d18cce564a458c1b71e19209e4188f0a8fab16249da446182261184af9469f90ce24d4302461f8f9e1eba2c0cfc91dfd0af61bf835910b5051e32f84290706034a05cd08101be017471c814700ba16d4296869f012a02e415e834b0b02187c1bf8f472ca6435c77589892372195c413461f809a3fda2c0c34b22961c9c1bf8ff71b22365430f42bb8656197a0a3c0b900ba16d429681470b020aec1a58e81012a0dfcb2987d51e6a3b9432b81bf131246e4413c873122622dc3af95628fab0d2c1bf96532c5e15747a38f1d1dd6435c9dc928710ee0abc84b83188d4b238c9944581828e02e42ae805d0b021a7c7978f3921160d4c943964d1e391a7e02e8e808b0302e402e82bb857a3a020a3c0b90aba015c02e81471d0200bc15e834b0d3e3c7479c837f0b020af4017855d0b6a51ec29e85fb055e0c6484b892d0576020234fc02f03e20fec1718f39236241320a3c0b90aba01742da8e81005e0af41a58ff706fe01241919689235e365479c81470d3d0af601780950aba015c2da852d2136027cad3887310ee21d448990971256558cacf80710b9e1d7c0a1843b116e05a42fa86a51126388431341478c421c5490c93bc81733d1402ed0810172017415e85572b06037c3ea882710361c9c38f87231a96351c71f8fe5006a162c0a3834b06a63944979837f068a399422f88a2828f3f942c480350c36071436b8095210a16d429680df028e21cc43a892b0f0a09944c9837f116238cc0fa8657002622dc73287630dd630b2458cd471a96044c46888b11cc9234649185b50ca254cc3b086b50d6207dc31081b30bf246a2413d0851cc50af602e80b9057a16d406f91990faa398c822934f125621d404e8035009a38fa0a3c09f29b2028401a8e4f028e38ea02ec05d0172560c06f8e5901be1f5494d8e628fab037c711457f9212465a02ec2bd017216d406f8e231cb2156401b857f1c7e01741a98e5103e24c9c9db882127b1017601b8559012a35246a286750b6a14b4ad390a127f6027c36a887310ee441c7328913121655dc29e8e330e321c5c32e89270ebe01722bfc0df1cb2156402483230faa15fc72847d583861a3a15ed5830173420415e882701721f54468855d0b6a00bc7f2881b0e3e23c449588752372027c0da91e906964f02478d36f1c1e384c2e8952f0b9e1df47e186cf0a3620a45bc48d18c3615a4468892b10ea) (ReplayFast.packedGroup 6 0x405c7cc554da5e654bca46cf2f01934bcc2e384931d8e032474995972a9a3daa064d48d1f32171c249809b00a603247b5548d8b8e124c76385b123164bcc74980531f2a3daca4685d12ae724a47f48fc6a91b1dfc7b540c981924bce2ac8f9481933a4c9798f0101924ee2979ce932ae640942fd8f9b1f2a52349795597a3f21624a1a89292b9e3fa4780959703ee4dc2ae7c0e903c205ec2e384931d8e24a47f4959703ee084414486ed1f35565e2e384931d8e560e98d8f94aa9b02d4aa680532ade3a4a9adc5b100a24d6ca1d556f81de078402191dcaa9b157c8be8e50aa8b3e643728f9aaa674204763521b8c4217ec90d9430aa4f3dac7cb8003165a3b1aa91d1991f1e53ee05c8002a9eb59cc029855b1f29003e2dd80971fd222dc0079298a9bb02448fd9269059204c2927c523249d531611b84632a55530e8459025223552de8128efa89a715642695043806e1564821547381d20624a19c5751a4543de49590f7125150662ba8750915300c41848072843322a410c53ff81b2000a9fbc30927ed4f6617f890929854f062e8934d25114eb62b48750a75314943c29232a71f0db488752158066425c485921527e94da62d5855d26d14e361af8fe2a71714b4019855b0a7614f480193110bfa17fc4e58926a6730dd491b533581ee45722b3c56728d93ff60218ffc9d23012c748532985321c4282ac5bd20a94c5e0fd9316a64f1704a3851bf8dea167430b91bea60b18b432548a18ab62282979c55928f14b5607b85730f06548a8fdc01923f545261ae9148a55f41f4a1852ab893a0d1a938cef31ee6084475f52638032007c046523d869e3d92910c4e7068d48662768388a2a713b4a7d513d806e48842a04225831203dc2b880910e0617b41da82ed22a645dc32683890bee43b489e82250c59454e27084ed22a5440e8818ffe9d231594748521780e603d49444e918c363a428c4c883122e425c44089090ab64f2ca3c91892511483630b86f5237d476e06680d1002e0bdc0be94c5244546fe33381d90d3146c6ad081c525fa254400091a9a20e4daa8d0c361216511863388460925f081c36886510d0e252c4a890091fd222d449780bf04c60e5ca494945a06207946258de9128946168408002a2c3000c080512b81c602e288ed5b52239444e3bf8fe91252099287bc89d1fd226aa872c0370a56025432b90e4a137220448a892b2135439645b88731ba526764398fe90c32267284dd67927fd41ee0f6901aa09b16fca395045846a1b2281ec1bf237140861318473240d401e01780a29ed30a64af348a581be014a0e5c3f10396229446d48d984a24e62188c3ef11b20c427aacf6906a20d3c7aa4f699ed20d4c7a54ff380920fec16e4f0d819e13b40664ee7807e4abc0474df18ff2114a6e9c1bf0139367e0de83510145365e2759262832b00bc2ae81950696596a6b9c55d0b564dba6b3c0452715358e02895269a7f00b46eb4d35806a5852695d38d2ac534a61f483e706ae0d02693c5690c99312e0f2817f24e12e8e1f383eb043e07340d54b8187ca0fac8374b77807a401a0cdc3e507d6010c0cd4b2d8abe02a6054943496530c2480848f183124822468c1890aea482203ac02d07ca0fac03a8d4711a2355c01d81e1200d234603a8d47005a45f45bb8de3006e171c03a8d470926359c6dd83751702027c4398fe927cd124e06f800280eb312c6ab8b771bc62344016855f00a6038c03a81b5276e21dc84b92870e2a1eac20c87331bf6124c8bc48d18b8e36ec0018ba31ace21cc2d88375260901d66258d5716ee378c2af802d07ce0fac029807511a235e203acb771bc6312c6ab855f00a600b403a8da513060f9c1f2851906c612fa03acb771bc6312c6ab855f00a600cc01683e707ca01d404f8877121614f44788dcd0a320d6425f48f187ca06f459688f116520ac41de8b269897312c6dd8d272102359a693c02d189636ec0778b771bc616c40288d27120e24444858fe910e224b405d9419287607dc0b086cf23b5349e0168b771bc651ec2fd81e12419312e5bb8de30066157c2e383e907ca0e2c0018d670b6201441ba8fff1102220c48490970a7a4fd438a82ff061245846d24ba39aae438c5c0c34b06412dde025802d02fe34fa5adc0d70b4640725acc87310ee244c84b855100e215a45a4c62102c2474a4d0c5692411234610f81aa80eb0fa41f3834b06fe0d02016c5c7005a0e2c4d080031bc614bc46889a1005a0e2c2e380031bc635d46a38075009e37ec2ae8d7280eb01d46ab49a19ace26841ba802c934301d4016838b06420d2c6ab8d911ace1dfc2d889a11fe602fc43d8875217624ac1d282550ba5268644088871fd221d485d892901420e9412d85d2919720cc424441b9faa1d4203bc0332b2d01d698f8de3005a0e2c2e380031ace00b403a8d9108360a8c1c585c700060c841a583611bf6016c03b8dcc88370e2c2e380030f5a369203ac07506c2106a03ac075083700b41c589a1064101d6016931f11962d2403a838b082e1034293841906620d2c6e6841b061236925abc375271d106e1f383e516ae2d64236841a80eb0e2c20b840d0a4e106419887ab0f3e0f946938d291a5613ec03a872917012d26016838b0b8e04144d0c02d07164c7c2e380031bc5232e98f8de3005a0e2c2e380030f5b0d7c1904477815e))) (q (ReplayFast.packedGroup 6 0x13bc91544058a0e1014281504d850a149a80fc46722a9400661b8395190d3e663dc8f95a0a64c227c7d52f26ae4a627b5c0031c0a407a7abd29926ae5242797c03106124002780c705249d25d623c897491b310dc46c405d84920172763c3572c553a4e2b7946a9cfb1c9496242098a5a0822437c04910dd218e30b88629ca309acb074e0581b64ffa6e8c1132605373e26b8df09b9b167482646e785321b9a6e5c0612bc9361e06e8e7c96b310f4a814905829e4dda42bc02d1b0d17be03a8e04817b16dc05e45e9813247b207bd29b270503260648f970ade03dc2f78f6b01be39440648f9701ce170442b85e90b36167c7c794f51d25215e06486099f2e17bc3c38f6a8bdf03247cb80f70c1217bc07294108c1303242b78f968bdf03247cb80f70b821824a3885ee8c1303247cb80f70b82167c06d94688bdf3e6479780f701923e5c74980950bde0384728936d10e621dc8838913212e242c0648f9701ee17046e78dcb0e0245347c78f950b6a4e2a2f7c0c928223e5a112c56522f503de0648f970ade3e540648f970c1217bc2ce859f1d26166c7c785890b0a3b1c42b8f6b120a3e6c5ac8dcd1ca203dc112837516e537360648f970e0600dc8c4931b247207dc8e78f0096b303247cb855b25aa3942482c0c91f2e1c0c482855b1ca203dc0c4933501221df417f83292ab63d5a482d3e1298621cc9db485781923e5cae2860981923e5c2f7859d0b3e3a4c2cd8f8f1d8e3cbc84593b710e618247cd885700a63e542ad8e510f0e03e4b35485781923e5c2ce859f1d26166c7c7908b276e21cc42b8f6a8c133fa4ac145ef9d8e03247cb8b591d26444c7b586091f3616ec2f78f2f040e241483b91a4920b422c9068b8a8bdf3a4c7b580c91f2e44bc0648f970e0600dc4829499013e3d5c1a585ef1ca23e5401b91891f8d17be38180f7044a17bc817490590e6215e7f48fc71f2918265ac8e931d8e444c7b580c91f2e50dc8c38f2f01ee39444828f8f24ba03247cb86e90b7e37446e693b710ae438c0da86610696501c8528699227e0a643e486090f5e4c1c8c9518781923e5ca1b8b591d263b1c8898f6b049203f47ca9187267246960648f97276e44ba889c0c91f2e444c7cd85bf0dd2512a889cb591d263b1c0648f9722263e548d295c51e5d4696728802f00a203247cb9299110221d49b68f990dea4624897ce911f1d444e0648f970e0203247cb80f92a412d6676380c91f2e3e545ac8e5101da565c0648f971d8e3e545ac8e5101da444c7cd91f927ae3cbc11f86d3040e1c045a74b59a2263e6c02d85b7012e03247cb8dcf1b9624147c780330ab644bc797820725324d9c4408883111205844849097122e50c43108b591ed646449c58f98a3231bd4a6f512f81923e5c0789410a22703247cb90eb8b7e26025acc0c91ffa3e5a482c0c91d223e5a445c309005e52647f08877001a538a42bd4c3276d1c362929232841716ac8898fc6819303247c7820b263e3a4a105cf9501923e3c105870d1e5e215c7288d7323323e6242bc0c91f1e3cbc2b5887d0082026c30d8183215e215c0fa8133026a007c3e7808f25be49ba42bc0c91f1e186c857818310fa3e642b580410b56044c09b87cf10ae3d5c20180350c92110c04e8621253e21cc43a804f122624ac2aa82650e564b3242bc0c91f1e186c39390ae8e1b082c7ca80c91f1e1c3472894eb1d8e016c8be8f6b10ae21664398fe92009215e0508ddd280d1c362d580c91f1e1574017805716b246e214ad3bd169201c2105c20b1e5e03247c7820f2332446a107c04b02fe186c8e2420b836a03247c782492a9a2e2c84590c3210a199c8de40c98b8e0324728855f2a4e082c7498053041e3cbc7ca929b2a463e62107c5c701923944a93855f04163a4c02980e3041e58f47cd420f819239442af820b1d26373c6e5820f1f32551c4508f94841f171c0648e512a4e157c1058e9300a637446e691a48417215c7808099019239442af80330a56373c6e588591e5e4644482892b125224b44848fe9225e425ca3d853d1d8e4a249fa85fb00a24d6ca0a816108760b94107820b21d6222c00a870d054e0a528c8c8591e5e1b3c2e380c91ca2549c077852502fe5282897c5c7019239448409526a1d704240219402920b03248978e5090b3171c0648e512a4e215c78089052a6607ec9ad485790ae3cbc42c89058daa1b5caa2485983aa032472888571e5e171ca93855f120a03647638859285d24160648e5110ae3cbc2af90eb285e54bc76389051f3543ae0648e5110ae3cbc2e395270abe37446e6892b125a242484b947b0bf621647638043022642ac9eb92c102661614222958e90b324a47f480c91ca201449ad929903ee43ac7cd4857831e171c0648e512a4e157c019852b1b9e372c0778333039e3b1c90580970b6201447ab91910d9e173c9ad945b125624a4496814112123fa484b947b0a7a3ffc03984d906060c2c153888b10b217cc42b5191819239441998ec700a216c40e785c72a4e03bc2af803323222424a3d85fb02fe010c8e240c9a91a171c2498ec71f2a016c0648f9b25e616c4af98f992cfe54a4749892b125222747f489ab2bcd57ce3728d771d263c0401b928eabcf3c0405d95cf8226075433681f7035955360898b8a819355344948fe90b8e124c76380c91e5e560e1039582ab2f) (q (ReplayFast.packedGroup 6 0x19f44a040d9a21a53f203ec785078a03643e7807d0f421f7ca618d4f00fa055496d8c550a4a2e2c6ad46718b0e164c34c407d888a0f1406c87cf29fa1c84163807d036a2e6c09683e50ce245b438983d309c2386417b946b0b0e190434c4713888a0f1406c871329f919c61e2844501b253f4338871382aa01f48d54671823a01f40da8155088a0f941e984e11c3205fc88b43c580fa06d45cd8155025a11141f283c9064641dc201864102521e5c34d80ab1b123f2206cc74b29da01f40da8b9b02aa0be41e9827f010a15bc09483c50ce202cc06c8587171a01a4487946a8ce304740da844507ca39a407f951d0362197c2c98b8c878b11145cd864100fa06d409683e50d3653e48ca8297203101f629281b502aa19c42c4807d023a06c203ec07d06b639a203ec6710b0e16141e283ad077a0f0c0da8b9b025a1114a61869b29f204a416882c528d601f43a58b8d2cca01a427180d08ce30f0c0da86710e26406c7348671036a2e6c09686410d351c4e0da812d2b9a06d40aa844507ca047480d8d8918ca40e470c4671836a05543e5811d0e264b6c0d8867110491c4e0da83c3088a53e490582c529860b443e583c5077a04b41f28e6929da1a64980859322da1c4c5c69018a98719045cd544f85ca54ec21e87b7289d38de05c8e369cf302e473c548d8e661d3a5cdc785173540e6a8e81b104de40e46e24c13982630ec23e8c609e171abc2034c55a02e0f0c6f94b9b97361f3c3cb83e50ea6143c7e44b9b82fe31525c8c15523692d3e5cd8b910d5e2d3a62acf0b0dee3152952c4e1236b0d5c8864c55825a0494785844502aa100c98086e6927f052c357893e989f313c62a867d18a13c2e222840306465a140aa8445023a04948da840302520f9480c8f0b254a0b44b255427a0b254ea952c29707a60b6417b89bd28e146d6222840307ca4064287811d024a055488b81551e1711147858402a3570edc8865117a41639a40d88d812073163cad84f0b876e0f0c8864dc589c637122fcc5f9100a1eba70dc7df09ca386217cc4e10fc20be470c4dc996264b2a6e2cd8104793626271850d2a3a39a26c0d1170355305e63e8c3f08fa305a5c6c2f51719055626f844502aa228e0bf852690071a0c3408ade82ab137c222815508061e5c70c8de929fa04b440188a2971b0beca3541a7853a019c0d348a38f3a228c320831b2c95228e18d8785291a1d2a401c4df02aa111420187971c321e6414e837b2746049408e81291bd253f409683e5092a1bac18d87850e96206c78582fb0aae51ac2ca834307860d6c34d8803171e538434089bc90073eb40298ea68eb71a0c3408b8c835354ec3d990590fc9055622284df02fe149c14c835702aa41041bd903882ab111426f817f0a4e0a6409288031b020b340aa81a9108e1d6c122837f2b5646d4060859528d51d6e0aa86eb0351055622284df02fe149c200812510060f9470c911506f605548da875b114506a609684df02fe11142938125100606a46c491a7260243748da837f048936263ef8401104a1e144244d818a4e0d5c8d54d67a6022092401cd67088a137c0bf852705320d5c1bd903910064e8a6b3c44509be05fc293829902c2386482093a3024a43bc81183570b2616242cb866d205e51ac6b383b906fe013c6328d810d9e386c6b592a51b2936063ef87971a9f20944244c6598ca35346a981c71a9d31966328dc903863622632c1c503923602401c42508020f948118593100619bc632946b0f5e0b4417d8dc498cb164c2cb946b05ee40ba5f5cbeb284e31943578c76a84f1aac3548c6a97d72fb45f586a717ed2e6603394268703019c1c080ca966b2e3c59b867d16692e3e59f8b8f0cfe2e62a50c14b087a24faa46c62d2452190c39d8848970f305460e867d1825055626f829904de09140aa8067170d51c696594fca8d704a4aa4538785de4e1a987c2ed018a4862906c1bf241946a60c4930ea2e302448fd917129b925468d48950a8d315b402f94ce9aff081c32885b10dae22044958955017e35fc13254618bfe17f4968545ba53a4f928a6c6ef2299515e2cd8980a6fb4df481751a58ab24692a25c5c1130150de0018102a85f0144a5a54118b3e26026d5c2071b5549ae01b926b25314da62df94708d23198434849498b5600cc2ad805712724da44958929125a242448990970a764ef403985fd028610ec4a48626a28f4db40e29146a807081c82a53ff8b62241c4858fe9122624b498d94310d52173a9ebcfe9212e03d486a538b859241da9c3c2eb005511de1af8476a7070ca4a5e537b8c36515a9bbc037039249b299ac2ed07114c1e1f083e310b94c0e41884ed0d914c062c5937aa5e71ee498482bfa602263a15bc03100dd001e15f8007056d4b7e4019212a59b3c5c1038eaca58b1e643d28728a583053c35d8240a4df1d2418d873296f310e43dc8b78a4bb10742078330a49f16c487b9528a34307b48d0522b92261d7ca3a520d8b5600dc04a8dd3225f44bc8c151f9a6364d5c49c419f8c2e067a8f6c909270d473e0db8e7510e651028dec6172b85469602d8f8ea31323e48c3c8e91b9d22864509546a2a7015c9b4513f8b7e179242fc59f10bd44be2058872a227374c0df9460a06b0b941c69034a14b1e943d3862d08461cca83bc44329f1205617691529027204c3c588148a07) (ReplayFast.packedGroup 6 0x2cdc59e8b3f97262d02595cc59187a31d463b87c10ed231c43b98c6f0e7a2caa405cc5f10163002595cbed18e6300c4058c768cc730a45f08c23186e30bc61687c10d562e4c6194297888a036498681250e260f4c27184c9078a386c03e8155025a211c14b866318522f8461b8c33185e1f045958bf92a22263484694f70d5e18dc6154b2b859249740418b2a8cc71114986866318fe1da463c466389920a5c3dd8663190631045f88c8710163014164925d01062cea405c7f307be202a331c2970cc61da462346638f7613241ef876919162fdc3eb866318160b9421e9511131a237c0a5863718d5198e164925d01062d0214bcc8d186a1da464240d98582049438983d309c60f1470d807d02aa03640648bfb0cc60a5c4238b3f221a506a59fcc07183d0a5e0968c130f821a6c14b8b3f0cfa3e1a59fcc45191a2ccc5c98c888cc705541e287130582049403e80c917f604b4609866306a20e441c68c17108e1a6c14b8ea70cfa302459f827f01061e0c0834c17990a11f4620466381b204b40aa8713024a386c1e280c918261f045fd83d309c613245ef8c1f0cc630544238c078ed23062331cc1f0d56198a06cc0c9024a1c4c1e28155088a036460b4bfb984630d423e8c0c969b1edc3de8c888ce342348f94663983a307c60d94f70c0326a43f242c1824a0b02162c43d20690b06160812d058a210c423869a858b0b041e28713058a386c37b8c66858b0b042d286750e260f4c27183c51c3601f40aa812d088a1b3c34d86990ce2405c6f994f90cc609fc9c582c50546210ca358c5700f218045fd8c01189e301a300cb4d0c0231945c5c43d284518064c789971cf6257c30086d91c0a171c0824b4d9852318c3b48c5c85831c4c1e984e3099210841e28e1b00fa0554096844507ca0b043e5812529f20a8c41290c1108a210c3f58b4d18ce2f8c5c58be91852318c62f8c5d180253a4172843d072a53944d74c6798ee30b43b48c70969b1114a7c8045024a4e2c5a680aa97170b043e58125088a53e441287eb0f4e210c42283e507a6108486082a30e26138c26483c51c3601f40aa8b8b17c62d3462b8c4f18cb322c61987691905313e3db8c4e98af1a8c3168bea989f1f944c68995211a23148f98c3718164004172953a969b1f2c092844529f220943d38045025a2d349c580830166167c3fc81051ed618b45f58fae97c72f8c6238c430d5620ac4d789912762542461f82cd17f52e2e0928b2b16821da459d42c183060b02405c2e50fb210f4a88898d11d2423446f8457041a53da160c445078a01f40aa880b06620b04164834090170f941e98421218204a45c781250e26138c26483c51c3601f40aa8c651716202c3638639201a52325facf971c9615747c5480b888a04b40928b4d109250244058beb0c722ccc6278c6318ee315c5fa4c4f8fb2313c6398c3d18b22fb46368c2d18a2300c9d8843d07be14dc172898d11be080c1068ee4989f1aac5f48be717de14dc5fac67d18a92cce63a8bf50d563232405c77d1f36202c6278e611f563ef4001855f020a2cca627cc4f1cca029c2af8fc0901705842ab863912fe319c634880b1f823d2436b8b9a98d339847d58fbd0066000c9e08edc98cf32245fa8c0918d252846304c5798c6315c29b8c7e9717211c5c54c65888a04b45a694fd261a02cc055859f020a3dac63288470c823bfa632c0a710910a5e61e829718e92e3e0928b8e966f2cdc59286ab1681315679a86d51f492e6e6398c3d18ee2e4e3f28b91935247ca5c7c15507a6138ca8e471387a6138c0aa81b52a3a1c4c14186f7169d2e2e32087528f43060c1984713836a0f4c27183c502aa04b4222817f2a3a1c4c734869b26021e825a7cb4f0192071c0e08eea96ab2d5433f86811a352d5668c86831a3d2d3e0648f4703723c525a6c54b261a42ca389c1830e251ff6041874e8e272d3c0da812d0ffa1a6c0aa83d309c65474094817f1c3601f42228b550b0e168c3fc8b4d00060414034875b015651ac16284030f3a18b43898fc296ab06d434d901b01660414986854b00062d365aa8b4d1e6a06e47824b559f1a3bec0dd8f28969f1ff470d878310911ff622294f922461114a7c87cb02aa20943fe914e969b071c0e08ee488ef011423b475b836a1d6c5c74a19997e1a0c66247f98b0a16243644713969e1c4c5aa86a716991e8686694f88e271aa43558b9287a701f422288a2878b01f422284e1114509be13784e304810ee61378dc4852f11f460a407d80fa1114201879707ca406428794fd02aa3f24b2882f905ea574c5c6407d87720a5c151812500fa0e2c0aa812d07a60f1414c946a87a70ec48da43b997361904200812502aa04b42228b9109c20ee417b8e1b208221246b386e6878b280c50883c50f6e0be4a2882e714310f165038a03289e284214bc12500fa05540968c5f052e386c64583c50f7a32249528e1910861f84641876519010f160aa92a500fa05540928b9b18860a5c70d8c8b0ff21904639863918ce1a9c1ef812d18be17c43ee8a1d02fe04742228e190fc247cc64089ad135e39ec4ac894328921c24a8b867d18f62fcc644930d28e20b346e280c7108603041e9429780fa05540928b9b188628740968c5f0c72319c3208c7302fe047414b946b00ce37145f9814b2a2e1aa44a389b123e6322c41c8c890f7a)))) (q (q (ReplayFast.packedGroup 6 0x1440a8407980fa12bc25684ab00f21f3c2128671025204b408e83fb165e22c43f187a30fbe190c2fc815510912cbe28d807c8ce301f428d86708eb71e1c8a8467180fa12ac256812901560fec08e812d165e109403c8499095e11ac3ad867111631f3c255849907ca0d0470c84e1201a0d1439488238b161d742a346718fc61f7c6db8d531b420d3c338480b8a5e14cc39442d3806e42242a042c785a60b1c3e783e5259652fc5a087a1900a4452331c52f0e5111165ac843d20c51096423807d0a16146c22284251c320fec3d086412d09109603e84ab0932109232fc7b70fc917e6859872887733cf44588e9e85f3208c74b429f820a2f9c07e42839c3a3a8c2af8e9680f304b403e84ab095a1264222829f025204741fd8079050602cc2c583b905de0be21dcc07d095612b409482830166161c03c829f0a920fec1e4928b16790bbe041866306610a0e177807d0252356c08e84ab0932142c2fc407980f20a7c094854900fa047417784ab095a126422283e501560a0c6ad83b91d362ce40dd8e7285070a0c094807d095612b405582ef1d010a0e03e84ad00f212bc141875a87735474aaa83b90cbe163c2c9880a969b03842494079853e04a42a4807d07f604741778b2f095612b424c84451d4e02cc2c4955500f23eb259ec29f00fa14241e483cd1c322e343a640798166167c2c58587015609fc0b08e051eca384c7a38fbf1e2a3b7c01c81fb167a01e47314b3d8b62157c9b3407980f22cf250cc03b0155267ea7995188a8747a486b42ef8a860a7c03e84ab09321114094811d07f6267c04183c905dd267e2a484ab09320d04945850b1c31150e14f8b2f00fa12ac256849909e611140b0899f0d9e0a0c2a18129023a0fec2a48b4d038a2864a8e84e306824caa5a6cb39169a00d47ae4b4d9672027443c91451e7128660e290d6933f01f425684af0eb6150a389cbe31ea1150e14f8b2f00fa12ac24c87131f5a15242a1801b298d1c4e14f8b2f00fa12b459c871309c62cbc03e84ab0932384c70c842582521092389c4ab095a126438981af0356165c9df47139e2a06dc28e8f46853f01f425684af0c821c4c3ad829f025201f408e84ab0a122cbc24c8341133d1c4e14f812900fa12ac08e84990a120f241e694ed0bf30d0470c429f8c8201f425584ad093212bc2228b69010a04a41fd829f170e1c4c212833114320abc70d807d04fe02141fd84ab095a12bc28588491c3205542f090b3020a38146cc4425823a0d0214fc07d16d209fc04283ff025218e43208b2f095612b424c84af169a0a7c41e84250ade041a212c11d0166161c3318b8d0e950a7e13f8425023a02141f2884902aa178405981050b0e16242c580670bf20a7ca354b4d8a16267e7098e188ce32d945b08b67169a2dc44cf86a70ce12da603e84af095a19043ad8b9b165e12ac24c846b025202ac5f58be316d22dbc5b68b4d0f7626944c887e497372e6c094807d095e190459784ab095a12642228beb1ea62fa4035811d1f0e2e1c38982af05de28625f5c3fb00f92fa65f494630c82171c00185751c8a04143ad4be98c8215a47208f71010a1d6a5f3c59f01652e6e28e807c971f16c49e04b5580063dd2389cb550e250d065cd829d05ee0d02177c33105de2e6a5c3cb8717ce2e3c6704be78d061a0466d4a1997ce2864340867d18012f9e6608cc50cfe30225f1d23d1d4d2f86aaa846124952e6e14e94bf068d286650c8c02971f19fc66e4b4d96de2d845b687b32a312d062c9802a967f2ccc3a942f985f21d3a59ec345166f13849d742f985f20d1259ac03b28412cbe37b8b2e96673f6c3a44b2f80fa12b4257812d0d352cae081807901a5228e21295b09047208c79a480b80ce202a3adc75b1669202e20e8425275e033a3d3c55f2b511c4e63e8c5b0cfa31b2331c587270d11564ee89c5072a270210dc4d508a90366351821a80fb01f422280d9083a228a1e9c9910fcd0f1635584dd29ed0b0623f9518852f1f948a186da841b283c0154155810a09fc2f0810681b3049438983d309c613241e28e1b02aa111406c94f9108a08344218c65025a0a5c3c58be30cc61edc5f48c6318b653a416689af18022644a84429798b21edc639420d80fa036442287cb0582049438983d309c6108470d8155025a0f9410690c110860a5c40586a317d6060c083863927021e9a405c7cb025a060c08385c70fca2e6c4cb895f0db219d42b786430ff21e9e31687a710491fe63fc913e852f2cdc59f8b2e841b1c4c0928e1b078a03644218c6481b304b40aa8e1b07a6138c3898125088a03649868297041a30fc5f78c7f18b631ec63686ab169a2e4a106c12d0e26049410686638f6a1f0462f420d825a055403e8e1b07a613242718713171e0b0409280d9052e0f14222930d0cc62cac59e820d05920daa106c12d041a2ccc4058b4117e5202e0968be11876202c6304be19682310c64487f329d219f44d6895310192d063f28b93131a311484694f69667322c6318c47191a2fdc60587d70fca10f433e83df0fe60b944c6899711d2237c4af86db03f2115a106c12d0d362ccc5f5863916820b945f086ab1916318c62387d70fca10f433e83df131a237c101820d1dd12f860968be917e62f9c3f28537131e39ec0b74b4198161aac5ee4b3d82aa386c1e984e30e26049414b827f165e) (q (ReplayFast.packedGroup 6 0x1e2c40644258f661fb42125039881e10440628388a06f138c1358526a05f10e4a09901ba0c236da80cc4e1076e3e2a800c39f061e10242824f99887e3e627c5c27f21f53dae14c835d26793da63ff8824829b05347934f0d81ce44aa782c66d0b864112774d09508093b960a084cf11bd2fbe21d9412926f17c45f789370c0917a61d885e89dbb19f44094eb3873e13fa74fc39d0a0e240e48188129d2f40dc4c64e4b8fa2193270dc4390fd1386621c90529c0b1a5481644e9834613a449e4dfb89724e2a6fac43f20bd371601e917084ef09dc87d43bd888e0ef42934db7899a13fa6d0c4410956149a6ccd0fb08d62612605c4390a0a4184a09494385ce0c4a3c6c14b0d52302c21c88fd1322250c3c6438d871a54026c4c56b2195359ea0780a08f1b189c3c687e69ac30d840804217a53a15d49f24149a2de034a05bc0b70292085a0c9c193049e3baa6afca0314120ac450b43118f860ac41884d538fb60ba409446718282522a0b8c1710ce1353e84795ba9a53343468b84731a05347e01a8353013d346e32885b1012e1b5c6bf93db0ec61d8405f8cb3a9b61ad218ac429062a32cc17a82d49a3316c487b85d284df053c1374ce18b3a358266ec3510191336e165902e998b24f41a44cc18fc6192a2f3c58f0b12179a5fbc2ed17ed32fe30b86f701013236115828a9917147491949a182fe186c4d04c898b6246ea643c6ff29dd0a06140808e990b4f1ca4c4c818fc6190a63fd19f229531f60b0888b869e222a1ecc51906c6038c1ec4c7b8826103c12241cb8cfe072a63cc44b0c9531de6af813298eb137c270834898e70fb40034c678a5e3ac475985870b1a319a637c4a1068d31b60aa8ac698d7161c2c6898098cf15646334c69a3261eba633c9811d69319618480311859318e2d5855d269d318617283952a75317e0a9862c98bb138c1224c5b899a4e523cac7bb0fde1c2c3ca4c598b6202ec9ab952898af0cb4a5e4c4f8da219442e641d983b2199c8778dd10489311e2ae9242988b01442d880330abe4dfa5d2c92b125a044c0ea804323d904fe2af8913027d1b2e494954684371fcc10d45e9888e0bb419841a1842248e432d81a08a971c9c2b486ca85532fac1a58e81029a03241a68f1d055217a47a2854b1e7250d42f48f4507163dac75b82a912523fa4802800100a238e44948fe9125624246f98f470b62025c29580450a7617ec0c195c71dd6195c45b875526fa3cfa2a5c14d01920d3478e829917d63a04022834b21661c9c908854a8bd301145f381d50b3e0a642f48711166b16444c045e98b3e15bc3c189810e022db42c888492452453a154c2a91fc638e48b2831798823ce2154c557055243c479c42a99e8a156479f414d97d63a048d08f39055238e46208beb1d02053478e83171d6e468479c82a91c72485444186188553053478e834b17d63a048d08f39062e3adc0ed8eeb1fc600ec59a8f451e8e15d40f680b30b0a16242c582a904221b448fc8f3e855300e40c186570b6201ac29580991e923cfc02d85590bd22e94622853b0a7a19fc154956b127131162ac890712164f8449686cf12712e960848191026642dc98d45e980b600e45d28167112638842f48109021a042c09986270bf648722f4c0390a5602641a585e906da3ffc44089092bfa005218bc38b062e000c8d08f3898470d0c1a282a108be182a18bc59f01b641ea0a6cbeb1d020d2c14c8045062e50ac0a643178716513461180451ed607b4af18301062e0a7a0a6c045188a05342c38c42829b11649958299008a05340f695f6988b0a6402283470b16310e0f680b298471c9c79c4beb86a203241a78f1d289a0d3c78e8beb1846459479c4c23869e3c741a880c9184600dc38a834f1e3a0d440648e39188214f4943891110e23cfc0da834b05c531062ad8f3e97d70d3c78e87271e723d1438a838b006e000c75b8f3f0ab2530402d853d07222faa61fc75d08be4522307c115009207c41fd860f027130f622e834705422f8261dc1ed220109067868240986f3fa44949434986b03f4b364c2f85961d22257c77f095d30b602893f510fe4012615c56d22f530a619680eb2979308e19495e2983b4f440664b31812e58da593cb2716760e7c5984c1b80923da260bc16920ba4c22609c681091e236a605c439181309349cc4c0784ae4e52595cb2b020d300621c825b2726508a5fdc37f00052fde27695f093631efc24283ee8f230974280478b8f161e4430149478d5e137478594f7128e26c25f9c1a302bb031411f415782ba055a218c14104a610c25f7c14302d524f6254932c91b71ef41f888db10ca24f44d386030f2220425f5d08728292fa65f4806300c24b0a5f4c08b011a0c740bb4b9b96de2e1c6f14b8f8ab6014a5c3cb870bdd2e362ad9474970f36ecb398b871b7637ec2ad80531ffa355a5c3cd4716ef17bc5bb8df51b752dde5b7879f1b762d042b9832d2a9d2dc62b8966896df3a442f74b6d8b7e459a5b4cfeb1ac52c960db81fb16492d9e31d885296cb0dfc69449a39346438a5b0c6d307b52ce60178b39013d02c60f380b096831e0c2f74b3d86ea16f48814b39a2d20c62597c3e5189522c6050909d2ae90fae1f283eb16ed17e628088fd13221fa2257c05b0b6e0dd488144258d0220420aac4331f3104a626c814111bd04762af8b8e80fb) (ReplayFast.packedGroup 6 0x2d04423883d13c6319c5878b17160e2ad457f93b1131a42343b991f329d22a2c3538a3d102a2bd2633c7430782111c423883d13c61fb439e8b4100520074011802713b6277c4ec89c929c2135c9d8898d211a1dcc41583c5138a1a9c4df881513a90f061d58783078216542978029014e000c94243c18782008c2c689cd18ce033c19a89e129be373a229c7f3099611cc2294dcf93be272421c87e7099611cc74b4c67939a0f043a187470e7a0eac014801d0046009ca1e89e113b627444ef89d929be10e43f3898d12e223a46e789c505d213343b9948713c60dd42a6883b13aa5384a2489bf04aa4e546338485051a43c41474dcf85da0ed41c484e713c6373c4e4521985da4862a1ec74713a20eac7be89cd0e7a276c1d583c10a9a27844ef89d529be10e4a1e94490fce49744df8999266a413c4e287731fae278c41d89d6a9cb10e428288fd13221f9c3d987b5160d5126298815b0c5a1bacaeb543d8fc62d0400e85310046479418e8c5f031a18dc7a6c83110993d2e2978f4f1e9a15647a54dcf88e6373a1e0c2a30e861cf44f089db13be27644e687b3075b10e438487e7287a1c721d5c3ad071627841e0831b13be1ecc3f2899512f60eaca24873913b6274419189dd0a661e042e5917b0ece275c4e286eb09de20cc3cc8662a89314cc399874887570eb44f089df0f661f944c78953078227743a2873f13b2276c3b389c522f60eac1d889c310a639ac375940fa45227221e0c59500520f021ebc53305ca0b9c4e28fd313b50eb64f085330f0a27741d683d713c61da44e2878b9fa645ea1ebc9c10f0a27744ef8b591332413c4c790490a6614c441f89cd07ae3acc7ea89c90ea21d2c81d86410c761f3c4dd89d32742271a1d6c9e113821e144ef8b590f660e2c014801d0046009ca7088531092146c29094491376503c4e894e328a20a8c1d6873713b20ac44e384030fa2274c33e878a875b27843c288531092277c3d9838b1382538ca2883ad138a27748a2c76713b50eb61518785138214cc29783ad1faa270c3a582ab228a1ca2a71c53305ca0b9c4e28fd513b5503e4ef89c10716155c832940f05ca2712a24c9e10f0a00a4013801d004653844e089dd13be2d644c78e7b0f6651244e885cb16b226544bd838b0f01512631f863913a6275433e9448a9bf14cc29787b10f761ecc3948b0498bb053c62e54dd8d522bdaa67c7b32a221fb426e86af2c9e2632a63c999209e3acaa61c48508e62a32692cab31a4a2a72759c435099611cc75954a1899611cc27f549b948a121452454538e02544a157c2a3055d41c63dd880e832b09240ca40f78ab603da643c09520e11e8627287a089b300cca2941eb83d6321a05bc4d9016d52363e283f097e709a45f941a7870a069a9bdc56b26f5522e21f9506a7b71bb49ed514d8b7e4532a38c0370a7905c613f8170843711fc10d546b85ea243a8b1c59d22c54c4602195c6a61f0ecc987485f81e2217a6d6cb871b590ed61da937e9b2f1f7c6cb45798af24c42457c559115d02f601780bc926b11e449a499d805e2672490c5591241065605a8194a6c714ac9b15183ad0a3bfa838c5ab230519662dc865883bb0774838546380060412a15c595005250861e18342a81f14cc20d524ba496294452282b314814e3e9c78ade950b0b941738a84a7bb084477543b98b0e14bc7c983b921f24b129edc5930b1a089ca8d53d1a7a2281423f8a5ea7a3124423e8a0aa78f4f1c13e828513794f1e014801d0046009c50a827929c14f0624c82c68f4316542c9842109be1e829dfcae90a6e2c1a9d7cadd161214dc5754a83950614dc53e5393946a14dc5174ee5886e3b946a982e513b61cf44e052c195aa1cf4525427189e209c4960538f8a6e2be29c5c361059d4e061dd8342a6ff13bc99a537d8a9a2c2a99ec4bd0052459a157c5330a5e0aac1578a9f160e4cb63e78728a2e300a400e87c722e14cae2b78b6ca5cf161c00e80ad078602ca961c52f014d4ace2ca9552a517161c00e928aa54b007401381310c7a04e2950c499068d4a2e0598279015d49ae2998fd2a497526c15582af152d40fe00e8023207d490e81d8346a47b01d46eb4f5589be0d22746c7df0ff644524d8c42d13613a1e33e8a149d073d547468e87069a3a0a90eca6f24232c5c2438ac6a41714bc72a8f9f8a5e3e942ae8f9ea407081c94651ed807214f28f4c01d00464aca366c5930b1a1b328ddc77f2b4d46d602d926aa357071c829519585e21cca8bdc9db0eca278a8b8c7cb05b545be2ba8106a2cf12a41a35151873a0e6456b874514a9452644091ed110545163e789c6a2872a3c23c8aa2a27f4b9c55d512fa25e11bc2398a70a25f298423e8ac888eb44ac5308475151d44ae237846d14b941762ca905ca22f440c52e8a9f08fa2a32881d10314be123455a510388ea11e453850f1824a271a86bc587003a02bc25880aca19b075438850b78dae346227bc587003a13da859c9cd13c212144e3509da71e3fba847c77f2b1942262ac85b7012a44bc9db444d82fa1132843c1890aea4f7283dcac9153e11b455a5077806e0d44901809ea0c72834551847f15910bbe22582eea0bf050c21f90690fcd258e4b18166a0bb00a41a350538b66016c10380bb208b4a848984c37986e3f1a820c0410ad65a425fbc44b17ed1e2e4c789531cf6))) (q (ReplayFast.packedGroup 6 0x275c4e68089087209544e989c7284626fc3db898f09d241244e4846d07e10ace5608a8f274a0a8c159836b14c10f5e1eb878b81121f2c4e343d793be022440f87c70f6209f498493a50866263c151904906d60fc41eb8a6909022b021ebc2b31385072e00e8027039649d413e81cb1d2e0a4433c80890b26163474689d7137a278c1eb819921ba36321ebc5330a6243241eb87ae8cf32d04a89885689bf09f44e641cb839609f4014801d0046009c4e689bd29c2096c26f8b412a262e0442b44df8052009c00e802329c2137c13e89cd137a096c04485930a6614c42c690c91d1a43744f1819902fe363226fc81f0111072e13e80890b2600a400e8023004e137c0c7959324ca27344de94e104b619e44e3842d09061e2c3d887c90396274a3c5c029004e007401194e10112164c29985310b1a3a343d789e321ba06647cd46798052009c00e802329c202242c985330a62163409687cb13a63a343d7867f13c643740cc8e0a89bf05fc26f4671957a1a9c56544df9cd226f2248c01d004e45ca22ac01d004e41ba1ebc593004e1ffc40b81b11cd10c164f189c7033227245c8830487571f247464305a612277a091ce21024509f60448843107227744f18769138a2774299878a8333115474f4171887a0b9c82d4089833227040b8808913c209f44e28305139a0e644e1833513be1ecc6e7430593be27843d98199138210f43f3898d211a02241d58029003a008c013883d108e278ca7083c5137e11548f989c9066a270c182849108d612344de90370882271a182c7ed0f6610f43f3898f12a6415c7ee8425138e274c09789bc84fb00a400e8023004e0e4c4e6883d108e278ca7089df09b610f43d987e7131a42341e294f708aa26fa0d4c67911c505c6044878313c206644e0808900520074011802713be10f43f4898d132a263c4cc908d118a254c82783d7062606a413e94e1060a20f44f183c5137e05c44e491f308ab1a8c35394ed13a905c64f08089107a278c0b880c9084a4cd20b8c2a303320eac297846b02e24514a0292c508d105c6271801d004e11042018527206e1f440b88132860b00a4013801d0046538415181991382277c21e89e1075627344268fd7137e52844e484552166121c18289c288ab03242028db704b627144de83350942270c15589c6860b161c00e8801093e11a4056836a84fb2784044877d0756211c41d89cd13c6134427f848708e6270c4e48f831efa0cd44e287731a5502260cc8089138227844ee89cd086a212c42989df0dd61fa44cc904f1d66503a13bc2d10c3d022626f82770932009c2c984ad0362435c04483ab0a3a26f47938e8b036e3be213bc27709be11041f28199075614cc293841d0f421f3c95e427784ee4acc0cc827701120eac13e836b138227844e282a305ca06a44ef427d8b0e407213bc4df08820eac27085270112137c0cc853313822784382884913be538c7ea81a90e960a8ca7e4089833227044f084df03322fdc22083ab0b26161c00e802313ba11541cd84e113863684255930d13b20cd406487bb139211fc3f989bd278e04bc728827704fa274c4df808913761a5c33e843b1cc6203470883050ce2269a26fc9df138e055426f8199138227741cd89c308aa271c4f08479066a272226fc19907564cb4a4d82a3138227844ef89c7287a0aac4e889bb20ca11aca0290b308f209dc26f89c8a0cb277c0aa89c693a306644e089e116b226341eb89c3087a271c83289d10e6e05544ed89c707ba2784235940508f2272429792c508d20cd44df8d53138952ce9628832a93706644e089e113be0f5c0d4526d806e49b2a29c7b9274950164f089c7091e26f29bfd49b14b141ee8a1907aa65b0664014801d05b60eac7a98199228b27044e382b113b13a7e35589be97ef27044ee839f139923be536848d1535187e299852f26590f06299853107ca187a0ccd40508d6514c1e089e126fe45141b683ab0b2a161c2978029003a23bc05789dd139a270c1ce834708ba3df47ba8e8b1f063be422780030ab216ac76189df0332483421c8e9e91df5014235937f17ee27848a28335139a27243f9845311de269ca6f880ea80b5014064937f17ee27848a283ab0b0e00742219143066a02bc7e7941b94c2121452e5405a8a617bca025143a986450aa02c023228a0bb41d58bf706620f049bf94f3003a212c27785752965373e6e789cc9f9f0324a03940528352fde4f082a317ee0b2c16689df1386271c246898497ef27848a283c10a662fdc9bf8fcf1faa212aa79c7df109553be3bf8b549f9f0a8c4dd89cd13b2276c21b87bb1f9e24944c7941313bd4dfe1e09453228a0bb41d5852f1a72000c7ba96051f512fdea2983c1228a0bb41d580230b1a4dfc5fb80cd1a712fde2f78bf70fc21f7c8bdd17b13b94dfea2983c10bde4514011858d10961f7c5fb80cd0782212c1d5937f2289514e1e0945287fb14cc014801d0a620b74adb83fca28b0f044e289dd228a4656299919487a70f4c47e53a588664e92a76c53102b618b2a75c43f0fcd53a621f8437158d50f63df87b31539307660e80cea66b12744de50f185da34e274bc029003a008c01389cd29c209744dd4c67958e114c55943c18782319c41e89e298cf0f0463384df0e7a0eac74b933513b61dcc4e24e978f060eac00192c298cf0f0422387430e7a) (q (ReplayFast.packedGroup 6 0x1f2c22194f90f5e0b342138421167d215e236846f152237ec531481f89a213fc1cb839d14f6298c19a8df1154919e62f18ad9106e20fc56d8ab90f6610e43f38999209e19e4044838b077e0ecc5318a7b090e36da33cc67909be2b5c2f18ad9106e2b6c41f8ab90f6610e43f3898f209220744cc904f12a626544bd80890106207c5318487073a10144098f7d0f02392403b93c2903f09dc9cf8a908cf3137c2f1883f106e19e4566881d15b220dc56d87b3107e2ae421c87e7131e254c29985310f9a40ec55287f308e6203a33cc9ef15722b6c56c950b131e41249d08a910cf220768ca87488cf31f3c166880a8bc72b6426f875309be2b5c52585e31572211441f8adb15ba1ecc5ac87ed131e254c3b48a7b0e0219e226ec4dd0d5e53da3c5c39b0f0119e62708089076e2b6c33c880e8d2b14bc1af954e8cf30224142801d004611ac7c5808f28c5178e525843d09be2b5c2998531073e2e1c2f18adb0f8e20dc56e84d10fd2266482784ff2d0a1ebc40b846b0f8e19e454882771ed2298c2378aa48cf311ac3e3846d1ed22a922f1c4f3087a2b5c2998531100e2d64a79884b131e2664824904f1d662a94400903b07821f345488acd090a523226fc0890bc61a545258ad9087a211c420883b0dee2ae456d8add09a21ecc3f3898d132a266484688c5209e49f43c58ad30cf2137a3c5cad9149610f438a878b0e9e16e43be89b90a5249ac53d83930ee23e0c6278f86858b2b645258ad314c60b1453d926b0e9d1e2e04483bb078e29ec81a8a628d2b2b6417f92c1011214c4423884110761bac55c8adb15ba10e43d987e7131a423493e877314f64c3c51686af159e18dc317862d13de2b3409e8251273919e64208adb108e20ec55c8add07321fb453182771522121497944df89fe121c2428a6304ee2a4226bcae708af2b6429b8b0484fb27bc29b89f6815b0b2c394408984fa1cac0568089106e21048bd4437887211b49bc430587ca1f2c3d7427d84fa0224056884113b909f64ed80ad011220dc29989e30ed23f4c4e240ad84fa27340568089086e1a544e985330a62207440b8305138e10b422b846d13920f9c274903b0f5e26fc4f187e313aa24fc4ef4457811202b441080c8886f02b404489bd10420c144e3848301910f5e2408a5e860b02240568817103a14cc29883e50f5e0c1430b940a860b164c2c3812520d506665588ab70ed229da057c3d7153502b6044801d0b0e066405780ad097a09f42c980290a62008c2c68027139a538421b89df106a1f5c22b89c7060a0f7498487ff09d20cd44c68e05137e1b244e28e2113a6545c77289d5137618e44c54457833210dc0448587003a02b4057883513c609f44e684bd13be00a4013802329c21f2c092812f104a26ec4e987eb0cf2542a21bc029004e007401194e104fa022421b89c707ca1f2c7468850886f09f44e68457011200742c380af015a12f41478436833306640148027003a008ca70827d0716022422b89c707ca1f2c74691ac88af09f44e689df087202249848999209e3f5c4b489bf139213a44de825b090610121ebcaa10a661da453a87651fa62a62147c46d0191066613e81991399072e7b483468333072c0448457097a03240e58457051e0f5c1248199086e022425e89c90ffe13a48ba89bf13b2133c60589de886f27244ee8335072e27120ccc46d0f160a3c04481cb08ae12f441287fb13ba02240e58457097a0dac151846d07ae0924014801d0046009ca7089e30332271c8f981251bf626bc4d989bb1382230c82784372001115e13e828f2c360224299852f0a62135c6d690c909be1f2c7b4845689bf0a3c1eb82490396135c298827d2c360224299852f1b5a4324064912b005200744288e8d0f8e0b7426f8fcf14d2207c2678c0a903f297c2748a2289bf2a742408a6e87a7049c98487e70f6e2a4a182c029003a008c013830529c10a3e14783d7039602242ca802903c60734388428f89be022441a83d70492072c25e836b05460a3c3e382771ed20f4c21c87e9131e41248f389c6851f02240e584bd06d6137c41a8029003a0a3c8b882db104a1fac09789df0872275c40f94130cf2278a40fcb0914a22b845c5867989a22634846819910550eb619a8a80851f02246fd873d039612f41b582a309be20d41eb827d075a1ffc2348335205a0a3c4ef858d0a62164c3648c5f13aa278c21c867915c61dcc53e4679927e28dc3b98a24875b09241e98439075a2a5c5568b0908da4e6c825929087a72a7458c8ab3085a11b48c4939a875b092421c87b5075a2c4454c8aaf08da0f4c9cd43ad8f6a0eb21ebc3d713bd135e4e1839d13b9115e06489c308de27221ebc3d7039609f4044881f0cf23a3442b81f513a2135c0c78a67157e2c0421c84d11ed220941b58aab0fd60a8c22b88ed11ae26448f39413152a09dc57c48578b2a4cf2338c4bd22cd135e0e581f5031e0f5c40f867901123a3426b85931ed22094ada87eb0ce223ac4e484cb08ad19c621c89ad131e508c3388ab709a220ac35186a729da2aa2338c8fb135a132c280846d0ce206648f94671954204bc57544d781123a3413e85931596215c0fa818f1ed22094ada8aa30fd6135c22b88eb135a47cc35194ed0ce127461548f2690af09f404485330a6212f48648a611afa2fac6a6481f839609f474b8127024a) (ReplayFast.packedGroup 6 0x954202c82b272508365a0814d041a2bf421c84c90bf22b7c3db87e71332413c202478d8f8e3a32202c4050a0a20d426684cb15fe2a045558487066a299a2fccafd087214cc29883ab0f9a2bfc81d87b315561f9c83094a089932bf421c8b4115f214dc3da8adf075653943f38409099e13344c68a33150225c4a24926b15da40cc57d420d906a083421c94e9085a2c5c4fe8a9d076a2acc3f98473080a23ec4a98fdd025a2b9a1dac7df0a6614c4400903b07821f4426b420d906a08342028fd70a0a11ac26684cb076a2a2c5128a77091220042348a06876b053441a820d080a141426684cb076a1fa44cb895f09923f5c5a087df01120eec26f922914525124482864a89bf1a8c36e85590abe3c8472193db253a40fa1dad21d058b2a2419a8ab2841b053447e89731322230c3f4820d029a2c1429982c5161a1cf47ea8a570f0a1e0c54490470abe3e0a162c3b50ab6522416243b592860b1652b808907961e0c00183b515120ba4a4385591f05083641a88fd13221fa458b890112be230c39a8b0d041a0b144a1874314ad0b162af855b0f063cea106c0890e86295c1739505062627f42af82750dbe1a0450e414d89be053440a85f915722b4456c8439106a2b6c162878d0fd226648278857041a28b49cc8485025a2a42106c4df15a2053455c88150bf22b6441a8adb058a1e3421c87e910ae265c4af898f12a61ecc3be89b90112164c2c3852900520074011802704da049c34e820d0d02122440886df0db63cf43f787f10b5a4d54ac5485780520074011802704b6049c106478d95b22b6c55c843915a22b3433e9423132e257c3c68255145a20aea2486428f1b2b4429886db0d465152162c64d157220d456d85330a620b14242847315222a943e8903a858b2b4456c8ab9106a2b6c3d989ef29d626648278995118a097421c80890a6614c49cb8c5b0a0228b453d84cb154a4c3c81d83350f9a0b122fccb4115722b4456e84d115b2213421c882b0f1a27bc12e85f88f1b2b4456e80890b2614cc014801d0a62008c2c6802710ae2b340938633041a1b0c567825b0d4e1e347cd8a2d219209b46c6485788721344014801d0046009ca118c01131a2664106904f2736095451684e9230e2a92415cadd15b210e45a085930a6216344158857159a508c4c68e2111d60494548846d154a13a43648a2d13163c2c56748eb88d6164c2c38029003a008c013820d0d32120c2388a91154a1f2c7b44857805200740118027024e04b41068483152120ae2998029003a14c401180270c9a1f2466087af0ffe2a942368471152204bc106481f945a53b45674815829a137c4288815029a137c4294815902a053455c84df15a22b5c56c84392c3614cc014801d0a62008c0138e8d21921f1c3e58ad315224c244c789992092413c7e58a63051e2a9419a8a7b072e40bc7eb8483145a13a41064815829a2ae456b8ad90a6614bc1f283e70f3e2e1c5488aa5072e11b453d8fd5130a0a8c3948748829b053441c814d1086137225ac0890b0e007425a84b30a3a19e6059943689bb2b7456b84dd0bc714cc3b28fd315a9137656e8ad70ed229ea10dc21b011110961db9420829b02240a6821b876e19e20a6c4df084a16342c3883d0bca053453d85331faa086c26dc2ed0ea1086e0018d38829b2b6c2128ad90f6620f42728089029a3e2c4f794eb131a23a410d8527088e05460a88750843702242c98029003a008c013827304f228b410681ad04360b3c55241518a661044399414d95b6109456c87b3107a2b5c2c684df0b0e17942728ad108d614740a889ef29d6178c4c78a6312a605341c88f830dae204a0a8c4db15b6109456c883d15ae163426f85870bca1394568859302c218cc0a984dd159a1a5c03c8a4b0cfa2a441ca82e51ef23dfc6cc82b1088a015c0a844db95b6109456c883d15ae163426f85870bca022429984db15aa3f5453d864b04fe1374525839505ca111403594630cf350ac04444db884a137c41e858d0b0e179426d84dd0c95178e2358da11f322a4226ec0890792020c13f946289b71cac212883d0ea1109656d84df15a202242c9801d0046163456e85e3149610943618acf0d4e136c56a8ad910921ecc1e687e5131a42343b984dd29ee47cc53d8a2d09922a94139890520722fcc0628527011e126c14f44db884a2b745688acf0d4e2b6c3f68ad9087a49ac3f48a7b131a136cb27442595b62b743f68ad1084a2b5456c843d24d61fa453d898d09b6423441583c50d4653b4516442595b62b74568808900520074011802715b221243d983cd0fca26344c7908d12a61dcc1e28a7b145a34f413994ed2072149c351846b23e61094552849d0419178e56d8add09be2b4417f84470bc62b5c5a092c115b21ecc33c881f131a42343b983c514f62054516481fa61253ac54889ef02a601e233ccad90f662b3c30080890ee6137453d930f1459178e26f877d1091137e26f85e315b219e456e881f087210fc2198ab913de2a44422863d00f22b6c5668153029e2b3c4a38a2c903f2b6456b8add0112207c55c83c9050a21142238adb0f661fb43f3898f12a61da453d84e10a4e11ac407481f95b22b5c56e84f310961fa44c6899911d2413c40f846b10ae2a941f387ff135a23ac54849ad90ae2a9456e848114c60cd453d91950ee62b52475c5330a62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27f482488fb0771115e2658b410a6614bc29887cd0f5e4b1415189b1209223ec1dc812713f90eb60ee82b3287a06a421c87e7058a07741598b4103521f7c299852f0a62263c4cc9049209e0eb43e6903b0f5e4b1415189b109be2a521d6c999209e263c4a9899512ce06a421c82c50bf60774159943d029a053c04484570992386454b880f0f1e1fcc38e8a8d075a492c52e838f14ea4c3c2028a2689bf2a3426583b9024e27aa1d6c801094a0cd42348a75075a289a264c953209206d40448af9152a3f2c53380a5101e1fcc3f88aab0c0e129474785590c11115e4a98812875b095462d42c583ba0acca1e814d035220d42998531075a14dc16287d3271e115c67d903b0cfa1fa44cf83dc858b053c0d481dd05660eb404482c5134a235c4c8847127424c244fe8275071602243a1878314ae0e6453780a5286d11c670d8a9c858b06a40ee82b3029e0eb4a1e8743058a2a54522867d07320e4ca8c8a5d14ea0cd454642c582aa2bf452b867d07320e4c4ba82c514dd0eb6a1e8ae7152610e47ca42b383ba05340d482b3075a04bc9c784c915ce10e43d987e7131a2664474904f08a60f7440084708993053422b87b708721f9c4c6898f133223a44a9904f08a63f741ee87eb08e312842349393080b09549cc43dd954e14dc55643b9a9d21e421d6c2b303ba06a41d68afd143a0ed45598457160a096c34084cb15ce1eeca8c812d134e27f482794e90a010eb60d488350566077421c87b30fce266482783b91c962d043ef85330a6240ec3d787eb07590ee621c814d025a0afc6048404857f284429b8a16856707740a681a9106a1f7c2c985870a621cd41e087eb105a2004159869d057e10e43d983ad18be0ee43f4898f12a63f744088681025a28421dcc7b30872009c2c981b10fd62bec5558a1515da132c2a687e7272a263412488e921260ee21d6c3ad155627d450a84cb180d0eb63d984390fd2263c4a988110d02282c4f284cb04ba4e5215fc0270b2606c457e8a1d1566096c34084cb075a27f4a7482be875b2c3450e80890a62317c579854d07723edc13686a914750ace0d487df078220040ee82b3024a2acc2658afd13fa53a412e82bf8a0223e44748c6685671f7c1e087eb041b10e43d982bf0fcd07760d48835029e1f7c58b8aff08721fa44c6899911d2413c0ee82b3075a2ad4265850104aa28f42788155153e0f043f5882d04190eb641a87df10020f040aa8a9e856720d41c587df0112165423582b3156a20041e08a9f0902120c5388a1f066a0294545836b0726336c52c42b388da44bc13b8a9e83bb05345a08835162e2bfc21c87e91332413c4c79049131a23a43ef85330a622c1c29b8ae903ba2a7c3e8903b0f5e2ad43f5882d105e0834238812f143d083626590910a02063c124825504ba28f494b89fe83bb20d47e58a7102aa0f7421c80890046163423584fb090611b450f8ab510020cd42348a8b147a034c1c98a590e7a2c3c6a989ff06ea09d475b41a9968205340d48ac907561e3489f41a9957e0534563814f100e1ecc1068ac10a6e4ec455d898f2092254c0d48aa303ba0eb426441a9958214dc55d87b3136e1df429985290a6240ec3e88a8f086651dc530833514f20acc94882b114920ea440788130e7a23343f78ac30eea06a2159ca8f0f6611ac247808914c22834052838b0565083655f87b3100e0e2c3ef80890a6614c43f2898f12a6137c400903b07821f345478abb086619f46098a0d102611ac24685f914c1053e5a0814d0b26161c2998531029e2afc563820d0e6a2b0c3c68ac90f661f944c7895309be40ec3e68abb0d2e19f43a1878514923de42ad81708bf30294a0644df95921ecc55181dd099209dc89744c98fe63f74a8c8abb0d0204bc506420d829e05345638ac10a6e2aec9d8898f12a6132455f8b410a6e2aec1d593b1132e257c4c7895320922b243ef8089151e0774106843328ee13ac9148a61078e137a264cb4107562b2456387b5157e14cc29887d120762a8c7358a61075a54640648681096e28321d6c12f20c508365a083ab15922afc2c9858d151e077440084eb24520834235848f22b228340d18a2b0d8a094c31989ec841b10cca3b8a61019212944098681141907765478aa322861fcc979414f829a14cc2988835029e2bf457f84390f66077457c87e70a6e263c4cc8adf2092413ca508aab20761f4454a848528ee36dc1d68a6683bb2bf441a8aff0f6610e43ef87e7131e2664824904f29422aac40083c1152a1214a7f414f829a20d410682490fbe0224299825504ba17e451d89fd09e251240a78af309921cd4586854d0f0a1e0c00194371eee08f40ee86d71ef113262fc820d04ba27f412d8a1d024e13222fcc20d04ba095412d814d168220d412487df011214cc29884390fd226544cc88c5209e17e436c881509e2215c41687af0fa21f343c28783000650dc082806b011200a400e864b031a020c17082db06263d2c50180a52495215e27887850f06000c122882b829e192a40ac439106a164c2c68a3d0d8a52849148a288db3512431989e68bf3053421c87e91332413c4cb895f131e254c4c68971041a095441a853109921cd42fc87cf0c8651244c58a3d145e28dc51386a30cfa121436c84ff1fba1564204878f0e6117e65a087df0a6614c43d7882d28a913260a68835041a) (q (ReplayFast.packedGroup 6 0x9441608a1d14762a2435d8bf2875b03640a7883f02da0b94044838b072e0e7c1ce831314de2a2452b82ed05960ed44fe83ad20964e821dac08329a90eb62fd846b13fa236451d94490c910c4e235815485cb11ac0aa8b1685830e5c6db416d816e053406c814f107e14cc298816d05822c5458b8ac908660554984846d090626344cc8ab5143e3884827880120760cd423487cd151628f45748397099a141412889ff05ca101c31b8af485cb1a8c91442c1907e0fb41608ac7090a1c041a58715011200740138f970ab2157c72682e515ce0b4c31e91111d1d0b9600e80270bf641b2160c7bf07da0224011858d02aa12142479143141a200419a846904f602940698a790e02040c07f838b077e01ac46e937e82db03640a7883f02da0324159c3ed091a506a14bc15501b106a67ea834283470ecc1a1416d959229c424080c8829f036405b814d0b0e16342f28853029e2c5458b8aff0b961ee42199309131e265c824889703522bfc27280890b2a00a47cb816d14e2440c24588012746287c0d18343147a406421889fe82db0fb4044801d004e0f0c7c5813102a302241e18f8b003a008c172414f816e214c272858d0b0e179406c8089003a008c0a78afd08664c244c7904902a205b41e18f8b29fe123c50a93c7058105b6533848d01910546984898f209210cc3df81a8829f03643df80b7052e2c4c21987e9131e41240d480b7052e2c4c06c84330fd2265c44b885307da053c0a888ef019105460a6855f016e139404483c31f1627ec0b68a3904e6149c1de8150852f02dc42984e50b1a161c2f280d9029a022400e80230b960a5c1598f97091e11e42468a1d156629bc13c80a510020cd41e183bd020e11a4595808e8567172c42985930b0e146c28e82b309621a7450e86811f623d042ad82591cba060c4fe42b38112161c00e8c43286d0a5e06c87bf029a4c244c790490866172c4cb8897029e06a623583f0829f02dc42984e50b1a161c2f280d9011200740118f97091e11e4246814f07863e2c0d482e5141506a6299853120761f34326414f811216540149103140a200423483431446406421889e881b302dc0a685870a6614c42c6814f0352139441f85e501b22a6ca1e8a95153a172c3f28995131e265c4bd895312be0a5c7cb82b314ba11f43c08a8d069a40ec3928f628567022400e802307863e2c4f582b314120b9613c82c1814a0ef4047810685671a0412c86de852f0a5c258849b14122a3434082c0852f147428d846b0112161c00e94370166203c24e87f3151903662c680b70b0e06a441f85e50fbe022400e83c1105a036422087cf08060b340ee9183214a108c03c864a8353053c05b87df029a06a414b8a8f07822004551831303ba44bc15942978352053c1728a9d029e06a414b82e5816e0b94189c2c526190b963ef83c1100202dc0a681dd0566121c2398a5e858b10442219182852f053c21c87b30fce26544bd81a9016e053404485330a622a6c16280c90912450c504903b066a1c9453a8fcd072e2914172829708890b1652e8487019106a60a782c5151e02dc54d814d153a50f421c87e71332413c4c78953132a25ec4c6897108d614cc29881a90e722a64189878f0fe62a3481d87cd1526204c3418a09094a29741ce84ff0f0210242ac8730862711ac10641a9953a2a6c2998a450ea20e7c7ea81a914e90b1623580b7029a0774159c5331faa46541598ac516262a1c52a839303510ace3ef83c1232a14cc7ea8801056629e45448a771486531c5ac42b3a32a0acc1cb839514910ace29987df07821ccc170919510020acc5638a4916b211144ca855f12f61e02159c1a91566295c21a8eb311fa23fc461897b06260a5e2af878083531ecc21c901b0fcd053e05b8533162a2c5c54f814f159210e40d4846b03ba3f548ca8a8b14b20e5c6db90612a1106a60d481dd8f9e14cc33182cd0ea106a63ef83c110022ad4299873308224c3489780c8829f1f7c1e08801156a1f3c05b8b15162e14cc220814f08d6100c98682a3059a29c452c875108f60e6c7ea8a1f151604bca278ae8829f02dc58a814d0112161c00e858d107e2bfc2f285cb1f2e036628d851d095612b433c40b7907a20ec0d481dd0566121423980b7153a0ed455940b7829a07740d482b3090a11cc24482c5090e053c27d84f509f211ac3be829729862974238880109d60b3c2348335131a063c5138a75114e0e4c05b8b3d01b220ca14bc7b3075a1f9c4c68e21025e0a5a1d6c7df0a5e0f0440092c505a2297a14bc7b3029a14c49c783dd100211a49c983ad0a6e19f414b95170d46262c57743ad8112299419a8a7d072629341648fcc858b1f7c29985311412282c400903b07821f4415f42b383ba05340d482b3287a0b141d6843907723e5454a43b9835205340ee82b3058a0eb421c943d0efa14a43f4898d131e265c4b8895312be0ee44da8a0904b61a049ca8c5b0dbe204420485590b921e3c3f787f10e6223821dcc14d0352077415982c5075a10e43f4898f209250f41f843ad8b26161c41a869d15fa287454e825b0d0210b44818c090a0228ec266944915122bcc9358b0d0a9a131c7c942c583ba0acc0d487df0a6614c416283ad15fa2a7422b8ab320761f3458283b90352022426784cd14762a24935930f0e9d115e2658457160a0ee621681272a1a) (ReplayFast.packedGroup 6 0xebc39982e12d0a14c41c58b870f5e1ffc1518277057e0662147ca57148e29245bc8a44833306645238a49051e29120ccc0af158e2aeca278a78815f10d418788c311fa06644b480ae87bb161c2c6898107b90fc65268abb072629f21eec0ad07a6214405b8533078a1f1c297872905961a5414043d3816e14cc1e287c70a5e1ca41658277057e161c2c688450bca460c04483c308221074293815108a90f1615f80ad01121654014884b10920a141e28c7507790f1604482bf015a212c42483c32306104420e904c858314ccb1d90fa857f02dc05682bf1096212416083c509620224142851b0a16368495243c59096146c2358089078a1c9495990f1169a17a21e2c5330cc60a8c1668739078a261458c8b130eca2c321e2caa115361d9454c42c1815a0afc424884b016e14cc00e968505821e7c1e296890cc50f1625883e525490b0605682bf1096146c285884901120a1405b85950b2614cc29882c10962368424d88050f5e1f341dcc01d004e04e2160c0ad057e212c05b8533003a009c160861f0cc61f3482e849d02710c46044870128c50b0601180272782543a15fc0b70a6614bc3e38729057e0c8c1b18b832ca90afe05682c110a202dc3e385330a5e1ca42c3858d13021c1400180890b0e50dc08290f906d20ca415f42c18b0e1634422851b0bca12d2140c089003a008ca1b828122c10afe25d950e852f0dd401b927a816f02dc3c1858d016e161cac440b7816e02b40a680890b2a161c2998029003a14c401382970f920ee415f831110a22d043c282c122c234dc3d787ff02fe078409880b31bf61d3c935834886230c4414b43b9852e0f143f0874910820ee404443c5878a02dc14b87c9011216542998029003a14c401180270f5e1ffc864897d253e060caf592691f9a0d1a1e2cb4104f90ee63f087fd19810c46420827c860b1e1416042db932e050c44b816a857f0a5c421827c852f0a5c05680b70112164c2998029003a163415f8849109a0f3400183b9058201ac182863301061b0c3a78c5d0e66108c170807905b60f4c1e28311160a2bbc5838a51299e28d21e2ca9f153a2a545228a2729be0f144d4951086231f0c1888a5914ae293c510860107890c46217831087a72c645848aa1285a296a1e5c3cb1602537451f43cb879628cc3538a3087971aac3578aec860b02b414b82bf109a0ee41e980ad057e21340448849079a0a5c00183b90b2a00a48788f5506090ee628e80c8860b02b415f884d011221241e684470b0e007401394370a4e07b40598da102610afe18282be875b127405942bf816e18f415f42e594ae055452242bf815a02dc382884b0f0a0b04044943700060a5c1e9831d019213dc09780a507ba4a0c2604297815a02dc0a68089057e0b941d6884b07720f4c1e586cf0bf61bdc375897f00060a5c1f88fbf1db63e0c7da91ab1f810fc62ac8f7d1f723eec76a81c7125d0f76044859500524c2a1e9c01d0046023cb2582c087730b9431e80b6875b0b94182c84704f90b9605682bf1092022442683cd058211ac2ca802905ca40647aa8f8a85cb164c4248089109a0f3400e85310046163404784470a4e107c27186c926090b06a318088857f02b43828849109a14c438285930b1a02b404482730d9209fc325862d08460afc0448523079a14cc8b0873325161d3c1af8330857f022413c827f004e148c235801d00463f4493440b7816e1c1417240b7829a02b49d7827d05821e149df84d70112007401183050f06000ca1b8105016e44fc423938f276226344c7908d12a60f149c984e3057e11ac87d90670a4d0afe3f69070816f053429b87b30fda02242c98027087213443f3898d131e26648468953209e49f4a3f86a314ca029415f8489181214049c98257047e02dc6b881b0860b09f43c180ad0582135c0a693bf0f6609f49d787850fca000c0448105131a23a418280232bd10c1639e831d16061dcc54183891a72139c89f845307b90b0613e884105820b96056853128aa02242c9858d220a1b22160c4d7029a09f4421913f087221049c780ad275e164c298858d0c9a190c4c586a30d920a5c12d82bf024a13a41e98b9107b90a5e79f85590f063d1213ec81d0ea502de13e89f0815b02b405b881d015a02dc3a9415d82ba156c2ac8e5e82bb396c2af8fb4829f4a743a940d98a6614c418240ad816e0364056814f10722b120a7c0d90f1a0f9c05b80ad15621f7c3fd83c11536053c2368296815b02dc0a780d90f1a2e1c3ef87fb07821f1c2c385330a5e16340ae839f073a20dc2f28075058229740568a44858305346f5855b1a760a5c658846b22e90a5e3e385330a5e2614151872882bb05740a680b701b21e342c3858d106e179455f85cb1bd6156c69d87c702db14cc29780232bd61ca20aec83901b1053e06c878d170e02dc58987c70a6614bc41c8ac7073e0e7452b80ad14dd036605b80890b2614cc29880d907da053c41f816d08d60b9414b8b13158e2c5c573842d0f9a40ec55984c304f618f44fe86eb126a2364160955514760574544429782da11ac14b42e582da11ac06c814f107e31b405b80d902da1f14235842d05ca3e5458942e581b2053c0b682e508d60eb40aa842d0f8a11ac1dc89fd212a022416084ff1512133c51d86bb12090ee621687c507da02249d0904911b63ba469288fb0d06))) (q (ReplayFast.packedGroup 6 0x55b413c821b14b20abc1e184b1014a18740e5945320be4454184882d1d1239fc3c042af816e29640448a71055e0e3421783b71515086e04480b7050a2bfc04280ad0c7e27fc3188af5028606a450f8279079210ba0d4c43f04b2305a042c21b010a139421980bb8112007401380bb035110ce10d808509ca02242ca8029003a009c13f8f8b0866110495081388883022413f821b0b2a02142728f8b086600a49554433803a009c6d084b1027110be04485870b1a260421943058c8e5694a7642c7858e2ba450f867f15fd0b1e4018e87142102160428285811202b42ef8285085d06a600e8027026e06a48944085815a02dc04482c70882021413f830510911106044801d004e02ec04480b7058e21241e684328827104c46742818b0e007414042c7816e02242f088488353007401390d2817709e409940b7816e15bc05640b7816e06a42208851017616540148671017602242ca8029058e0eb418280a5039e1c42220c0bb011209e4056842f843610ca212ce331cc638e49278e2a817702dc0d480890b2a00a42178851084a02ec0568089086715d4a31442f81760b1c18241cb881a2e1c1c585268177009c05680bb0c7200743188132817702b404481cb01d2035c05b81a90aae10bc22083cb0b5a07dc13684330efa1744323892b125217ec4848fe9277651ec00080bb1c55110621780b70b2606a42c686c3015a02240e580e901de155c220877d011203a47328fbb088b00cc2d58987277624b42fd909727220584ab24441816e164c0d4858d0d863e2473280b70b2606a42c686c31f7602b42ab8077286910ce4a78088885f072c2c3801d01660d8404481a9016e164c2c686c31f820f2c136842f0396161c00e80d7004e4e443e48f6925b2429c98a442f803a009c2be4403a68a391c7bd93ed1d810eb61d680888397072c05683c7811215d41d6c78522c1072e05b81a9075a149442840b7804e02dc21780ac816f0f1c0e5808904f602942018415016e0362201c089078e072c05284b904f637ec3e5801d08064c348d79436886339e402e8e9c8397072c0568027085f190400e842d8c7604ca0e5c3c70f961a4c25d85950052072a1e3c0ad0c820074013863b026d0ee61e39380875b02b41d680888623282450d8a1d1406357c503930920b231820d4c3b9003a0c443ef87fb01b200a405681a90e8a0b7404480870b0e10b400180c922c2041492e80b3039e4a2c49e83d6885b02242ca802903450f5e23a8aa307ae2a321dcc0ad0352022404383110fbe14cc29883b907162e1c86443b98112161c00e800322c204140f380b2875b15d48b041a986221f7c3fd80d92a1e102441a85950a6600a40d4874a862302242ca80290046163418883ad014a0b1c8b083af06920b3c27480d3039a03fa1d6c3110fbe1fec06c83ad0f920ee21eec5310c8e0a2c0ad95a50c590eb641b87df0ff6036405685930b0e007401388250d320c9e31f813086231f7c05685330a6243245c3838b00060e2c04485751ac10b1e2ba80ac8583108c12342bf8b26163441686c285671654014924285572c54564839f14b102de044859500521ffca1b83af069102be0578ac905662a3a057c0af153e120453840af890e506a056c0890b0e007401180b7015e1e143a18783055609dc056808f0582049433c40ad816e02bc3c280ad055609dc3c188410112161c00e916101660494097864c855702bc05b8785015a1f1c3c1874310160224014801d05aa0aac1609161014a0afa160c0af016e1d0c81f42bf88aa0aae05780b70f0a02b43e3874310161e0c0448efd286d02b62c3858d130202b2140c49b075905365648ac714922a3c53082ab05662612056c089015a05341409463057e008c94f4281811200740138705109a09fc13c8130829b0afc05b80ad029a008c013861f05020b1c94f8d36850302dc30f82770f9e0afc0578b41015a02240118281109a1e8424c84411f16149c7e8928b22c10a060448587003a008c382828128c602cc092808e857f02bc3a180b6850740641a140af815a022400e8023057e0a0c1938751015e212c42482850582023c18843c5940628341cf8a1a815f02bc0148595064e5a1405b87c70a6614c400e83c52d1231a21e2c3270a5e55e2193c3dd065e02240418283057e02dc0568531064e21241e283d30dd61f3420f88f4864f0c9c05b84098a6614bc86843dd864e02dc14182bf015a0224299852f24ba43441e9c84b1092111c8264327850602bc15f80b7015a1c941948327078a0f4c428870506210f4e04485870b1a21142f2800322c24a2c08243c58112212c424904d082e1e82141c0af016e02b429983c50ea20f4c05b83dd05060e2c29980ad078a187c15187510112008c01383b70e660b842048dc916321da45444409887a55f4a9d43dd815a02dc1e280af14b61d4452a808907ba0edc3b48a4287bb14cc1e9cfd307a10f1604485330a5e0f2442587c7051f0c8c3944283815e02b404485950a5e00a400e82ff05aa55e4a22884a815f02dc38a80ad029a0224299852f0a62008c1a583c5100e1f1c13b872905460b2cb42875107a6214436783dd07160ebc1b28b870f5e1ccc40b87ff05c21c1420485fb254a0b4c380929f036a387473b8283051e01b4057868c881302dc1e287c70a6614bc05683d307ba1ca416587510112) (q (ReplayFast.packedGroup 6 0x14bc7d6416d810a14bc7d185870b1a05b431e85e5010a14bc0e582851a7e40fc13442858ea61f343a885870b1a18f42f2863302be14cc88a82bf23063f4c20e922d0306022413f8633222a0afc014853100461634093828501a6407c13742858112041497380fe8397161c2c6816d0c7a17940448083010a14bc72c855d1f5105b62c3858d03961794042852f1f5205b4042852f0aba3962134c0850a5e34bc6eb416d84fa18740b641cb8396021429787011f51072e042852f0e021c1437b86eb0c5e15740e58e551cae38d41348e2700ba39043bf8af1162627ec312827b887e41a43f442698a52088e02d821b9eae08361038d1a8397021429787010e0a34fc0af861d222a18bc011929f232a15740e5820d15e627cc21f87e9132e225c0b5813d028228c4044930f14fe1da457b882f253908362ae854d161a27e421f82db0fd1057e042852f00461f8c3f08dd5016e057c66087011bb21574698929f065a36bc3bf81cba6fa2bc20afc52f016e02146ea85870b1a18f40c185e5023b34c42ae8dd8816f2b5c3f087df15aa1d9456e40ad810a14bc91e40858112072c042808701590216056811d016e021442981cb0aae02dc08e80850112007401386410bbe212c919821b0dd61bdc0af83bf12fe48a41428133019207b407f8f0d1f6a3cfc7dc8e5b26de3a820e5c11d03961d2c39580ad016e021442986cf0aae02241118269041a09b402d857502be3c34715420d815a047410685751cbd09b62d58939268e154a134c0ad0aea396a111c533023a02dc042884b03961d2c7ea872b015a214c32086cf0aae0834044801d004e00cc10d86eb02be0f441a582231f6a3eec2d6909f026602947504223823a02dc0428853015a0834375821b0066190436785570112007401381e71f8216cc0999475036a029448a920f1d49079e2d580770b9d04760568785023a057e382842e823b02dc0428089015a1784111897f02be1e1400185570efa2134914842f0aea0eb40f385d1125a425c13d80b70b26161c34b808902c209d4163811d1da61364714411d9cc600cc08e41e7810a02dc42685930b0e1a5c056855703ce0b1c1ee82691dad079e04480a503ce0a147cb4269816e164c2c386970112009c0b08275058e06c47de8e5d1e2200cc1089366844702dc04280ad04461bac426882d0f0a02242f08595005210bc2ba83ad014a073c0f392128447057c3c280ad085e02dc056808501121bcc426822304da0c12111c5930b1a1b1431c828a82bf02dc0428785011202b42f080031682164c2c3801d0b1a18fc217863b0c6215d442683ad0fbe09ec362882d044609a488a80b30fa20d849c5815f019109ee04485950b2600a40139229068e0d2405284ef07120a2c0d882c08397072c3a080ac8397072c10dc0b7010a2d9c05641cb8b0e16344c081ca841b02dc0428089015a177c42941cb816e0214a7985330a6202b43a2873710a6212c32086351a3a072c3e783c120761fac41682af056208345638a57162627f45798ab3161a10d40a183df1d66132c1739028841b02b43a280850436292452384730419086e3d982d1069625fc05686410d9e1cdc2ab87150112164c00e80272a22263c4a9880d101e19d49bb846b29fa04cc052827b2b6a31ec10d8431018a0e2c2e78a851256514448491ec8563347405b808515922ba44ff8a59162e2bd45878ab508721edca75814305ce0f7c98e42af8a6602dc042884b0a62072c3e782b2850b021405b912f15462ad42438a5e839702dc056808510a6190400e8027026d057e04280b720f504c602d94b4810b021409880ad0112178431f87470aae20f41e68b410efa0a1427985930b0e00a400e80230b1a009c39d800303960abc059834b0c6215d421786c304e61444291851d0796057c158842905fa0db42018fc0856304c405680850c620a1441e8089079a10bc13983cb0b26163436185750bc2155c3be8d431c0211146fb42af8262022405685e1078d072e0448131079a02b413c842e82630a1404280b70112165401480ad109213940988279025e0abc0e59445085d0abe04280ad011204c4097827903520f0c052821b8112161c2c6898122dd06a63e6853300520074331874505a904c60428285015a18fc05b88490b2a14cc014801d0a62009c0d487cd207604c4248821b261a0d1a10dc53307f6198a0d4c593050a02dc2c3869d010a02b431f86310352212410d851d0a3610ba10dc4e50112032410d8a13143a27943d994eb132e225c15782cf27a2282c1e1847914123684124948a855f139404485930a6614c401381b1035a40ec13987d1141212345028335077a0c4210dc0c90112164c2998531004e123c10d81b1035a40ec13987d1152a1a044f582591e8d086e064847f0112164c2c682cf169e2aa455582730d021b1451486a91f85072e0448279003a0f0c25880a5077a45020d4c0b7162e02dc1428aff010a02b40d487470c7e29644ff8741160e2fbc4c789972092225c0e5812f143e18c412c948b15e9072e05b8a59160e1ed421e8a9f05620fca0d4c0ad010a02dc31f89ff087e1fa430b80b7010a02b431f89ff0c622bd41428aff132a265c44b81a9153e04bc50f8259291506a64bd88c5016e02b4042863115ea18fc4ff8143087e0a1442484e50fbe2c542ab8aff0bf602243dc81a9143e) (ReplayFast.packedGroup 6 0x3eac7678e5723d203ac1058f7282df02b41578085016e1bac38286f700f218842c694ed004602ec069812f0c6e01b408e8995123605440af898d0fae14c4316813d011214bc0b78ddb1caa3b348f4820701d6279c5128f71087e0dbc1b888de82df02b41578085016e1bac38286f700f21884097863700da04744ca891b0b1a53b401180bb01a605440af85610a5e04c4768415f810a14bc7cf855d1f423cc4a178ec882a302142978fa51e663e9c2b1942f1d9502ee0568085055e14bc05d8fa9010a14bc2ae8fa2823b197c3f4843f13e102ee09780ad055e021405b870500f218dc29886eb0c5a04f403680bb01120ecc0a394ed0dee14bc0a889fb13e2279c3db865f131e254c0af89ed049a27940b78199014a07544f4839d023a0354938419981120ecc2c981072b6a066419a89e88333021429780231fa23a0a0b7c027003a04dc2ca802918ee31ba0afc845107e104c4ff8a0108d61fb44074151816e01e429886eb0c5a04f413d806c828f02142978f311e66051c2ae8ae513f637d4a8540bb8a6202dc37580790c5a108c8c1406d8a6202dc37580790c5a108ca768637055e1c140978a3b00da460c4fe8b13083e02241d9814704a202ec5634147810a14bc799877f1e3d01b605b80790c6e27f437594ed14762c4c544806d04a22b1c41f8769163101b605682af010a02dc38286eb00f253b451d863713fa163401180d300da051c097852f1e6e3ac48f4821126223baa0a3c085011214bc08283c9158e094479895dd1e6501b605b80ad00f218dc4fe80850dd653b451d87050a5e0074011808f14ae01b471a8e57040e389a03cc0b7010a01e441f8837025e192415786f70e0a1bac05680890b2a00a4011858d04d2482c0a3815102be1d4c0b78199014a03fc06992e504e1066638280890b2614cc29880230b1a009c1ad80ff01a609c40d8903b0f9e4a920b7c089020e047405282ab07e21a0c1e2415f8112164c011858d004e0efc0838105014a034c1389229036105460a38079025e192404485331faa05bc1d787510e920b2c1da4147815a0abc05b808504d201e441f8837025e192404485330a5e14c49598fd502de1d443a481dd08960ecc057833117ea1c9481d84c0823b02142978e411ede15747b64079825e19240c18079025e1924157815f016e02b4299853104fa047486487c7023a021420481850a5e211437b87050dd616542c98029004e2fd47b48147254a06c49868710828f0a8c0ba81850112008c2c6812507ae054416580a5120a03fc08381f50716051c1708198823b0214297811d1ba90546044859307ae0294ada4079825e192415780b70e0a1bac044884b04d205441e48107020a022400e80230b1a009c0ba8079027242ac13f826f2032034a0a8c2af04d204bc324884b016e1c142ca853300520074013875123063f4c211841d00f204e413f8151068509fe044851b03da041a134c12f2bfd072e0e2920282db00d494640b7810a04bc2c98587190216342f2815f016e4afc05680890a5e14c401186430c9a214c424898b02a6112413f807910621b04416842902da482c163816f01a603fc0ea81ed014a4e8c88b8bf482df14cc7ea84da82db04bc2c3858d0bca32040af80b7109214c4321898b1062193442986c1011214cc041841b0b1a022413f84490b2a00a40b6851b16560a041a4416d8112165401494210a4d057e056812f010a14bc13488f11a7d02de0978531016e44543e386430c9a262c0a988270b26163442886c90892138c59f40b78a6214cc86487990ff604bc044852f003a14c401186430c9a21444c581530d9a112413f80792032138c29383c907860c54aa740ad825e161c298858d159a02dc0af8ad90f6e05bc2f280ad222a190c0b6898b1d1a1ffc3518add17262a920b7cad702be0abc056816f1d1a0aca0b7c12f159a2b643db80850fca26544b386f70dd60abc4dc852f0a5205bc569871b1f463ea47d78fad0e1616ac32886a482df2b6c0af80b7055e02b488a87eb025e2b3456c87b7010a1f944c789530dee1c1437586cf0a6614bc394816f14c63e8c7d48faf1f5a3ce440785ab2a8e1a0c2468487125224cc5488ab9122622d40ee883f04ce098c3958add087e24fc2a7416f854604bc5668ad90f6e0b449d28a9082db2b440978acd0b26161c56d92bf0cfa072a0afcad90f621f944c78e7b132a259c3d8812f159a021400e80270c0a1e4c2f88acf02da2b6c0b78ad10c6e04dc3e7815e82db1ec404287c702bf1c6c569412f8c3a05b415780ad02be4454142863d15b227bc15f843f0a6614c43fd883f20762b6c55c8aa50f66132c23987e7180e263c5079049025e53fc54842bf82da1372159cadd0ed2178c53d428582be05b415780ad222a02142978ad105660eac3ff8add154a0a1415f8fa70d4e1aac40f42bf8d460afc8f98633135e2b644f7899105a90a160b6815f055e02b488a82b30ffe2a941d58add15a20a1436891f3135e264416082bf0c662b644f782d5887e1fa2160c0850a5e3eba159c16d15a2057c15780ad222a0a1404280890a5e2b6c3408a0f05620acc36b86d11e6e09e491942b382be05b415780ad222a0ac4297828515a22b6c3408a0f025e02140448fa70da63ccc13c81cd03c62ae442782cf29863e5a158c82d10910abe2c3858d2b110a1630b81cb810a)))) (q (q (ReplayFast.packedGroup 6 0x425c03881431fd234ac3ed90811b1e3adc0b48fef263604a444941a3834609c40268f1c83473ce40d182711e7e15742e380b900a63a020d1cf3900663cfc13881a30efa3c7402283650aba171c05c8eb704de0a0619182d928d61d2a0d1cf1d06463ce42ae85ab0066068a13fc5ab0aba36cc9dd958b1a5652bc38487c1125a0b9c84b88c10876136213ed463202d09de32c92ba84e33cfc13882771e4e311c740427784ee3c9a13dc89702d109de02b85ab0aba171c7408f1d055200bc92995a721c60bfc1ca877d10e63fa4a0a959b1d6e000c79c42719e7e4c7c1388f2700622e12138cf2704e200cc79c42718efe15742e394af130e0bfc495892912123fa413881f30e2a14f479c42719e32000c7e38eae84df1c54134c53d048b102c48341dd806616ac2ae958b295e36cc9dd8d2b125224b43e087091226425c38e93bd09b225bc0a1843b247d048e2d5855d2b1636cc9dd8d2b125224b43e087091226425c38e959f09b225940a1812283634d34aa341a986f60ecc1dd9182827b193409e864a834748946d9419981723cfa0b8c0df1c6d05be00e81131b35057e0e6951c82a30f841f18854829b08442dd81bf2519051e5f594168127024c12a8251049a2e9a09ec7cd221104be1b09014823b00cc2a040d9803a044c02181ad1ba209148db8158815f016c2db92b5000a4a3a056d3572805022622182cd29f9021e87a8102810b007417a82fb005501b62ae8f2e805341040c691d30205009eab8834880470d2424f8342803b01b40438023010a1654299852f00520074298802701121d1439f8a6b1bc6379c05780d88113009c0438023015a1cdc52980230e6e2c2c535839b0aae021404485950a5e00a47d18f750b6a3c34768805b0d42246444491f0815b009c299874b1fa64aca052c4b30a4d009e635834b010e0214044852f004e02b408e8fa31cb2558c48a887521c6029474d40ad810e0d2c042852f025e3a5408e80ac825f009c04480a5814a051a056c0850a5e394c042852f1f3a008c2ab90e310e6244ca5c4027810a14bc7d4852f010a3e8c1f2834b010e008c2ab8089003a009c2ba8e592ac6015c48a891910ea21c48718e9b014a04bc038816106be3d7405687cb1bd23a342168850825f14bc042834b122a21d48718e9b006204f2056c52f010a3e8c01185751cb2015c1a585570112007401388a900623dd404f807107863a6c0b08b672625021e0118557010a0224297872b029a029c7d18c6b1f5202b413b874b010e0efc1648e591eea3d7402b88a9212e55ea056c0ad02a229c453787b3010a14bc0a68fa902be29a4384812f0e35057e042852f014e29b4011861f0e8a0a8c52082e72a221dfca134151829a0f943e58e8d015a1cac042852f014e054413b8dfb0e950546536876514e5053604280890b2a14cc29780290a62051c0a68de31bce054486480a5219905360a38089029a02940a8c023010a14bc74d92310e5614bc04280a7015a051c0da81510e9637847d187db0046155c04485870a6600742c6802700ae00bc8038877212e01c40b081370f9a1ca415185b5133a3b447868f75237626047d441518a5e02147d180230aae022417f80871cb2015c0179099200d0536056808514de297453887b9261205544ca846b2836259c0a688d514d1053601180890b2a00a400e802703520a0c09b4147804600740138327027104f61af8f5c825f2494afd411d8aea008a056c72b015a047406cc34b010a14bc0538de31bce1d2c0978f5d01b203240118089010e16540148343068e17a417683b308be0cc488a844316ce1f4a097c52f010a02246f380a7069616542998029003a14c416e832306860d1c273812f07a6100481d412f987e0ff208ec0ad06961cac04285950a6614bc014801d0a6201b43a58de31bce02be86480c901b23d7405782dc81b30d2c04280890b2a14bc014834d03463dd2057d19301b102b608e834b015a02bc17f8029293e032208ec0ad023a0214044852f08d604f4589839b025e48447ba83b70ece2a22097c34b023a11ac09e8b13015a0bfc097878d0eca2c6209ec34b015a0bfc057950f05460b9c21e957d069604740118557010a14bc187838d071645441cd915f150e2b1494584e1225102be1a5811d015a008c04280890b2a14cc297802908121ca430f81a90f6204f40578343076e051c1a68f5c828f02142978f74827b05340a3813c829b021429794471539051e1cd82ff0696008c2ab8085011214bc82b843d2a2205c454f8a93132a263c4cc897b12a6413c7d18f5d01923dd43c58edd1026015c156851b1e1a0534768915311b23164283413d9626415c54d412f8a6614bc00e879f2d121ca2056c11d00461d1409780ad0c3e0b92056c12f019202142978de7069602b4a87412f94aa04f452c85330a62123423e8a45148e1f3c81d812e827b0d2c011801d0e8210243a2968914aa1e34097c76514b504763a0802281771bdc65840b78dd632c2056cc3f078101e62ae8e1c8047008c036c0852585008e04280890a5e14c4011858d025e02b405b82af0dd61c1437b80790c4218dc31694ed027a01b408e8995123602ec069815102be05bc71a91e901d6051a0b7c0ad055e021405b86eb0e0a1bdc03c8621025e18dc036811d132a246c2c694ed004602ec069815102be1584044852f02de) (q (ReplayFast.packedGroup 6 0x3dd21d5c0ff0efe16ac132893121760eac2ba83ad1da2029c06a913516d60bfc1b0948301910eb62d58265126622d449890bb125643f436b806b0a5a171c2ac8493078e00e48518d651ad217ec2fe818326223ab40dd8657071a1a243ca8899075a03241b081ed18210eb69ba8def2c2e0c1a1d5c5c7005a0d2c1a680c903b60eac2c285750782156424983ad1d5a3b8411f81bb03da50fa1e0c03b1da2379c89c43ad8dae171c2ac84931d5a06ec0f683ac875700ec62142059d7a124c7ae41a9808e03fc0d4802d1eca4ccc10242aba3420322102c05b00763eb42ac80391f1e3f0c1028f8701d60cb4174892b12522424489853d0d421c5415542e9865a156470985ab0b9e1744367877d0aea5a44125c50f25c108161528fac8353011c07f803b005a171c7098edf01aa037c02f84931f0e3eb42d1856d224e371c60e91350116170c3a1863d0efe3f0c36a8b94808f03fc1d583c107a6081401680ff1cb2352c2d180470496082c724835b23b215a42a3875d08ce06a41a2424b816a2d1c212420580b615749a993591f1e07dc100931f1dda4dcc7ad420198c624a47f48fef1226558c17487db0aba16ac9de892d212e24ac87e93530402081402d8f8f012e1b5c296803127ea4a240a8830b04964ada1f2cef126e63d9a1f1cf0926e63eba1ebc7db0fba153a1e9c0ff07560f041e9931f1cb10f4e2e383d3075e0f5c98f83df81723b421ebd31f1ee90f4e98f8f5c87830eac98f8fac860f13ec18343ab8b5603fc2ac83c10dae4f0c495892912123fa448983ab016a025c02d8f8f18b23fbc02c86a1286207dc10282e90fb60f4c21293731cc90eae07f83c107560f5c2e383df07c302e471543dfa786156401c83c70e2a24b484b89291226015cab1849700e50f5e8408ebc878303fc1d583d707823d9203ed32f04a601f21e0c55900b63e3c1e089392b1600e4731840b10d2241cab2853b0a7a058c129871907bb4c6c4a08883122e4f2a1ebc5c7079702e476f43ab8ab216ac1d586d7278624ac49489091fd2244c1df83cb012e016c7c7924f18b23fbc02c86a1286207dc10282e90fb60f4c71e93731c590f4e296803322a651ec0a883cda552101a1e5c5c700063af21dfd3c31252244c7f4892b1212171c00185590b5614b41e380390e2e14ec1df809700b63e3c02c86a1286205443ed8ff50caa58621dfce2b075e3b0a1d5c5c700060eac1df43c1878a398a1d5c559079616ac1d5958b12720b941e08039283a0c247c343c184a60f0426c43cb8b8e000c76f43c980324cda1e3c559278600e46c543c5806615642d5892b125224b44848913212e51ec29e93bd2aca1c64b3143c1881621a21dfcf51054a3ae21dec39519910ede97f92fd0c4257421d9c657071a481434487590f7a17c434f43af98c64d3403643ad8dd631421d5c55900b63e3c01c85ab125624a44848fe9122614f429d805928621c644a043a38ab2015c8a9956300e6059438482e70efe23021c6c09926810b963bf8e448593058498840ff81fe3cfa160c32d0581068eaf481718b86017c01685c705fe0cbc18e83a325c60db404380cc81ff05c40d180ff0ada0cb43c282c082b30cb41dd837b1dfd04a62b5818323f6430a07fcf2705920b942e38129020603fc71c8beb1d6e12bc17f94bc803b00740ac4379803a23220abc01d02ad0dde00e8b3686e300749c3436f803a306a193c01d25950c5600e90bc8623007433542c3803a0b0a182c01d0b31046e00e811a8057007401542fd803a15b40208329011e1c9ca478299283d0b96164817101fe38e4af68f270b563c743bf949910ea24ac2e986cf26f50b862b6872706520b84691948f025a50e2170c56d0b050b7622c838706890b6e19495ed020652f216ac36d293905c679c82c905aa156407f85c702e2014a16ac5c700063c9c75b82a909a50b4614e9182859304a474042c7865a15d4160c5c5253d0afe3bf9042855f0cb415742b38efe2d5a137c96b247504a6137812918ae068a157cff9011a024485492b084df09bc0d14129825203ac0d142ad8d9e32c2152c77f05490aae39595f4854b55ccac5428580760754089818312fa49a2094c1290b8e0414137d3331e4e16bc0948f3f1e7209bc75b4283a5be0d1a138d201238d09be7e39357211d04a609480ff04de51a471c426f8b8e068c2498f38834703fc71c412981fe035471c40ff84de04a40d1827101fe3cfa0c8c9151aa2246207fce810062015c2ae806b0b8e02e407f8eb7213621d487191b91a3e0d2c06481910efa102c434851b2cf601ca0c8c0950062015c2968987295e24a449982a51fd2217498d810903224ecc775426f8252068c1388f3f1d023d1c6c78d930aba171c05c8eb72136052c43a954723723d2484583cf0a8504a60948ff704e1086600a872b122a558a0b4c6a92779052e04b80310b561574296892b12523fa4489840b1fde4c6cab193bd295e0ddc3b7837902960c2c47192e902d1079e04b85ab0a5a24ac494892d12123fa448990971fde558c2bc876f116d04a698f8f3f04e2068c094877d0062015c2d5855d0a5a171c7a38f3901723adc04b840b03ce21a448380730a7a14ec17f87150cee1d2c3959563122a246447188890ec63fba094c031295e0c0c185812882d3224432b8218825315742d589871252244c9de8057125a) (ReplayFast.packedGroup 6 0x864077c0ef23b9086602b855d0a5a3e1c7ba8dbd1b723b0c019809703ce562c3be840b10d2241cab2931900e651ec29e810905fe10ec2ff87150e96015410c421b8aba1dfca1a8929125a3fa484b8fc700da077476841f980063eb20a0c1f9008e050410d80ff1d4e399c105804d1d15086e02381f9028203fc01682a30a5a356c7538e671d36082c36b805b0ab23a2c10d924f1d520e8c73980491c46044c1ab8299298a57048c7802a828354dc0a082810a5a03fc1648faf04463b42164c5ab0a5a15649e189291fd2244c164809700b6493c62c8f8f1fde1a8478b81f70ede4bc49b842c9a78624cc45a892d212e24ac48485590dae3b841748e2b065230a40f995e31d861c540648539038e13ec89895e10bf6099c16492cc85d3156402b841300660e9a140c14101fe3f0c76f91a51f59050614082e901fe00b418381411da2082c2034141865230a42ac86d70282082c8fc924f2b9e3be20a0d3c3126622d44948913125624242ac86d70d4635946b48d6b1d8607ccaf187150e4a1c8406485390a7a071c27d91310002099c13692b9028220a439687af0fd63fd2183c6d71c5639648fc855903ee4dcc21242e9850201140168edf1f5a398c1528f8701d60ba480989290b163fa484e42818d460a8c07f855d00ae0a0436b83a307c63b42140c6a3008a0a8c07f8edf1f5a0a941d181231f0e01f43be83650e2a0a020fcc3b3008e07e41e6830687bb53ec74d436f80ca0dba1e6d537079a0f742e394fb2c1a39621eec0ff0dae16ac2e38c63125624a448983dd2ac5104e019959c87bb248c29694fb1f5e19441ee8f0908a20e321eec04503aa044c14c91df220200ac2c480c120450f36a9b85c707ba3eb217ec05f05f907e60fc83b39bba011a0fcc04703f20c1e20f8e9a83f3107c0fc41fd8b463eb20fcc0ff03f21b5ca9b8fac83f307e42e19537005a379c8798e5883f316ac29680ff0b8e15740fc85a30b9e37846f28fad125624a405c94ef21fa244c69593bd0e5a54d478481bb076507e6a9b855d0d4616ac07f85c71bc237947d680b9269e3dd4a77892b125224cc69590fd122622d439793bd187654d45a780c91e1244c4183920503f207f41e644038efe3dc21eec0b50796000a1d1c939125a425c4948913125624242ac80330402048ca3d853d0bfe0e8a05dc57501750f164a092ae808f0f141ee804723323a6a1e2c40307ba011c07f86751d0a0f1415282691c465a347454403882603fc02383dd08363a142e38e671d363aa405c887d0daa3a2c711855d00ae100a209c3dd0825107e2e394fa88373a142098e67083621f474d441b8dc219842e190dd005a171c7118e9b0172157402b85a10c2615a48a58e8b0a8a1c7c2188019111a0322209c5c729f6399a1d6c3ad1cb1048e019812287bb011c07f841b07ba1694209841f085a00ec21792f7086510be3bf83751f8e221c85d85dd22ae032220fc55d18ca3fdc2194413a5ea3d721eec41b01fe169420983dd25ee19d41e2855900b63e3c3728e6487bb03fc20d82a50ab2016c7c786e51f110f1613487190ab2016c7c783c51272562c2058869120e5594a3d816304a60f72209c55900b63e3c9694269807215641348412883703fc2e3841b1be610bc20f80b9087a44dc216443d8866157402b843107e110ce97a8f74886322a44368408885f171c20d85ab230a0d6c1b08ec30192423c3bf893121764dd420482ff1c5615d40f79292885b4bd472c441fa5ea3b4220dcebd25ea02e40018f5c882716ac2ac80391b6510263bf830926e90de62088378856b15642d5893922a624ac49481611212244ca3d93bd0bf60ad2201c8a90efe5342100c0570aba16ac019893904da24ac4948909122651ec29e85510f8224ea0b8c35908ba52aa023c171008e03fc7538e8500b2080474d43b7876e04c21fec1830226075c861420181fe14b402d8ea704363aa47538e8504020eac71143e583ee0f0640d88292a56119c8cf43af88ba0d64a42834702b23fe21d5c6eb26f505c602380ff1cce3a9c74283ab1d360ebc71180df1d1615b402f802d02e20efc3ea856d0082356c89383c10a890efe36b9575126622d449890bb0efe3f3c06481c709f6520c13382ff031b058486541719d4e3a1474d83af1c46037c74586d72aea24ac49988b51252248c49890bb21fa1dfc2b680410b5614b473981bb0cae0e3490286890eaa17ec3de8545077e06341a581711d5207fc359857b04c2475c49b417181be3a2c2b6805f1ab605c494f418d80be3a9c36b8d5b005a0b7486d818d078e57e475443c7805a0634aac842b25390efe7538e7303763a2c36b9575126622d47e7836b019207d4af08c150dd63aa21d7c5c7075e02e474543ab8b8e124c05c83be835318ac6e5404783524ccc0234059880601620d4c0ff03520eac1f2804707fa0f1c201840798523dd21f1d24f18b207dc1f1440380b61b5c2ac93c304da24a47f48706878f016c36b85ab04ca34647ab89291fd24c6c0fb83e300b316ac13289291fd20164489805b1eae025c36b852d0ab20f1c01c826d214650c438b81510fb63fd432a87590b990ff610580fe87cb016c36b8f5d0ab247e47c7924f03ee0f921d5d31f07550fc61b080c887a7076c06443c18c2211848cf43ab8352011c2e382050b8e0eac1d6849318523b0a1d6ced101be))) (q (ReplayFast.packedGroup 6 0xab61a9856916de398c0208e1301923c5441183ae810b45f4731917d0ad22dbc02d80950b5614b46a580c9010a3994376960b1c66374c32b88731fd222dc7f7875506da0d141a18c2308b20a7486c40859a960534b514027829601640ac8087055a0efc02c8027006a027c4398fe92d2a4a3c98d81f71cca2dbc6a583c11c65009e2d595570efa0cb401a809f10e63fa4947931b03ee3fbc1b6891316de016c05a8027275a47342b496851b0a1bac38f86c70c8620b4305402796de16acaab877d065a15a4b428041104607dc9668d85275a460c38f8085021e069401343bf806a027c4398fe92d2a4a3c98d81f716de0efc6a08e31078239821dfc3bf006a027c4398fe9251e4c6c3c28b6f065a15a4b4281f707823c521dfc035013e21cc7f496951f850ab60d6814b82b2021c01a80590b560ab42ae81951f5a052c2e885cf0aba02542d5852d213621d404e867b11c61d8c3af8fef20fa51d20a5c55d00b600d404a85ab0a5a24a448981512bb6052a1d5d60b1e110ab602c8159010e0ab2160c66d2d150ab67d6805b006a16ac72c917d01fe07149b5928d10e6081c4898faf0aea1bac1d5429581c6032428c837f26920f5417f877d2959056602c8159010e0b0414a83bf055a1df46b980ff01c60f2c68f90e301920d2c9e743cb80ae15742d58b7e855b35cc07f80e30aba0ab21dfcb6f0b8e0efc3be83cb1c26038c9b085250e1a0b744b695af04521fec00b838301a216142a343bf8aba00d42d585c72b4e52bc1a982ff0796032407193f8852b3b7c6b980ff0ad200d414a8dd3041e3ab214acd7301fe015c2ae80350b5621cc43b8913212e0a52160c159058206b42e3805d00b10b0602c808702b206b476f80350b56071436b95690efa15a41608e2a85bb14949174159810e01640ac82dd1ae63eb216ec38b07590566043805901fe05641a583531da2029c064837f01c64f320acd17d1cb215741c58b9b006a027c43a892b1da23eb49b095471f5d021e043805905ba0d4c07f8035077e065494781590b4221f43098569019238cc2a280192765056601a928f032a0d4c1a58de701923964784832d0aea4ecc42d815924c50efe2e3919907bd0b768cc8035013e21cc489808701fe01642d582dd00b6065472c85750dee0eae19687851b0a5064aa7872b0f9a47442aa42dd810e0164102c5c707bd021e8cc8059010e081416e835301920d96053811885bb00d426242058aae42142ae917d1cb1021e0438204855b00d42d595a7295e0d4c17f93f90191082e1c58b9b26c21be4071852512da48b427784f109d65912102d1991da1021e02c806d81c6251202cc06d00b2021a0d1c52d0559021e0778e8a80b301640368f5280b3021c2ac806d0a6a03bc2e383cd09a63f3c02c80ff034639240c89241242a24b41b240598b8e14d41e6803700b24a3c7c395851df1068e2e38535079a00dc2ac81890e0a234490d93fc80db021c03680ef0b8e0a940018e6680db16ac04382a5211e24b484b81a30b8e000c03641a38b56021c2ac803723760d3c15285350b8e0812043c20b085a068c16e80870416268407f8e491ae63e1a043c1a31ea6082c16e81a3077e03fc01a80ef0b5614b47c3808707563e221e3c4f310a5021e0e2936b10f2402443989230dae55a443a8dbf0ad6010404a8dbb0b8e19446bf945f25d256847618ef90ec217ec97586b50d6215140fb86210b0a021c9768648877f268410542dda332082a156d22b116d082e7ba81a38892082c16e83bf03460d3c2d580352376155ca4c887512560ab4aba41a3a93221d44959575069e16ac01a91bb0aae21cc7f48fc710f61dfc85d80ef078e0ff407f95571bbe3b347d5805f03450ff61e38ed121da3eba1e3c5c70da2315483a8ecc877f112421982dd8892082c16e834f0b5600d48f591ba85bb526443a892b2aea1b3c9bd834f0b561dfc62389a101fe555c731420b9eba11248cc80750efe03bc2d58569134203fc228820b085e010402f8da91eca0efcaab86d7038a09941a595691256208c002889d23de0ff416e90db1de20f1c8cd8f66885f10bc71d84558dae0714ab4420b9d7a082c7b2445181de16ac2ae802f1ae61c4c8dd4449885a11160778e9a888303bc742443f8aae10f60bf8617241110ce7ae8c471cb110c63aa8304885f00bc71f442d9342011a212c6f90aea32c208cc8211915009e01384670c1601042a2948f0b1204648cf441f86d62d8a20dc395246d104e495892d10ea425c871839b21a9086e10d80fe835b268407f4119823206b20fcc1f91dbd101e41285250f0a1fec4b643f197d248247ef91d3045a17521f1c0df1d790f365aa8ec2876705f4a3743a78dae03fa1d1c881122a24ac1b2d6792b1509be02d826e81df03bc8de80ef0b4a07bc1b280ef03de1694880804301de439c1d14365a2020d921d1c5a50086455c18343658136011a199d53d060f067c43190a702750ba61a680c880db3b0c715806d1d790b2608b9322844715642ae8e548433525caa340ef813605040f0804301de026c0a0821903c203a450c817b0086088a140cf75186e3b4210cd31f0432171c72c8e4900060a947154223a94a15d46e2421b8d9e552a10cc09b02820784021931f04320ccc06b80ab2102171c0fc800329de029c7848b3b03820fc210cc09b0282078412480430436) (q (ReplayFast.packedGroup 6 0xe6c0b9413f8b56156400a93b710e6244c1eb8875125621dc4859097012a015c9b1813e832f4a6c07b82e4805307240df802882d30fec0f193ee828306d40c180b702823e346bb8efa8283060c7f6932105f102de2b5861b218605a485782cd0791021e392913a80f302dc0438078816f005403c80df16a6029c163407d8b8a57aa03cc027007e00542e3807918560ca403e8f75079a156484d84d312120d2c699947080fb02dc0da8027065201e403e8557252501f6013807918560ca40a0877f002a16ac1408d8701fe578c03e80c8816f009c19480791856005407785ab0b8e065c7ba81e70aae57b49c1929303ca040a03cc0271bba005401380ef065201e47ba80b72bda578c768915f246a3f1a0f3c77f1ace578c8af4079804e0ca400a8197028201e47c341418efe05020cbc0150b8e321c84481958efe0f3205bc0b71f5901e60e281bf039201e407f4191a2fe03220b4c61b030604d20b1c329007e15d40c48fd127ca018c28a83f508990506013803f002a0a6449040b7839207140df80c901fe01dc7844085839206fca5b8f9a80fb0d440e18d6680f33be4064807782f64c8202ad44d019100a677993210191005603b80ef00aa01e474d808500b600a433a8015004e0a8c0778f8f1c460804019813b024601f4038824502c6094ca3d931b0f820f1202ac08500b600a400a80ef0aea3a6c2ac80b700a90216042807780ee00a2042c0ef1cce171c077801504920f7202acf8f1d5100a600a82490281005607f8029010a05a401380ef1cce013474d855901de009c0268e9b00b6025c1c582a30a5a45f47118033027609fc9fa9289081610ec483947b0a7a0e8c3e08055002a0424024857c82d300a407780871d36009c19180ff054645f471181dd0efa1c341ab82d72c5e101a043c04d004d0216013806d864654c2014c0ff00da021401440798b8e01e2042c02701de3a2c73382a526ca3a6a014c06d010a155c2ae855901de009c2d585c700ea356c7538e8b1cce3a6c711877f00b63f1c3938329224e06244418fe90b0a16247e889171252018ca498ea92bea51948e68028810b01b40778e6700b63a2c1598e6680ef4d94013406d81de171c0018e9b00b33774013404796a60eb2013c047004e1102023c08500b2009c023806d00ee021a0acc0e326bd01de077855d1ab2355429a86a307162e6c12485ab0b8e14b49b08e67012e04ecab2816100ee3a9c2d3894903ce562c3be82450a4a25b4a3d85fb0cee0e8c9c888e30d7e1af421840778aba03bc1c58b9b26c2399c134803100ae04ec03982a705fe1c6438a86a3049219d404b80570aba16ac2968785056a594403b86db0e56562c4ae9475048a23dc48a947b002a17cc3014087810e02140368059004e011c01880570aba111409d85690dda01c40b08cc10f0a14944b6882d02d104ee2ae8869212e102cad64087810a0164013804701de0e2c5cd93611ccd02160368027008e09240428087027603bc754413b812e15742d5852d02763fa448981591fde4c6ca3a93bd12721ab4495876f11c504ee2ae803127fe14f4a3d87c1012e015c296886912525594039954706160a9c1d181970029021e0428027008e03bc043813b13423a620b4c56907162e6c038816900e504ee0368027027505a60b082ff241247dcadc413b8aba04ec077840b0d963a9a0accfe9122605a498d413b812e15742d5852d1a56261c4948fe912263fbc98d93bd0ede1aa435685cc810f009c02380590f0a046416e840f027502160368027008e021c042855d006203bc2d58ea91d4e551c368892b1252454c484891302c23b8a042c085004e03bc733408780da157402c8027008e03bc2d58e9b1cce3aa407180851d4e551c49489130ad251d41bf89cf16e61dbc10c408580b2009c0238785041501b602c8027008e03bc8be8e22804f01642e380270ab2014c02e80ff00b2009c2ac8053010a05641c5806d016a2e1c7b280871b4e368c45041738ab216ac43988771226425c485947506325594a3c947105ce10ec38487c1118105660428059004e15644528e3e810b0164013855900a6171c02e802701fe02140ac8d1f00b2009c2ac8053282e0d2c14a4159832215642d580570aa21f7401b80950a5a21cc43b887502a2425c485892b06325594a3c94710616050c09f85f10e3205ca042c059004e156402988a507162e1c0428159276e347c0da8e63277238cc071821f070205fc92482870b1e1464286851f1a5a488a0acc38b170e21d449589392b161df436780e326c2149438688510ff64e24736408580b2009c2ac806d00a5009e01380851eba05646b991991ec9059601780570aba02542d5887310ee21d44899097125651d49de807121aa1744a97814302ca0b9c18788bf034638842fa862682b3009c0428f5d2332056471f8569049200b47b28da9015e052c7788f670c36060c9bd86490d720f020acc02700b202142e383e302b105c63c282c682b30174712414b838a016c1db4085835a0212043cebd26c23d9a042cf5d004f01640a58159004e06540d64027829615a402c815900b6021c01a85ab004e0d2c1a9808501fe4a3c15681c50dae4dac946956910e621e40fb82070efa3fa487f8fef06da0efc0648e331cca19b40b843bf96de0cb402080c92d0a0f4427985090a260ebe133816127c9) (ReplayFast.packedGroup 6 0x3e5cb2081231d45081602885bb27ea21fc7ff4195832e0652100c6eb109107e6928925283cf05fc9e441b183624fda0eec2ff00dd06a602881ca832f0844368935a832b157c295803100a2025c368954726b624ac4968213042a242484b947b0a7a4fd42fe830b06060a9c9a54173848203320b5c8ad115622747f493de82cb002c9464159869e32220a8c03d0051050e21d816a827f089c0d4413b8e2a14fa03cc5b700b601e2091c1c11cdd045e10393dc81ef4a74aac40ef9ba64dac77540bd842209c203cc1fb04e1016610394a2808f4ed461e84610cda18743ce83ff0ce6044c0eb81388053044c015402780664c9429e401580b201e400a8047005e157401480270b5601d407780bd2372438c07b81b5069617442e780a71bce42b407f81171eea0c8c1b280c9053219940de8f0900923744089852505b2442c164832705ee0f4208bc39b072245e443f8fee817b005401780570aba025401382a30b5614b4439887710ea3fa44898151212e24ac7f783d721aa17441ca80bc81ef0054871802f00ae157404a8027054616ac2968929125a3fa44898151212e0f5c9e240ef802a011c01780570aba009c15185ab01de21cc43b88751226425c49593bd28ea435403882e70876050c07b838b02ca056207bc5c7286a0f32077c079008e005401391b901de03dc768813f019103de07780790052009c1fd8c4b040903be0238015237201e401480f701de3afc06481c3037a03fc4b08ef281df011c00a90e300f203bc8af40f7808e01e42ae80f7212e24b4a1a8f7481ef011c00a90e3069646e40da855d05c6009a03cc0470aba005409180b500a600540919089036a02d4023802f0aba01e407785ab0b8e040408b892b01ee086c49c4117808e048c1528015211206d403a855d0052009c43a8909282e51c46df834b0e2a04ec0648299038606f407f8ef90092044c96d866708c6045c16c8371236504ee00a80470aba242443a94170696048c84481b5005e465c0134123808e04ec1c581dd002a009c09180c916a604fe0e1898301fd04ee0918047002a171c09f88750276505a09fc55d002a009c15185ab10d6245407b83192aca4ef4a3a814308760b9c09f8159861e09ec463413f8b5600542ae892b0ba221ac18c839b057d04ee06483510799048e00a8047005e009c151812307162d4c13f877d02762444484887101ee0c6407f82ff07b104ee00a8029008e00bc013855d2ced048e00a8029008e015c2ae86750b8e000c1e68d6502460afc1cd841303ce0c6449c81b5104221ac367869b12125492042c51905320dfcab095311d8e491c18f85912445011e023820080db1c547f94047808e005405a8b5300b6156403c82b31c91011e00a8079004e171c1228b5300da0f82014c04700523eb41528015016a2d4c7c3402982e615740238015004e05640da808500520d8c09d82e28053011c0b98159027e15742d5801526de03fc02d8027056600a2042c015008e05cc0ac81c9027e15742d5936f01fe016c0428dc31b821b44aa3946712524f5c49641598aba00548dc898903f2106c96b413f802a00bc02d80950a5a42240ac8151027e082a0b9c197008e01e472c8015211205647f4931b03ee01e42ac920d1c664a6c07f81c9004e253406441598ab20054483892928f219fc49c4047804e065402381591d9a01b402381591d9a171c05c819482b300540b9855d008e06541c580270b564dbc07f81f9039206fc0ac8ec504323aaa0acc015032a0e2c0b981f90aba16ac9b780ff008e088c07181bf036a173caa386cf010a14640ac828d043e3c1a111c19502e615742d5801526de03fc02b8027125a425c86a82ff2a6107e600a802f00ae157404a8027054616ac8dc898910e621dc43a8913212e24ac9de947521aa01c4aa382e70876050c18788bf1c42189c32981a282e70804023c1950716005401382a3006e011c13f877d03ba2d4c0fc80e302e6505c191834b26b907e60da8559006e03fc84580f706c615fa0eec015004e0a8c0b993b6808f011c0cbc0791cc5011e00a8037012a14b40238057027e24e41059307126504fe00a85ab027e009c151929b03ba156404a867b0cfe51e40d18906808f00540ca80470392065c0644047802a4a6c07f855907162e6c03c93b710ea24acaa3804726c239920cac079002a16ac0ca81f904da3dc47c68e5504460d4401791ba84db00540ca826904da00544c481f908060054136855d0b5646e443a892b0b9e1b3c439898903f202549b7954701fe15742d58913277a18843bf81a31d7e3dcc32790b884db07e4100c0791cb107e61008195002a171c0fc826983920322122c5c70489080600a93b7190e01e401382a304d20804172426980f2171c09f8245800638aa100c1e7040100a60bf8028832b06541228fad002a009c0e281bf01fe3b447c88f08848b06542e381f9032f005401b8559036a01e401385ab253606fc0cb80ff0696465c488887105c638cc10cc17f2641048e02b8015006e156404a8027054616ac29685d12776530469589290f821f6c3848913024609dc95c420b80ae00542ac826d0fb622ba0cbd3fb0cfe42820cac19700f2005472c89890b8e06520cbc079002a009c2ac956d276e321c2fd8875032e22ec07f4201857e05ca0f3c015276e21dc84b8c870ab2009c151805721aa))))) (q (q (q (ReplayFast.packedGroup 6 0x35e3bf901701ae3b448c58e5903d219d40fe910105ca3d72141cfa90b5a3a6c14182a71e721b54ac28f09036e1dfca6642a782320a0e7d48e9b0192457c1418f390daa070c45842839f520a0c78480c91d3606f48af80a110ea24ac3bf843f25f50a0e7d485ad1aee1dfc74d915f1f523964017843f2b4d077e6268e7117e1073e60a86ab183d06461fd805f007e0a641ae8f6b005649fc930414d80160acc001814d039e0644715855f03be518c75b952f12523fa4141901705590a0e2af952f12562424a3d85fb10ea1b542d6801305065264756835105ae3af20c8c1cf03be05341598191015a38e20c8c55f00a23e3c0c841df80160a9c0f485a52202077a153c2b3001605340e7877f0b5a005472d8ea10f4e046466e40ad8daa02b213ec42119823e2cb0d41df800604642d28332829b002c159814d03be02ec13e41df80063b6c7a28ea5239e3c4c1538f6303be0b547cb41df8cce077c16690ee85ab0d448da8fb4854f3a94a4c830f10e505361598003001605342d281e9054e440408c8306854f002c159814d0dfe226a0a6c0031db614ac7528037029a3c4c1538f6305aa0d4481580c885ab08442dd809f10e63fa4a2e9599017e03243aa82d4854f0844a4c81eb90e63fa482a414d8cce3a940018edb0b760a9c87781f7029a03248e181ea829b053483b42a79d4a000c76d8f63293221cc7f482a721dd0b366e88d6d26410a7e2ba83290e421d4a137c03f03123f442ba80210241073e05d800b801a002c0cbcfa9026300547d1400b801601de1738fbe8017000c15980770262002c0cb81b1802a3b520cbc6d1015a06465968e38801701dc00a80031daa04c4159807700160642056c0ad2ae9002e00a80ff0016081c00a86d10b5a24ac0cb94928017060c2ba86d10b5a43f444e800b0bf624bc90281c707a63c3a005c2070c924c443108f0f296a002ca404197910222b405f94a3072e032413181db03763c3a0c8d437002a16b407f8ea1006e072c027916a82630acc03b8003026200540d881911daa011400a815d1cb6551c0cb8051188a24b47879097039e54e20c8c003032106c615991610da21c143bf8b94832300540ae8ed51ebe06c472d4131859a04c419495eb0aea1712098c2b300ee005436885ad1d420bf47af407780060acc76d85bb00ee3d143698207026206441ba80bf110a43fca5180c906d20c040f6826f008a0a7a137c1ed1f6a0fec0c1932127de3c4c08481bb04dd06467528037032104c615980031db601dc7a282070da616ec04b86510a563d8c0988e5f28c6550c1848881110a238c4ab86b50ec20dd45ba8b5f24322d42098c0031db63d147b181311f69081696e9310826300e410386d30b76025c7038e030ca214ac098931b0c42188c440888521fa242447190ff12ae528c35a87f5030615d432485fb0a821a1438c871725a106467a280031db616ec75281cb029b016c7da40778566000c76d8077029a51cc1ba8e5f02ba08120a6cf63059a000c76d8e5f02ba319203bc2b3063e3a9401b80031db616ec04b86510a5601dc72f8051029a3c4c30c888110ea238ca0b875506a2064203bc077276e21cc7f483579f8e3ed218fcf631f6a000c76d8ea52672526214ac033052a157c1b994b0861f3fa4a0141218c9a0484325420580a200cc2dd8fff040a4f64440430b83064e12181c85309ca2122166c0e900761c140c4857511a24ff4b1881218bee048202ac5bb0351003602a887d00aa4ccc02a82b3001a0b342d680151f723a847af86d105fb1dfc64242cd8ada4b1c2fd82cd01fe00547dc8ea123620bf476a42cd8ada4b1c2fd83290e4e00547dc8ea10da219440bd90cb1dce23cc1fd834b059a032202ac00d00aa4bd400a8ea11cb64d947af8613229615a437b864d0e2a31f202ad31f00a90b9e00a8fb880ab0acc00685ad002a3ee47508e5b0da200bc3bf8015190a55a47af81c90e4e0152172c05106120ba459e42e38da21b547a341a9805e06a2156ce811c46550c733414b83c64312008c8530a062142006d31f05660ab44d082e310fa0acc15689a105c615b47da8ea51e8a3d8c1a78fbf058e17eca478715001a0bfc7df856d029657bc76d400d806a0d3c2d98fe1001a004414981cb20163b6c789805f02dd0b8e7528f451ec60d3c72f830905c646647df42e38ad23ed402b8035058e4dac2fd887b10ee22f484b82b702c21924aec804b103604dc38a8c72855b4d9475289a11e8a0acc7df8fb5055a397c17182fd1db50b8e36981c5015e46c48298f130bf60b5eac080c8855b4db443c9009055a568203bc1c9037e032403b8f12859b072430342c9999e0e4c66b42c78ca207143698606857f536c1ed42b5905e2142159cfc1002a3eea156c5fb0a950a9e0fb9054854b05ec0b442958066157c6d9428d806e487a143c1bd23710a0e2af90a082b300d40ac428196d2438a13fc5bd1fd235bc598427b83c605ec6d84079837601e205bc183016d09de0bc842a84db165c14142238832088a0fec5a503f9091e1d890f0848b0f9c6cb42178fc6085a120c7dd1fe9088e21188a282ef0ca401f93e5231e05dc0818582803b0074123421b8a22148c0c493e48243055c316401982420064ae54215842a313460283931861085610a8397072a2ff210acbf9073e3092109c03720fd082e30e81348247) (q (ReplayFast.packedGroup 6 0xc5968ed48363087c0af9249039a118c2c791da83370bb40a4419582b6272c47187790eee1fdc384891c82b71f643ed877a8027004c0b740dd82ba014a009c0130371011e023845d27e1020628e870501ad004e0ca9081032a0374060855f0102056c00a8fbb1d42004ca978f0f125621d49db81c30335056e07f80e306fe1e1416e815b04521644068415b86fe14943c282dd12da56bc91491248103065406e80c1036200540408ea1064600542af957700923c3c0db868e810306c40ca80dd01822e6cabb80150abe3a847af8f0f036e4a1c38b855f002a55dc78781b72ada4a1c3e087150bf6510443a892b10e602546ff8dfd1bf20dfc2e186610a5616bc97d943b0efa1b3c32e80812b4622dc1258fc90eaa056cb2883050e66104403390db021e468c1e182cf10a106c60ca8b9b26c203fa0cac1e706b603746f981e681bb03748408195036102660dd81ff259e02620cac2e701ba55bc10b80c100a2157c0ca924f2a523e3c5d28f16832b01442d8855f0a56363c6c98f49032a06cc14a820c842f030406e82e72ade00542af80ff249e4d4c0fb93731e1d083602885b1012e00cc2af852b1b463d9c6d3949503664eec447890c81bb079c0608b9b011e0b9c2af80150b5e4dbc79f80150abe37fc9b08fbb2a8e24ac43a93b7207a072478780dd019107f63ac824083cf03042af8053011d06ce328954704fe24a20d6cc3f289a183cadf408581c602144c141a78c2616842a3866918fd066e15e80c88183030409841898f0a25b2060c0c123320b9a0bec2e31f85030606081b882f707348fe417783523c9a060c0c102dd058e7f4816282df005472d416590ea2274b03936a82c7081c0b1800e80130024106949282c715eca0040c1818204c20adc7a523e903065cd80c102b5037628c80e3043e4cc41c0817d2b5e007c22d40c18182171c4d080b8818303048408ea08183268407f83a726da21e4804802f038a16bcab4877d26de00546ff80c11e1e004cad98fbb100e1bac15880dc818337fc2ab837f00963f9406081a70b0a460c15d80d081833f9408985850b12058c060822f046605bc7e482d082c70dfc06981b300ce0194231858082b7056c00a856906ce3a820adcb9b035a4db44398fe9002a16bc76a8dff03524c5c8c08fbb07ca3c3a06ec829016f467c40d40ab81c6472a007c651001d02662dc81ff0da6026429585fb0bfe17f4324862124ce2d843ab875912aa256c48f90fd113a22d447692072b2a114c131403f838e1b4c01f40618cda447201fc207208a500a002c9a1007e00140dc403f9f0600162128061000a03740554005807e00547dc8005007e023e00a8ea0800b023c01f80151daa1c1428e81e320e607dc0bd93fd02b6234430680b70b6200548ce862d000a40940cd408f811e0b9c01f408f807e032400a817b007a02ac04795eb009e3b54750885923fd023e00a877d1daa3a840478f5e81d315dc064403f807e01860558b41210e018407491a9063a15d40c4803b0e0a33041f840dd80be037401e817b23c900fe7d48ea5092623442fd816502c600fc38a913d204a02dc88d403f815615d4382818927fa1f8c5a0803f0652086c7e880632bea50e439980b707f244647a6817682cb124c382826f02c73b6c7da81fd1ec5023e1a78d350aae023a09fc2ff2ab502de0c48fd1003e0a92055c0b70156077a047c3750efe5264808887305fe3fa4047804f200902de09f81b9016d04fe0ef813f0dda4dea002c1bf28fa00140b2413f827e077c0bd86f303c61474145822d044e586c1f5820b02c64a742ba954e827f2684064813f03be1bcc0bd80b7002a3a841a885752866107a09fc13f016e005405d8fb8827f04fc0bd857503cd04fe0ef8829027e0dac33a86f3204a00f487683210aea234413e861d042e44ecaa7902d0e223da403d929d065e0ad401283770689066e00a8f0e81571bcc074817b03c20a4428e80aa816f02dc074803b294a02dc0ef80ab83121bcc074803b225a066c80e9025027e0784116858b21be0a4478080ab2182478417682eb06924e2c9398848842f15d49198303253a086a05bc0b7042e02ec7bf42179d4a02dc10b81191f7d085e7cb835103be43b476d8fb51f7e0a5c43e8fa883cf3f4419485c4816f3e0c05b81e31d4a3e5c05b81b503be0d4487682ac816f077c0f380b71f063e5c0c486ed1d4a07241a885910b2e4374351824900d60a9c1b5833b066e0cf441483eb22aa1874200813483cf3e0c75281df0dda1474839822d044e07dcb0d960b21da085c76d8fb51e2606fc0f3421786960d3c1908f63064a09ea05bcf830cea077c37681890d46092475282170b4e3e5c0e4835100d60a9c05b836a855b02844398fe906ae3b6a10bcf9703920d4415681df0dda0624351824900d60a9c1b5803f027e0fac7da81c906a243b476d86ed0312079c0fb90730d8e14442918216855b3a940ef8f970dda062415683050d7a4ff2156c1c90dda062435f86470c9617ec2ab856b2ada3ea2153cc151742258c36e420b87fe082a141c0352a3d07f61a7829683d30c0c46541e79c1a02820efc00b03a33e0c0dcc0151ef9053630d864c81af05fca53400d83a2079a005c2b3001a002c0a6828321c20acc006800b029a0a0c7d480c901ae3ce427d81e91e1207fc0dc81ef0efe077a0f4d53d0505) (ReplayFast.packedGroup 6 0x2f8c9dc8ef086031c04b3680fd030645da17ec0b506ea4f9a0d4cf391f5e3eb40d48e5883cb079430b9162817b01448a7844f034202f408481c102d20902175c04316f90b9e03c942505110b8e3aa914e85bb060c01e929d27ca52a4aa742a7abd6018c0108329007a0c84ae082a685b701442ad914926350b462ad85b700664604997941d11061c5417f891705a21d3216bc52b239105460898183007a02d40eb815085ab1b4c65942318462546a168c72b17190b3e17f9442859b02d461a42c18c422392153d18f2ab106aeabf83e7035502c62cf80b0854300bc7ba90e31ba60eac66e418181262e741608be482a349d408981d70302393c22e82a72a3a1e8c150900d09da0542160c16104ba095a15fc0fd1b990ab60f6804305590af65a88b43073e2d2a12bcbb11932095c5f642bb816a0a4215bc113298a0e24211837882a3463c0a842b5a1060322158c5bd040e0afca0142ad86c22f9a155c2ff16790a9e08981d708ba393c5f0842708423602152c16306ea2fac4d142958136071417c429186b211749da81d70b2e393c1a3801b06b2044c9da967108c2075c22e85970cde0df46c0951d068e109c37e428ba5464602144c38d11024d4208cc7830231002e3be800a835b06b4390944c81b3075406c41b1974606c201ac6f7006902165b2808480170e2c0054285853a49e2111c411044504f6660813c808f561402340bd8b7602f213fc00505b509f677c8dd31f0d053e37787830ff220c40a7427b83ee43bc08b426f89f60d341d0426580620144184925a824733bc655839f19d50006000812284c30004703424b80023822120c0011f2d08b60008ea4845300046f642278002380a10fc0011b39086e0008780842f000472f420d80023d8a0ffc0011f6907e60008f4483d700047b741e7800236d20dcc0011e85069e0008f9c832300047d2418d80023e9a0bec0011e6505be0008f8082c70004791415980023d02099c0011e0504c60008f12825f000477740ff800238ba06ac0011de9023e0008fb2811b00047bb407580023d62030c0011ec101660008f4e809b000478d402d80023ad2014c0011db100560008eda802718ac1188dca8003004c2e380010926005476a80ff0efe171c00980ff07160014016809b05b600a401680ff002a3d7c8ce949902b221ec43990bb1fd20352016c0130b8e000424980151daa004c01680290652023c18580ff0efe448c06485c7002603fc1c58005009a016436b817c80b316c42e98933116a03fc00a82e700b23eea026d1230b62004c00a95eb05ce42dc1328f0f011a24a2016c0130b8e000424980151daa00a400980ff002a023c01d804d00c207ac8ab802c80c3004c0c1857501fe00546ff85b100ea1b9417386d700c23c3c87b957480c307b401d9373022619b46e882310302516a026c0ff002a032402682e7038e04bc07f877f0026005402682e70aea16c485b82651e1e24a40ea8061050904be0f58fbb0daa52441039133226103fe00a8f7d025e03fc09880130b8e000424980530aae005401b8ed50b620cb40c1929f0792013c94a82e7038a072c9468fbb03ee07ec1608f0e8263000400985c70926005476a85b1000203240e193b710e63fa400985c70926014c2ab8015006e0cb494f804f00c64d447878d7705ce11543be9182825f06e40098c29011d03fe07f801322fa004c2e380e9800a3c9a000c001026103561ba905504aa0e92056c849060652ca046c1d500c33fa40f3404d8176004a01ac615192500b67dc90b703b63c3a000c01310fa0b9c00a80130002037c026802d0b5e171c00280ff006a3a84aab80e91ef900d6000801301be171c002804d074e03542d1805f008215b4893808d0116371c31e8743172900b600a80130002037c6ba802d009a16bc2e3801301be001407f8455006a37fc0c88f5e809b1dfc7be402d8002004c75080d5025d000617380010053004c2e380ff001345f40024001802a002436b85af1efa3b54aba80ad21ee24ac4948fbb1e1e21d47f49055200a07dc000936b26e63a82004c02902de00547dd8ed51d42058c0e288731252002404e402980264be4099877d0b5e092401686d70026010400a8ea11daa37fc0e2856d065a01347af803526d621cc43c8fe91fce43fc4d58f0f03f207fc0d383d1005207dc9468261009e0632014c56d0082018419c85c50051069e009832d0ada069a0ffc4f30a1e14841d741f980260cb41ac9649034f0dec8c14133826605be97c80128267013400a8f5f0b5e023c01a84548183337405040a98622069a009c16f002600547d180c125ea02a2060c0c10026005405493651f45030600980c1002a3a848ce8f5f06123e8c054914b0e2a47ac0fc40a98026030400a8fa3026654dc00980c1002a3e8c0998b47002a3d7c09980a9286a3b5449890bb055610245ad80fe826707fc39380151d4204cc2ab92c882671dfc2d7944d026507fe00a8fb91d421dfc2d7802f08aa03fc6ff8075071646747af90e306122ca4642887b10ee49641b686cf0da242ec84b8ed51f7652ec70a84f3002e0084027882306860d2415b836b094a05846464133805e3374ad3401d8df20794818861702fe251402481330512403c01284e3003907ae1c585c70efa002a0f3c01f009e4a9c87441b3a88207ec0f54013802605bc00a85c70716))) (q (ReplayFast.packedGroup 6 0x40c006856b004a05bc0c182e101220184005813e804b02d4002809b020601042b581830c3604a48f78829012247ec4c990af026e16242c58089094212ec32686490fc61adc402919e801b1a8c04d80b5001a0014081802500aa05f45f590790ad6060c027809100160aaa02ac025016a003404d800502061a8c02a818d00b3220443a8059036e07140998d770321016604d828304fe01d202ac183007a1a8c2b5861b0a920244023c74303bd009605a800d0136001408185bb01d207ac10382e120f204a402c804f036a05b2006c06d25aa00347488f38801b4b54a01888110ea3a441039499001a0d2c1a88de71bc63d7406480471fda3c240b28fac801b026c05094d9036e070c0a08f5c800300047488025001a072c2de80551b763e247ba8dbf1df246fc0898f8702ee06ac381817f039a0884932883301f6011c22e834b069a057a07dc09b0192501c1b581c9039e0a0202ac0012a7e02d40e580fb171e003478780b5039600042de91bf00aa3f0c7a3820727c60a448454055816a072c07d8b8f03963eec02a8f3e81f70004748800d0b7a3c24a9f91bf0351035e017805110d6220490b4025801a00040e5802501ae3a4478440d78c32220443a809b1d22379c6f190e30696011c8af402583961864440887521c652641a880250192584c026c34b1b523694023d611008d00ae01582f7071100960e58619110221d48718cdd039600340128619110221d4871834b293222241c585bd012e02d47788d791af6578c14c81ad250a3c543aa82d6804b072c30c888110ea003400080251f363c5ca4c96131ecd00961a89007282e07247488f07237e3eaa006c1cb005e00340268f9b004a18647f58d9e804b01340128f88813b15bc21e404d804a003400081cb005e48e44408875009a03246cf806d9d223dd2026d239110221d40364025801a072c0129239110221d4026806da76e06f4064404d83960094017911304220004748800d0b7a02d47d680fb009a0b6c794404d805e3a448899239110221d47d6889d0cb608440de8175033a3d74053844f0dce1644b3a4025800254fc0e5800d004a21cc7f493171e9100961438f9a801b00940e5800d10e63fa498b92390002128c7a44025839600344398fe9247218647c4400d997e003200ec0530aae54b2006c00d000200749db84a3031e150a00ec0011d2200340e5802f031e54fc14a809c801b072c0178dd3001a01344408909003a063c0008e911f5a05fc0e590e304fa0d2c45d81690bf60094036811c809b186491c8f84803b00340e5802f1ba60004748801d28823eb200ecf35028e3c92006c00d016a026c07e966d0001003608c8001813602d400080d7026a04044a281cb02960acc91c888110ea00740ba8241013602d409a810101ae003411f81f123322c941968162803b026c05a813502020acc0e5814b2472220443a80d7000200340178059003a367c11f804d048207c459241358002083415981cb029648e44408875042204d20bac353037a401a09ac5bd27c653240db824102ea0e2c5cd824b026a07e20bac0b502b303740cb40d7801a04c40e582b3005e444c03b4001856600340e5802f0b7a026c06b8ddd029648e4108911311024f8c0c88909000206dca2681590e2a53c445d40d7a6ca0acc0e580b50c2e052c91c888110ea227406b844f02ea09041fd835d2bc607c425f8247221905d60de93b7032d052e006813081af0124108865b0342067408481b5037a04e41fd8240801b0acc0e585bd016a003406b81130c2e09ec0ba8d630092220443a93b304824f8c68f81c30099035e04d80b50df2074c33381130c2e43bc00e8dd10afa4c04139810100360ee4916400d80ee072c02a800d048207e405a809b039601542de81c927c607dc017809d10e63fa430c80d7039a16f49f181f72381035e080817b02c500360e580550b7a035c152809b016a040400640d785761c1428d80d7043a59c41dd961a826b186c0bf814b06b2078c1058025022a044409a913b2ac20fdc19d41cb842e396c0e582199d2239620e5c219006e016c2de8e651c72473c71981cb237e398a10cd53f043221cc7f48fc71c910866a9f856f0e0605fc6608d471c920a5c05c949919ba38fc0d69321244d03ee07d801c835708640d58269276d06ae08981cd02fe21bc381804900a221cc43b8fe9212e242c6b1931903ee155c8118cc103560a6c090434d83ee0a0207ac02f1ba621dc84b88731fd216dc26c80af01ea0c62007d36b001e21ca1a2cc8f1972095465b433d8c263a4a19dc28508510ce62cd856516d903e607c8e5a801f248c7f485bd001d02a637185bf0cc243742b280a8866f0bfcaa742cd81360b32199c3332cd903e607c96828667539ca04432d828e05f20c6c17d28060632114c7db0fba1554114400f8da61944103800f1b064cea192c3751fde07fa191c37d2abd02a6aae8b410b3a16fc054424382c23a4a0dcc55b0d2102e61218fc6811f02e40ff405d83720174047431f8ed64392188c3a10ec60ea2187c309069e52ec3b183a085ab16ec10382d52a850c2e30d817f0dda349a0eec16103b90b6e0db93e283b307dc16d4175a01e05d40ec4307a7a6051a0bbcf891f0e05dc7244305a5aa001217ccf391cb24db47d6429581360be414a8ff0860707147f8427d806e026c13e94172932) (q (ReplayFast.packedGroup 6 0x340e881db04820acc01f81f8804b009409881d100762204029803904821a8c44285bd06ea221c4bb800b02b643fc87e80b505d64684082822703f2065c2ba81bb0da602640c340538d46074401d85bd0422002c440889d1112025c002931f00a609040e08217032e471c17282d7089e0b8c106405383a200ec0bf931f03c20014441909700860d84059858b042e065c02880bd041a0574454403b86ea186482a927701fe001408b403983f200fc012c00d0565004e3be9258801f44643c2926f2c95003600781ff007200346148216801b003c00985bd001a07e40129537032d009602d852d004a0b9c0984039801e07fc009835f001a07e405a8039042e041423b9015089e065c03c8025026100e600781ff0026092c2f780b510520d7c19482a703e61c8439287af227611948a74013849600340fc85ef001e083402982170072076c12093330aea00ec0e8837505d213ec9f48013298a1bac3be82dc807715d401d835b01d60aba01cc053042e003c01c9333032d00e6029821700b615d401c800d03f204c432b81bb0a5a16f41308227001e4d4495a8289030630a44408887110604343ac875703a243f448490bb122e0dd437593fd0c9a18842fd85550a821a2c3af87190bba4b42029c05b0a5a16f4113800d03f2003c351803100a604c498b92b51102220c0858909122e4c7c0cb855b003a14ec9e582890e2e07f2029c00f004a4c7c0cb402580864dcc08981d503b100762ad853c801f0004116400d8002003c116800d001e55bc0e8400d801e0e2c182800d042e00742ad81fe803b01442de86191106245c1148881121200cc2958c65185a14f429d82ff0e2a17fc2fe81f3043e40944e5838d025d003e0078001003a54fc2b78e8b001a1bb40008025009b156c75040258c32220c48b9097110224240198051000214ec03885fb02c2191431093cb1d41007600092d51c450036185800c801f15bc42f400d8002065c8908e9a80030094007800d016a00040e88217003a46640cb401d971e07fa000c025001e0034000859d0152067c8df801d1c9238e472c8e33006e4a3c07c401d801e02d40068001004a01340dc801d1ef90136007800d000202a42df80a72ce900762df801c804b003c0068001004a085c0f280a9237e38e472c81b31c6500960078619110221d401285ef0496438c92f8cdd035a0832012c38b001e0034000809b016a07942b782be801f003c0068025009a074410b819724be186c2a5820c809b00940268e91014d0136012804d001e0034000809b016a0ce4b358e591eea03f430c8feb0541009600785bd001a000405a8053004a105c20c8b41170e351c2f7837507124cac92f89a30b16532c6d240538fc6109c21087df049616fc37486c3112a45dc336817f04790096007800d000220a402981d1042e497c012820c80a70134007800d00a6392402c8e39038a015202cc00d000240948f180558172396a029c00d000220a40078055204a014c30c8fe910e6009413e4055801a003c1664053801e36e46de804d001a00048128ef901ea3df2012c2990b7a02d41ba89a30696009466e404d801e003400080b51f0e398c7078e130c3220a444088752932438c7b2834b19ba0a64012d49f289a021c942400f801a02d400780251cc63a447d68b8f1f71009603b800f801e16f40068001042e3a4472c8037004a07dc02690251c7207140a2928c809b00340264025801a0094026ce33001a085c7488e59006e54fc99f8e38804b02d400682171d2239640298557006e000437485bf0b7a4094336952b046238e436286c91cb64dac310805b10e61e244898024801f16f40068001016a20a400785ef049601340fc81c527c607dc0fd81312a56119c06e80b7032d01361308227005e16f40068001016a092481281311ba621d406b855702b205fc376814c801f54fc01780b5001e2e3c02680ef10e63fa478793171e7d013600680010dd216fc33690dd046202d4029855707162e1c2de94c5009a4f8c0fb90232a561b2423387871f920914b3791830e1e0bec17a811b0279003e748800d00021ba42df80510b7a3ce405382f9038a21cc9f1891303ee07ec784866d046254ac36286c91f4618842aa856f001d01361e78e91038a07247948b8f1e5500962aa800f8e560912006c171009a018402a8305001a00dc79380631aee3e1c00793d31f1221cc7f48f7d263601640fb8025280d018e182804d1e4e003401b8ef9251e3df2026c061060a060c006834f19ba2fac0d9804d1de220242a180b91e1d0136990804c80c301542b88305030600f400680b500c20dd414b941710f621cc85d8fe9200a4154027929f05fe0e8479f82fd1bfe06cca01825104aa1c047878fbb056e2f12030cf7d001a0c14a0b88731fd236fc7938b7700aa15c401b8535251e46d498d8ef91f1207dca6280130dd200943c182dc80b30c140a84055860a003401b809b286e07e402a805916ee079c046928f236a03540b7916b297a004ca62806311cd0166a0b88731fd20c9202ac1d1069e33740d981312c260832012c1832bd6007c43786e90b7e20a4336952b0d9240ec3c1829e801b0094748802525aa15c400680a71e723dd47d78b6d2aba16247d68fa3038a02bc7e38f0911024ed443a80c0804b001401281eb02fa0dd40d380591fdd0096002809b016a) (ReplayFast.packedGroup 6 0x77c3a1929e80b30054125805f27e5015602f8387070a03da023c01501be017c85781791b12011c2b581792c050056000801480a70d641428323085101460478002808b17f42ff88668073039c3ad403580023b7a015c5c101b6167c2f540198b3e512a008c42906de0522006c56f007d002e1608642800b1e0c42840018002001401c800d001600447c38375008a398c30c88872176006401a8f46803300640154045801600340088f8706ea0004002803909fa4b547e18f472806221c00990bb0efa177415a4043a34e260201ac001000a00e407880b122ba1df41724011800a000401a858f002100d60009411000900460f78ce0801700147fe8001800a00340008ea70b3a1bd42b7800b2a7e1e1c6078e8126563a847118e1f1d524a640088e911d35002e0008ea100023a2c1ba80050ade0034753859d00720a8c0058e2325aa21f47408fef110e42ec022877d0df6010c2c780c9006a0cdc137404580023a2c01c8375000a002c71192d51d023fbc44390bb0bba03243c1804380023a2c01c80050016388c96a800d1d4e21f437a859d054602d49958055104202b2005c001000a0034753803904ca31940b0855b067a3a6a002c001045a003403b85a500720a8c021834b06b60d840e8824106ea0114002887d03f213ec192888721760e842ee82ff0efa002c3308575006a553a022c04306b6074400680770072085c30c888325ea425c0cb900303fd010e0068df300ed00e60218039001a01dc00091230459010e01c804306be37cc0068fb900864e34021800d008a448c73140458f06010c079800d22ca01147d68f870c3215bc3808010808b010c0f793a68023220c48b805b0b6e156c2a993cb0e56188401988811106242484b928900e605840084043801a0004753859d044a1bd474d80431d163a842b7953f0f0e303c7408b6d1c463aa4019855b2a8636ac4418161122e01d48c8404380023a84000800d1d4e089474d838b016a15bcb368fc71106425c48b80bb1c4603f426c8b49279500e610680011d0a00347b281ef0f064e9a008c64505fe17ec09d874c801b00340298ffd0021004e076857128d9004600680530b3e43ac01c83750022004c029800d008639940768fe30ae251b41a58fbb0efa4fa427d82b48087004c0228f17001a004412480530b3e02d44c0858f0086075406c80b2808b0034008801303f63a447d7856f0f060b447dd403f8f061d4201cc013008a3dec022801300220034029859f00723dcc2b7966d0f062604076858f1c8e0b440fb81fb26e23bda009c5bd0022081c0098051017e22144ab86510da61ad444189171112003401f805301da025c7248e911eea0b5c3b68b8d1ef9014601f800d00a6004c0768e49002200fc32885bd001a025c16a95430ee2222416b806c807f003402982ad002200fc0644045801a16fca0880528063167c875402b855a032200cc30904dd004eb36800c8023014c00891210019004602c800d00a6167c00c802b002238e47938f1d1e920c24154801326550046006856f00a6004438a8fd90056006402c8e391e4e3c7479c8c4118c90046351802b0032016400680530b3e38e47938f1d00a21864018830906ea0aa44408887167a22e485d877d05720e8414984f30e02260442880110b22577a015c00d1ffa014a00cc05306be0a6400c80630685006600c8299001a014c2cf910106be011407980b500c60d1c0d2802a80c70034029859f166900660068053016a01646ca82990b3e44041af80f30f5a011461d80631cfa01a4887928524423bf416c801907120bdc1934069a2761d74136860d022a495ca5f815700d210748ac834080c72cd4994405980a60034076966c80a70034748805300023a6a029c05300b2018c01e81830a6a003496a8571016a1c043c1966d1d26330430e80790b7e09dc995858900fa553c18e807b062a03dc41892ef0d92214411b8d4e80fb0ca403e407980023aa2029c05300c50166031800d2d0201e4369800d00c64b5400080b500b23a2a03cc00d00c64b540008e8080eb18849e540718c5620aca8d40638072003400080971aaa388c74d85bd0a5600cc0318e8b06ea18644408887110624244bb9097122e15bc750855b003a400c5c68c2d0a761c5439582ff0bfe17f43a6877d0329018e0008ea100020034031953f1d01018e2ad80330002355c6ad800d0ade1e1c16881f7040e07ec7548e730b7e1ba433693e12a361fe4a95890709d600747e4944280c31dbc5c640598562188418040558ade59b4a0480fd0e92020c18e807f121e0482015c463067e00aa029d681001900e6748800d8002003411640258a4a0622006c0252ade00940218039048207b48c680eb03f2076c2de82170262003402881bb05664ad497f92fd0212447a01dc909023900e601c81c703f100e60fc8039004a00ecaa882168077003415986d3040e00e42de9543051622040b090fd040a003415982070da6550c44290ff04c6014401285bd016a04c411f827108de0d6c5ef403983aa00ec09880250b7a02d432b81fb02d600341ad82b3047e1b4c73a8b4504c6252c01c403b804a03ac10b81d50b7a0144098800d0cae07ec98b82b302d609c444086d321fa408201cc487240d00960128039000a0744021821702fe083c30c91c5032e22042fd80331212057429d4039804a)))) (q (q (ReplayFast.packedGroup 6 0x3fec068802100ca56f41a440398f0e00de00490810459006e37c85a10c26452c2a2871f0e46005c00d916d019e56bc81386970b22331201ac02f010d005600a802701560022013c08f001100563c3800901ce170401380150012039c2b380290b82088c2b78581082a1e5c3d19685051e2cfa013c00900ca08bc06640158012039c2e0838304660342009cb21163e0e7c58d4009801200d401c80150e02516430e85fb030615bc660878325aa004c03180271d2200a403c80752a9e00dc1698087065e1c5402d874904ee3f6c0a7883109c6001201ac039002a3a44151803500f100e600a96810026018c03e8077069e016201ac0150e0251642fd81830ade33043c1968125aa004c03180271d2200a4169871506660154163804704ee053c16e84e32ba90026004802680270054013878300260022013c035002a027401a80bb002a00e4000856f01363a4403c878328da009c07e4039802a185c37a859d00c607bc02140318302024c12b825904b62eb200cc3931975002600c8077001200040318083002a2e3c01c4027971e020a00cc00900c6000400c8059002a020c92280388033006400480630002005414c916500f2009c66e8083005e027c43b890b1672007417f9540804f00548b280790532020c2ad8ff32bc61c5417f8026803300541ae801922ca01e200cc0010012018c06481c9005e0d2c04f88730716005404a856f003203f4030805b0ca216e43c180310106156c0d18c5280631c0c13c827501110066b368014801300247488014801300c40008079002a19d4004804500b9002600a859f0e0215bc4c080090032020a022c2ad002900c600a9121002a00c401cce9100f100c600a8ffd00ee01d40f680c9036a075403480310a5613ec36985b92bc222b445988ab21fa22741c690bb1246481caca94d308fa1dc43b083a4806300c402d40198ab63142000c001007200647114039815e398c0228217043200e473286511a92351404a846b0a5601b471c81c50da60a349db887310f24ba432c90090eae5184ad0406d842e03940404045842e17040228e5928ae085a022c0191c4602c40578e63042e00e473280c9016601b472480391cca085c38081c9006e028c43c9009012a14ac43992e90eae43fc32c8fe710f642ec3288d491a9635146a385c10d121a1c0228893016a38e40b380e5036205fca378e33174e07dc135819d08e62f4205ac4fb22620c441338203028502ce3698e3901ca59b2058c06d19ba3922057d327042d0286816905110a501ee11c951a807301043c180611c7200647118d4b1a8e000402085bf0142155caae8e6300721ba45b685890b1601c405680af10a2214c416807b0822460c63c844b0c521b0474981811c0a432425484bd23a901ee03080410142155caae8e630672396400086e916da0064711807b00da39241838877121616fc2c48071015a02bc4288d4b1a8e2cfc38a85410bf6190c3608f2c815f352c6a3800100da02a40528526815b16fc11d88312b0d02a62088447230502962c5850b0a2e10a48ad90db0936043a050c06100821bbc0368e490032388c00085bf229a39642b796751cb6398c2da8039060e55b494388730bf61c5444f406d800259cc10b4019842e00640004061a04a01840348061014a0c2c03c806d0152156c041406d80c20c2c03c80a1014a448403181bf015a17ec05493b710e6244c0bf8061061601e405286f10ade020c322862100d902b603c91212ada018a054d2d5000102860509369014b018400a40a180c200d203dc037005e3962030c061005201ea03fc19b085101ee03d8061ac7e2684030407b84561bcc44a85c301ca5454a37807f260613bc03d86c680ff0394379822b112a2e642e183b280f718e42f3406d8ab6567a030c003032d01760648035038e448403a4039836a1254181402da2d20c1a014cb4100524cac5a08029067259ac02e856f0b1600b420c840d07d20f9c01c93eb007d01761c580e7170e01b201cc7ab08321cca016c0290dd22d042df841916e215c42f2918300fe01ec85f40298e0200a45b78dbb170e00e403640298e02105c3d48833168200a42e0802b0ade59d42f685e501ca166c70b8d911c1e378c6ab86510da65724146402980520e2c20b87010f5220cc5a0840d000a07a4052832080532cbc38084170f5220cc5a0879f000a07a428e882480131b3c04c80090b8200a4a9f912100c6020c03b92d5000215bc7488079248a016414c817f00920482014c0090b82026402d80090b821b4c03a40098132002402e80290da600b202ec0990012161402e80031fca065a004c0150012085c04c858f0b0a16a415981ff0ca24a04116809524923f940988197277205740018bfb21ca21cc0d180e30f0a244c0308b7480bb01743698198813316fc2e18014812f2f3c6838253192d02462ad8026811b1c04002402780ae009a03ec5710f0601f2044c7832466001474987fb1c09021e4a895a08083085c00a80410c36124c0cb4001800238aa041c0011da901e60008ed080ef0004761407580023ada036c0011ab901a60008eac80c70004733402d800200b2014c0010051016e0008ee080b3000475e405580023aba023c0011d750106020819709260052020c047008215b42a285490b0a15b400a8d750082005402f80df0496015406980590476) (q (ReplayFast.packedGroup 6 0x96c12a804d005213cc15e804f00ee017e08d82f3255901362798b27004a2fc41cf8bdc8093010402f403d8082011c00080630e0213cc026825b042a012401e805f897a45d4a04404987320122027c04704ba0954027405d8e020f1a027cbb3073e2ea200dc01b009e0e7c02acb95004a327a027cc91004a2d7200dc029008e13cc128824d00364ab403382f30236300c1cf8c70809b01341cf8397195901366798393198501261c7839d195d011e0238051000d011e003800109e63a44b368039062e0062000c0470001010e0238006807b00f4164839f077900f66548ca3072e3292016c02d063100ee20e840f0089007e0268e9a800301f403f803d0001006e5e88bd7073e2ee200bc1610066007c00b804f11a64eac17f8715027201bc2fd803b10d500662ec85d70b3a176c2c4801b0086008c02a80650032009402e808700be022465b8c97073633540248335189234040d7819281130e7c1ce8ca7191e012419a8bff035e064c65a408799720e7c683405f8086175c02e804700aa019402f85db00460064012859d0b12006c043830d073e0c2466a8d11011231243408f468113325c19a8d012b6a135423584b719f21efc43040878bae167400d80431d2232f47a38e81010e3ce202ec5d70bb6008c02a8065003200942ec859d0b12006c0218d131a1a32ec64e84350732336402e8d170112101447e899116b23452044c3351a51017666c8c9d00920cd462981af0326340a02ac0230bb2175c2ed80551a26343412a825d04b632745ea8c53004a006467784cd1a2a214c27481251a0610dc67e40558086006c02385890bb616742eb85d900460154031804680ab0064012834500aa0c341cf83090736341c64b8cd5049e31240248d11066a56d4680846b096e1fcc67c87bf07de21944d38fdd024e3412024c335097a56d2011ce910086022479c80430036176c2eb80230bb2214404480152c36017402f899b1d010046024831509de0bb400840898046176c2ec88512c3600942eb801500aa01761768089089613bc03b802500920c54008405580aa025c5d7825517a501560b0809704ba094464d40238bb2175c2ed858b008e006c0118d0d19de214c02a838f00c5015666c8055054633646fd8cfd28a6345202acdfb00aa129c25e805d069202241aa40238bb2176c0118852810f19f49fd40238bae008c6878ceb0ece342c39c8d09010e33541c8821b2b2225e2043c0230bae006c2c5859d1a1e37ec67c808706263da404e40878046175c67587671a160bc43cd87328047175c2ed858b008e006c043808b00c60e746658c2f19960154235808f19ca008c162829d0089023e0aa8cf08117021c2eb804719e210e417885d90bb6214c031839d199637ec67287b90e7233b4a09898f2092022c61384bd1f9a0a8c1f9408b890626147cc82a301122f0a043c047072e018a00cc123010e00646864087872a0e5c65b406b9f5e56847d64053977e2ef41cf8bb6808b01ac0294001808a000203fc183000101f62b98000807b00f40004047808e000203dc683268501c604c8070800715bc001405f8552017a036c04322b90116022808a80d30264362405d80ba043a030c64d0ea6112c3a4864302a63f6a002c0991302162404f856f0f0601844168201000a2064054805880cb001c01f804300bd018e031803e803b1c5400e4063800e010c020806300ca01b402f803726da21dc84b831905fe156c0e292870e2a50240034063800e006c03a403facda001a01bc06900633a440034009806e1ba4043801500f615bc3c1809f105a00fc004844b088e3a4c01881d7001d0146021966c8097167c01c4041800e167401cc0151301001e0ff8003263e08b403f800700a2065a003c0a1041a01fc0208057005e018c184949910ee425c037816110f622f492a8557069e012c035809b00fa3f9430d881b0b0a1c5400383ed026e007c08881130072023c0c58d2681433774001407f9342000e0018196801301fc004407b80f60022007c00f0141028e0528008813f02b4004409d801e433a049d0b1001100ae015800880a30144004401180220022047c1730011022600783b4810f3c14004408582920022041c00f05dd000e004800f00050206ad1800880fb003c083407981a6002203bc0c30011019e033800880eb003c745406d801e3e1a034c00f1ee901960078f7c80c7003c0e8405f801e3c9a02ec3850011016e063800880b3003c2934055801e0daa029c00f0661011e0708008808b017c004404381ca002201cc0cd001100de11a8008804f08bc0044025818a002200dc0db001100562e08008801f003ca9f8026801f0024007802704960214106400f8f0a00dc013824b002a00940078240802b00241bf8569004e038c1c58b9b002a006a012c00906fe038cab3400f806e009c2b4846b004a4ea43fd9175001d00de00a8131001200dc013806112fe07fc29680df000200e432d804304820d4c0de8095044e09840cb815d04260dfca14926d10e61f0438b8913041219640d18b8d277a1dbc3118959131e1e143f28cf680870024013851901c60e2c5cd824b06fe4d2418d832b216a0344065859100ca014a01cc02700c20aca013c0270f0e010a01bc0370f0e002401c803701ce457201cc0370072010e00480e70b8259acb2e858b0012039c2e0801506fe) (ReplayFast.packedGroup 5 0x1840b086290e2a535c4458f5e8013001c00080350da617ec12191468007001c01880a7000601b479c4003800e010400880310002004c7d68037014e379c017809504924db40e2800310f621cc43b8879220e1c0401c90bb1226425c87f90090b12006c038809f1f4614b402b85b50016007c32586210aaa1cac006800905be3c247ae8657061e249a00fc00102c218cc12f81f700d1002e00380570e023a4c0ee800a8037010401880070e02029c7d68faf00d649342fd824300f5004e009804b000d004e018800700223a6c03a801b00263a141848ea1003e024438a808128121e0cb3680390ade008c223803b1665006e0188e9b1d523a8400f80178b66001c02b87010f0659b401c856f00364ef45c686210e56192c321800d0e9204ac093811f025a020c16580170585006e0038033122a246448488710a7a0b3c0394013800e006c04980131d41006e01880070126014400f8015800e1e0cb3680390ade162400c80a9013e0162009c031000e024c74d8b89218e0242008c029000d000600387830e02000402384f300c613ec008818510a2214c3fd8013072e005401e84430036097467a815519cd006e5e4815517810056000806300260e7c1ce870109e6004442988510ff6061402384fb2c36005400d825b04aa00940108b9f0092014a010c44302aa0082012cbb5004a2c8a010cbab004a2c7200dc015030a103c02384fb00362f64221815517950056207804709f60974128801b088600540128ca102aa325200acb9702aa2dea009c011030a011c3808013002a09741288054802b011c5eb8b2104aa00945d940138e0213cc008885310a21fec0c280470002018c27d803d008a110c12e8bcd02aa2f6a008c4f3011a13cc009801100ba011c000806309f61c0401587fb002a13c4010804d073a0e5c0138cf5199a05546fd8ce6804f011c12e802719a22eec0aa8125198d0136010804709f600ac022825d004e01341c78fc5178e05540928ce8809b338c5df8155024a334a013c0410052092425e917503ea009c2b78b3e808b011c27d8d2119e605541c78cff1bf6337a010c047004237ec022804d04b633cc1c78cde809b30c41c78c18808b011c1ce8397181a096c6664021808e13ec0108397008a055467a825b1865011602280468043011c010815519fe096c61c4021809a011a00ac4f300260044380961b0052005403c8085004213ac9ea8038809b320c12d8d20808b339c12d8c2080231c04b0d8001002a0bb4b36808d008a01dc012801080270174000806309e61c04b0d8029008e21443fd803d09de006c12d825504ba0134027802500b6017c009404f808e))) (q (ReplayFast.packedGroup 2 0x1c40514001800e00440208001000601440098dff00c63cfc7dc8307038a21ec85d87010ade1e0c01c858900123eec0028071013e002c2fd913d0e2a502417f82df001e46741e783a907420c4418f8f0e8017010400380110026014479f8fb9007216240048fbb013e15bc38080050f06018c6ff8e930c86) (q (ReplayFast.packedGroup 1 0x156c0028007002e3f0a003c00700c60144017802d060e0bfc43b940912160072002c0010006156c00380110dd215bc028966d007200542c490df0032) (ReplayFast.packedGroup 0 0x3f0086010400980010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41596 : (runProg 6 (evenMask 217) (s41596,get4 s41596 0) p41596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  intro h8 h38 h54 h55 h74 h85 h99 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s41596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z3144 121),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z729,Z4120,Z729,Z729⟩,⟨(R u74 Z1353 74),Z5079,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2139 u10 10) u44 44),Z6612,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩⟩,⟨⟨Z181,Z3384,Z181,Z181⟩,⟨Z821,Z4396,Z821,Z821⟩,⟨Z1511,(R Z5184 u124 124),Z1511,Z1511⟩,⟨Z2345,(R (R Z6943 u54 54) u118 118),Z2345,Z2345⟩⟩,⟨⟨Z402,Z3618,Z402,Z402⟩,⟨Z990,Z4672,Z990,Z990⟩,⟨(R Z1629 u64 64),Z5653,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u128 (R u108 Z2478 108) 128),(R (R Z7350 u54 54) u118 118),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨(R u74 Z605 74),Z3835,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1180,(R Z4853 u8 8),Z1180,Z1180⟩,⟨(R u37 Z1886 37),Z6308,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R (R (R Z2885 u52 52) u54 54) u64 64),Z7662,(R (R (R Z2885 u52 52) u54 54) u64 64),(R (R (R Z2885 u52 52) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u128 Z3200 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z753,Z4192,Z753,Z753⟩,⟨(R u91 Z1389 91),Z5102,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2170,Z6723,Z2170,Z2170⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3446,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4468,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1532,(R Z5295 u124 124),Z1532,Z1532⟩,⟨Z2381,(R (R (R Z7006 u54 54) u99 99) u118 118),Z2381,Z2381⟩⟩,⟨⟨(R u74 Z491 74),Z3665,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1027,(R Z4747 u8 8),Z1027,Z1027⟩,⟨(R u128 Z1650 128),(R Z5847 u124 124),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u116 Z2571 116),(R Z7425 u99 99),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z644,Z3874,Z644,Z644⟩,⟨(R Z1222 u8 8),Z4906,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1936 101),Z6380,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2935 121),(R Z7736 u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z3304 128),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z773,Z4256,Z773,Z773⟩,⟨(R u91 Z1421 91),Z5134,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2267 108),Z6819,(R u108 Z2267 108),(R u108 Z2267 108)⟩⟩,⟨⟨Z331,Z3509,Z331,Z331⟩,⟨Z911,Z4532,Z911,Z911⟩,⟨Z1548,Z5388,Z1548,Z1548⟩,⟨Z2427,Z7113,Z2427,Z2427⟩⟩,⟨⟨(R u27 Z518 27),Z3718,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4767 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1737 u38 38),Z6008,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2685 116),Z7462,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z681,(R Z3988 u8 8),Z681,Z681⟩,⟨Z1240,Z4966,Z1240,Z1240⟩,⟨(R u101 Z1988 101),Z6493,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2954 57),(R (R Z7809 u54 54) u118 118),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3333,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z799 u8 8),Z4328,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1483,Z5163,Z1483,Z1483⟩,⟨(R u101 Z2304 101),Z6869,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨Z386,Z3574,Z386,Z386⟩,⟨Z936,Z4600,Z936,Z936⟩,⟨(R u91 Z1584 91),Z5492,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2462 108),(R (R Z7164 u54 54) u118 118),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨Z565,Z3763,Z565,Z565⟩,⟨(R u85 Z1129 85),(R Z4801 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z6136 u99 99),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u55 Z2808 55),Z7541,(R u55 Z2808 55),(R u55 Z2808 55)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4044 u8 8),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5059,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2056,(R (R Z6557 u54 54) u118 118),Z2056,Z2056⟩,(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3168,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z734,Z4140,Z734,Z734⟩,⟨(R u27 Z1371 27),Z5086,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2144 108),(R (R Z6620 u54 54) u118 118),(R u108 Z2144 108),(R u108 Z2144 108)⟩⟩,⟨⟨Z188,Z3390,Z188,Z188⟩,⟨Z825,(R Z4412 u124 124),Z825,Z825⟩,⟨Z1516,(R Z5190 u124 124),Z1516,Z1516⟩,⟨(R Z2353 u38 38),Z6976,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨Z406,Z3633,Z406,Z406⟩,⟨Z1001,Z4692,Z1001,Z1001⟩,⟨Z1634,Z5711,Z1634,Z1634⟩,⟨(R u57 Z2490 57),(R (R Z7359 u54 54) u118 118),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u108 Z609 108),Z3841,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1199 u119 119),(R Z4858 u8 8),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u101 Z1891 101),Z6328,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u128 Z2905 128),(R (R Z7679 u54 54) u118 118),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u55 Z3231 55),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z758,Z4208,Z758,Z758⟩,⟨(R u91 Z1393 91),Z5106,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2197 108),Z6742,(R u108 Z2197 108),(R u108 Z2197 108)⟩⟩,⟨⟨Z289,Z3463,Z289,Z289⟩,⟨Z890,Z4484,Z890,Z890⟩,⟨Z1536,Z5323,Z1536,Z1536⟩,⟨Z2389,(R (R Z7028 u54 54) u118 118),Z2389,Z2389⟩⟩,⟨⟨(R u74 Z499 74),Z3689,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u116 Z1031 116),(R Z4753 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1659,Z5974,Z1659,Z1659⟩,⟨(R Z2592 u118 118),Z7434,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨Z660,Z3880,Z660,Z660⟩,⟨(R Z1227 u8 8),Z4921,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z1958,(R (R Z6392 u54 54) u118 118),Z1958,Z1958⟩,⟨(R u121 Z2941 121),(R (R Z7745 u54 54) u118 118),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R u128 (R Z3311 u124 124) 128),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z777,Z4272,Z777,Z777⟩,⟨(R u91 Z1426 91),Z5138,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R u108 Z2273 108) u124 124),(R (R Z6826 u54 54) u118 118),(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩⟩,⟨⟨Z345,Z3530,Z345,Z345⟩,⟨Z920,Z4548,Z920,Z920⟩,⟨Z1553,Z5420,Z1553,Z1553⟩,⟨Z2432,(R Z7128 u99 99),Z2432,Z2432⟩⟩,⟨⟨(R u27 Z529 27),Z3724,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4772 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1762,(R (R Z6019 u54 54) u118 118),Z1762,Z1762⟩,⟨(R (R u116 Z2694 116) u124 124),(R (R Z7480 u54 54) u118 118),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨Z691,(R Z4004 u8 8),Z691,Z691⟩,⟨Z1244,(R Z4976 u124 124),Z1244,Z1244⟩,⟨Z2016,Z6512,Z2016,Z2016⟩,(R u121 Z2978 121)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3351,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z805,Z4348,Z805,Z805⟩,⟨Z1496,Z5170,Z1496,Z1496⟩,⟨(R u101 Z2313 101),Z6917,(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩,⟨⟨Z390,Z3589,Z390,Z390⟩,⟨(R u27 Z954 27),Z4616,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1591 91),Z5517,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2466 108),Z7301,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3778,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1138,(R Z4807 u8 8),Z1138,Z1138⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z6159 u54 54) u118 118),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u55 Z2815 55),Z7633,(R u55 Z2815 55),(R u55 Z2815 55)⟩⟩,⟨⟨Z712,Z4064,Z712,Z712⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5064,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2060,(R Z6569 u99 99),Z2060,Z2060⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3181 u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z739,Z4156,Z739,Z739⟩,⟨(R u91 Z1380 91),Z5092,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u74 Z2152 74),(R (R Z6663 u54 54) u118 118),(R u74 Z2152 74),(R u74 Z2152 74)⟩⟩,⟨⟨Z192,Z3410,Z192,Z192⟩,⟨Z829,Z4432,Z829,Z829⟩,⟨Z1520,Z5201,Z1520,Z1520⟩,⟨Z2366,Z6986,Z2366,Z2366⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3641,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1013 u52 52),Z4708,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u128 Z1642 128),Z5715,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u121 Z2523 121),Z7371,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z619,Z3860,Z619,Z619⟩,⟨Z1205,(R Z4876 u8 8),Z1205,Z1205⟩,⟨(R u101 Z1896 101),(R (R Z6338 u54 54) u118 118),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2924 57),(R Z7697 u99 99),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 Z3247 128),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z763,Z4224,Z763,Z763⟩,⟨(R u27 Z1397 27),Z5111,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2251 108),Z6773,(R u108 Z2251 108),(R u108 Z2251 108)⟩⟩,⟨⟨(R Z297 u69 69),Z3472,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z898,Z4500,Z898,Z898⟩,⟨Z1540,Z5341,Z1540,Z1540⟩,⟨Z2403,Z7072,Z2403,Z2403⟩⟩,⟨⟨(R u74 Z506 74),Z3694,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1036,(R Z4757 u8 8),Z1036,Z1036⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5992,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2618 u52 52),(R Z7444 u99 99),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R Z669 u69 69),Z3885,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1232,Z4930,Z1232,Z1232⟩,⟨(R u37 Z1962 37),(R Z6457 u99 99),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2946,(R Z7770 u99 99),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 (R Z3315 u124 124) 128),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z783,Z4292,Z783,Z783⟩,⟨Z1450,Z5150,Z1450,Z1450⟩,⟨(R u37 Z2278 37),(R (R Z6836 u54 54) u118 118),(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨(R Z350 u69 69),Z3548,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z927,Z4564,Z927,Z927⟩,⟨(R u27 Z1560 27),(R Z5428 u124 124),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2437,(R (R Z7134 u54 54) u118 118),Z2437,Z2437⟩⟩,⟨⟨(R u91 Z546 91),Z3749,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1109,(R Z4780 u8 8),Z1109,Z1109⟩,⟨Z1787,(R Z6066 u99 99),Z1787,Z1787⟩,⟨(R (R u116 Z2698 116) u124 124),Z7506,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨Z700,(R Z4012 u8 8),Z700,Z700⟩,⟨Z1249,Z5005,Z1249,Z1249⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6524 u54 54) u118 118),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3359,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z810,Z4364,Z810,Z810⟩,⟨Z1503,Z5174,Z1503,Z1503⟩,⟨(R u101 Z2322 101),Z6926,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨Z394,Z3598,Z394,Z394⟩,⟨(R u91 Z971 91),Z4636,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1598 91),(R Z5548 u124 124),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2470,(R (R Z7317 u54 54) u118 118),Z2470,Z2470⟩⟩,⟨⟨(R u74 Z592 74),Z3784,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1156,(R Z4812 u8 8),Z1156,Z1156⟩,⟨(R u108 Z1862 108),(R Z6257 u99 99),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u55 Z2821 55),Z7646,(R u55 Z2821 55),(R u55 Z2821 55)⟩⟩,⟨⟨(R u74 Z716 74),Z4088,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1330 u10 10),Z5069,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u57 Z2067 57),(R Z6578 u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3188 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z747,Z4172,Z747,Z747⟩,⟨(R u91 Z1384 91),Z5098,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2157 108),(R (R Z6679 u54 54) u118 118),(R u108 Z2157 108),(R u108 Z2157 108)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3439,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4452,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1527,Z5261,Z1527,Z1527⟩,⟨Z2377,Z6996,Z2377,Z2377⟩⟩,⟨⟨(R u65 Z450 65),Z3651,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u116 Z1019 116),(R Z4728 u124 124),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1646,Z5796,Z1646,Z1646⟩,⟨Z2561,Z7401,Z2561,Z2561⟩⟩,⟨⟨Z639,Z3864,Z639,Z639⟩,⟨Z1212,(R Z4887 u8 8),Z1212,Z1212⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6364,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2931 121),(R (R Z7720 u54 54) u118 118),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3294 128),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z768,Z4240,Z768,Z768⟩,⟨(R u27 Z1401 27),Z5123,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2258 108),(R (R Z6790 u54 54) u118 118),(R u108 Z2258 108),(R u108 Z2258 108)⟩⟩,⟨⟨(R Z321 u8 8),Z3489,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z906,Z4516,Z906,Z906⟩,⟨Z1544,Z5375,Z1544,Z1544⟩,⟨Z2415,Z7089,Z2415,Z2415⟩⟩,⟨⟨(R u74 Z510 74),Z3710,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u85 Z1073 85),(R Z4762 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1733 u38 38),Z5997,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2677 116),(R (R Z7450 u54 54) u118 118),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z674,Z3934,Z674,Z674⟩,⟨Z1236,Z4945,Z1236,Z1236⟩,⟨(R u55 (R u37 Z1972 37) 55),(R (R Z6481 u54 54) u118 118),(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨(R u57 Z2950 57),(R (R (R Z7784 u54 54) u99 99) u118 118),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3321,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z790,Z4308,Z790,Z790⟩,⟨(R u85 Z1475 85),Z5158,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u37 Z2290 37),(R (R Z6845 u54 54) u118 118),(R u37 Z2290 37),(R u37 Z2290 37)⟩⟩,⟨⟨Z382,Z3568,Z382,Z382⟩,⟨Z932,(R Z4580 u124 124),Z932,Z932⟩,⟨(R u27 Z1570 27),Z5469,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7147,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u91 Z555 91),Z3756,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1123 85),(R Z4787 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1819,(R (R Z6091 u54 54) u118 118),Z1819,Z1819⟩,⟨(R u55 (R u37 Z2714 37) 55),Z7523,(R u55 (R u37 Z2714 37) 55),(R u55 (R u37 Z2714 37) 55)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4028 u8 8),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1253,(R Z5039 u124 124),Z1253,Z1253⟩,⟨Z2052,Z6540,Z2052,Z2052⟩,(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨⟨Z172,Z3376,Z172,Z172⟩,⟨Z817,Z4380,Z817,Z817⟩,⟨Z1507,Z5179,Z1507,Z1507⟩,⟨Z2332,(R Z6937 u99 99),Z2332,Z2332⟩⟩,⟨⟨Z398,Z3614,Z398,Z398⟩,⟨(R u91 Z980 91),Z4652,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1617,Z5598,Z1617,Z1617⟩,⟨(R u108 Z2474 108),(R (R Z7340 u54 54) u118 118),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R u108 Z600 108),Z3828,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u55 Z1168 55),(R Z4828 u8 8),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u37 Z1879 37),(R (R Z6282 u54 54) u118 118),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u55 Z2830 55),(R Z7654 u99 99),(R u55 Z2830 55),(R u55 Z2830 55)⟩⟩,⟨⟨Z725,Z4104,Z725,Z725⟩,⟨(R u74 Z1347 74),Z5074,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2112,(R (R (R Z6589 u54 54) u99 99) u118 118),Z2112,Z2112⟩,(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 Z3150 121),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z731,Z4128,Z731,Z731⟩,⟨Z1355,Z5081,Z1355,Z1355⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6617 u54 54) u118 118),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩⟩,⟨⟨Z184,Z3385,Z184,Z184⟩,⟨Z822,Z4400,Z822,Z822⟩,⟨Z1512,(R Z5187 u124 124),Z1512,Z1512⟩,⟨Z2348,Z6949,Z2348,Z2348⟩⟩,⟨⟨Z403,Z3619,Z403,Z403⟩,⟨Z992,Z4676,Z992,Z992⟩,⟨(R Z1630 u64 64),Z5668,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u108 Z2479 108),Z7354,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z3837,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1182,(R Z4854 u8 8),Z1182,Z1182⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6313 u99 99),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u128 (R u116 Z2902 116) 128),(R (R Z7664 u54 54) u118 118),(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3203,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z754,Z4196,Z754,Z754⟩,⟨(R u91 Z1390 91),Z5103,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2181,(R (R Z6728 u54 54) u118 118),Z2181,Z2181⟩⟩,⟨⟨(R Z272 u38 38),Z3451,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z883,Z4472,Z883,Z883⟩,⟨Z1533,Z5313,Z1533,Z1533⟩,⟨Z2382,Z7010,Z2382,Z2382⟩⟩,⟨⟨(R u74 Z496 74),Z3666,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u116 Z1028 116),(R (R Z4748 u8 8) u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u128 Z1651 128),Z5934,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u116 Z2581 116),Z7426,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z647,Z3875,Z647,Z647⟩,⟨(R Z1224 u8 8),Z4910,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1938 101),(R (R Z6389 u54 54) u118 118),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2936 121),(R (R (R Z7738 u54 54) u99 99) u118 118),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R u128 Z3305 128),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z774,Z4260,Z774,Z774⟩,⟨(R u91 Z1422 91),(R Z5135 u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R u108 Z2270 108) u124 124),(R Z6820 u99 99),(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩⟩,⟨⟨Z332,Z3510,Z332,Z332⟩,⟨Z913,Z4536,Z913,Z913⟩,⟨Z1549,Z5399,Z1549,Z1549⟩,⟨Z2429,(R (R Z7115 u54 54) u118 118),Z2429,Z2429⟩⟩,⟨⟨(R u27 Z522 27),Z3719,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4768 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1759,Z6012,Z1759,Z1759⟩,⟨(R u116 Z2686 116),Z7463,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z685,(R Z3992 u8 8),Z685,Z685⟩,⟨Z1241,Z4969,Z1241,Z1241⟩,⟨(R u101 Z1999 101),Z6495,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2955 57),(R (R Z7834 u54 54) u118 118),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3337,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z801 u8 8),Z4332,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u85 Z1487 85),Z5164,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2307 101),(R (R Z6871 u54 54) u118 118),(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨Z387,Z3575,Z387,Z387⟩,⟨(R u27 Z938 27),Z4604,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1585 91),(R Z5503 u124 124),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2463,Z7296,Z2463,Z2463⟩⟩,⟨⟨Z570,Z3764,Z570,Z570⟩,⟨Z1132,(R Z4803 u8 8),Z1132,Z1132⟩,⟨(R (R Z1844 u44 44) u52 52),Z6146,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u55 Z2810 55),(R (R Z7543 u54 54) u118 118),(R u55 Z2810 55),(R u55 Z2810 55)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4048 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5061,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2057,(R (R Z6558 u54 54) u118 118),Z2057,Z2057⟩,(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3177,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z735,Z4144,Z735,Z735⟩,⟨(R u27 Z1377 27),Z5087,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2145 108),Z6656,(R u108 Z2145 108),(R u108 Z2145 108)⟩⟩,⟨⟨Z189,Z3401,Z189,Z189⟩,⟨Z826,Z4416,Z826,Z826⟩,⟨Z1517,(R Z5191 u124 124),Z1517,Z1517⟩,⟨(R Z2354 u38 38),(R (R Z6979 u54 54) u118 118),(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨(R u1 Z417 1),Z3635,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1003,Z4696,Z1003,Z1003⟩,⟨(R u128 Z1636 128),Z5712,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u57 Z2493 57),(R Z7362 u99 99),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u108 Z610 108),Z3854,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1201,(R (R Z4865 u8 8) u124 124),Z1201,Z1201⟩,⟨(R u101 Z1892 101),Z6329,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2915 57),(R Z7688 u99 99),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3234 u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z759,Z4212,Z759,Z759⟩,⟨Z1394,Z5107,Z1394,Z1394⟩,⟨(R u108 Z2203 108),(R (R Z6745 u54 54) u118 118),(R u108 Z2203 108),(R u108 Z2203 108)⟩⟩,⟨⟨(R Z294 u69 69),Z3469,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z894,Z4488,Z894,Z894⟩,⟨Z1537,Z5330,Z1537,Z1537⟩,⟨Z2392,Z7058,Z2392,Z2392⟩⟩,⟨⟨(R u74 Z500 74),Z3690,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u116 Z1033 116),(R Z4754 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5986,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2594,(R Z7435 u99 99),Z2594,Z2594⟩⟩,⟨⟨(R Z665 u69 69),Z3881,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1228,Z4924,Z1228,Z1228⟩,⟨(R u37 Z1959 37),Z6449,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2943 121),Z7754,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R u128 (R Z3312 u124 124) 128),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z778,Z4276,Z778,Z778⟩,⟨(R u91 Z1428 91),Z5141,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R u108 Z2274 108) u124 124),Z6829,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩⟩,⟨⟨(R Z347 u69 69),Z3545,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z922,Z4552,Z922,Z922⟩,⟨(R u27 Z1554 27),Z5421,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2433,Z7129,Z2433,Z2433⟩⟩,⟨⟨(R u27 Z531 27),Z3742,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1095,(R Z4773 u8 8),Z1095,Z1095⟩,⟨Z1763,(R (R Z6020 u54 54) u118 118),Z1763,Z1763⟩,⟨(R (R u116 Z2695 116) u124 124),Z7502,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4005 u8 8),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1246,Z4984,Z1246,Z1246⟩,⟨Z2028,(R (R Z6521 u54 54) u118 118),Z2028,Z2028⟩,(R u121 Z2979 121)⟩⟩,⟨⟨⟨Z141,Z3352,Z141,Z141⟩,⟨Z806,Z4352,Z806,Z806⟩,⟨Z1500,Z5171,Z1500,Z1500⟩,⟨(R u101 Z2316 101),Z6921,(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩,⟨⟨Z391,Z3591,Z391,Z391⟩,⟨(R u91 Z964 91),Z4620,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1592 91),Z5532,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u128 (R u108 Z2467 108) 128),(R (R Z7304 u54 54) u118 118),(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3780,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1147 u118 118),(R Z4809 u8 8),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u108 Z1859 108),(R (R Z6160 u54 54) u118 118),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u55 Z2816 55),(R (R Z7640 u54 54) u118 118),(R u55 Z2816 55),(R u55 Z2816 55)⟩⟩,⟨⟨Z713,Z4072,Z713,Z713⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5065,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2061,(R Z6570 u99 99),Z2061,Z2061⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3182 u54 54) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z742,Z4160,Z742,Z742⟩,⟨(R u91 Z1381 91),Z5093,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2154 108),(R (R Z6664 u54 54) u118 118),(R u108 Z2154 108),(R u108 Z2154 108)⟩⟩,⟨⟨Z193,Z3432,Z193,Z193⟩,⟨Z830,Z4436,Z830,Z830⟩,⟨Z1521,Z5225,Z1521,Z1521⟩,⟨Z2371,(R (R Z6989 u54 54) u118 118),Z2371,Z2371⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3642,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1014 u52 52),(R Z4712 u124 124),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1643,Z5770,Z1643,Z1643⟩,⟨Z2537,(R (R Z7374 u54 54) u118 118),Z2537,Z2537⟩⟩,⟨⟨Z621,Z3861,Z621,Z621⟩,⟨Z1206,(R Z4882 u8 8),Z1206,Z1206⟩,⟨(R u101 Z1898 101),(R (R Z6339 u54 54) u118 118),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2926 57),(R Z7699 u99 99),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3263 u119 119),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z764,Z4228,Z764,Z764⟩,⟨(R u27 Z1398 27),(R Z5112 u124 124),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2253 108),(R (R Z6776 u54 54) u118 118),(R u108 Z2253 108),(R u108 Z2253 108)⟩⟩,⟨⟨(R Z298 u69 69),Z3473,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z901,(R Z4504 u124 124),Z901,Z901⟩,⟨Z1541,Z5352,Z1541,Z1541⟩,⟨Z2404,(R Z7073 u99 99),Z2404,Z2404⟩⟩,⟨⟨(R u74 Z507 74),Z3696,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u85 Z1069 85),(R Z4758 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5993 u99 99),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2646 u99 99) u119 119),Z7445,(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩⟩,⟨⟨(R Z670 u69 69),Z3886,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1233,Z4933,Z1233,Z1233⟩,⟨(R u37 Z1969 37),Z6461,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2947 57),(R Z7771 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u128 (R Z3316 u124 124) 128),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z784,Z4296,Z784,Z784⟩,⟨(R Z1469 u21 21),Z5153,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2281 37),Z6840,(R u37 Z2281 37),(R u37 Z2281 37)⟩⟩,⟨⟨(R Z352 u69 69),Z3550,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z929,Z4568,Z929,Z929⟩,⟨(R u27 Z1564 27),Z5439,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2439,(R Z7139 u99 99),Z2439,Z2439⟩⟩,⟨⟨(R u91 Z548 91),Z3750,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1112,(R Z4782 u8 8),Z1112,Z1112⟩,⟨Z1788,Z6080,Z1788,Z1788⟩,⟨(R (R u116 Z2699 116) u124 124),(R (R Z7509 u54 54) u118 118),(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨Z701,(R Z4016 u8 8),Z701,Z701⟩,⟨Z1250,Z5014,Z1250,Z1250⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6534 u99 99),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3372,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z811,Z4368,Z811,Z811⟩,⟨Z1504,(R Z5175 u124 124),Z1504,Z1504⟩,⟨Z2325,(R (R Z6929 u54 54) u118 118),Z2325,Z2325⟩⟩,⟨⟨Z395,Z3599,Z395,Z395⟩,⟨(R u91 Z973 91),(R Z4640 u124 124),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1606,Z5568,Z1606,Z1606⟩,⟨(R u128 Z2471 128),Z7333,(R u128 Z2471 128),(R u128 Z2471 128)⟩⟩,⟨⟨(R u74 Z593 74),Z3787,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u55 Z1157 55),(R Z4816 u8 8),(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u116 Z1863 116),(R Z6258 u99 99),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u55 Z2824 55),Z7647,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨Z717,Z4092,Z717,Z717⟩,⟨(R Z1331 u10 10),(R Z5070 u124 124),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u57 Z2074 57),(R Z6581 u99 99),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3194,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z748,Z4176,Z748,Z748⟩,⟨(R u91 Z1385 91),(R Z5099 u124 124),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R (R Z6680 u54 54) u118 118),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩⟩,⟨⟨Z247,Z3441,Z247,Z247⟩,⟨(R u65 Z866 65),Z4456,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1528,Z5270,Z1528,Z1528⟩,⟨Z2378,(R (R Z6998 u54 54) u118 118),Z2378,Z2378⟩⟩,⟨⟨(R u74 Z486 74),Z3656,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u116 Z1022 116),(R Z4735 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u128 Z1647 128),Z5805,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R (R Z2562 u52 52) u54 54),Z7403,(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨Z640,Z3866,Z640,Z640⟩,⟨Z1214,(R Z4888 u8 8),Z1214,Z1214⟩,⟨(R u101 Z1932 101),(R Z6365 u99 99),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2932 121),(R (R Z7724 u54 54) u118 118),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3298 128),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z770,(R Z4244 u124 124),Z770,Z770⟩,⟨(R u27 Z1402 27),Z5129,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2260 108),Z6800,(R u108 Z2260 108),(R u108 Z2260 108)⟩⟩,⟨⟨(R Z322 u8 8),Z3491,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z907,Z4520,Z907,Z907⟩,⟨Z1545,Z5378,Z1545,Z1545⟩,⟨Z2418,Z7090,Z2418,Z2418⟩⟩,⟨⟨(R u74 Z511 74),Z3712,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u85 Z1075 85),(R Z4764 u8 8),(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R Z1734 u38 38),Z5998,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2679 116),(R Z7453 u99 99),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z675,(R Z3976 u8 8),Z675,Z675⟩,⟨Z1237,Z4952,Z1237,Z1237⟩,⟨(R u37 Z1973 37),(R (R Z6482 u54 54) u118 118),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2951 57),(R (R (R Z7788 u54 54) u99 99) u118 118),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3322,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z793,Z4312,Z793,Z793⟩,⟨Z1476,Z5159,Z1476,Z1476⟩,⟨(R u37 Z2291 37),(R (R (R Z6853 u54 54) u99 99) u118 118),(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨Z383,Z3569,Z383,Z383⟩,⟨Z933,Z4584,Z933,Z933⟩,⟨(R u27 Z1571 27),Z5474,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z7149 u54 54) u118 118),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨(R u91 Z557 91),Z3757,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1124 85),(R Z4788 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1822,(R (R Z6092 u54 54) u118 118),Z1822,Z1822⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7526,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z705,(R Z4032 u8 8),Z705,Z705⟩,⟨Z1254,(R Z5051 u124 124),Z1254,Z1254⟩,⟨Z2053,Z6545,Z2053,Z2053⟩,(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨⟨Z173,Z3378,Z173,Z173⟩,⟨Z818,Z4384,Z818,Z818⟩,⟨Z1508,(R Z5180 u124 124),Z1508,Z1508⟩,⟨Z2333,Z6938,Z2333,Z2333⟩⟩,⟨⟨Z399,Z3615,Z399,Z399⟩,⟨(R u91 Z982 91),Z4656,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1620,Z5602,Z1620,Z1620⟩,⟨(R u128 Z2475 128),Z7343,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u74 Z602 74),Z3829,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u85 Z1175 85),(R Z4831 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1880 37),(R (R Z6284 u54 54) u118 118),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u55 Z2831 55),(R Z7655 u99 99),(R u55 Z2831 55),(R u55 Z2831 55)⟩⟩,⟨⟨Z726,Z4108,Z726,Z726⟩,⟨(R u74 Z1350 74),Z5076,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2117,(R (R (R Z6590 u54 54) u99 99) u118 118),Z2117,Z2117⟩,(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3155,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z732,Z4132,Z732,Z732⟩,⟨(R u27 Z1363 27),Z5084,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R Z6618 u54 54) u118 118),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩⟩,⟨⟨Z185,Z3386,Z185,Z185⟩,⟨Z823,Z4404,Z823,Z823⟩,⟨Z1513,Z5188,Z1513,Z1513⟩,⟨(R Z2350 u38 38),(R (R Z6956 u54 54) u118 118),(R Z2350 u38 38),(R Z2350 u38 38)⟩⟩,⟨⟨Z404,Z3620,Z404,Z404⟩,⟨Z995,(R Z4684 u124 124),Z995,Z995⟩,⟨(R Z1631 u64 64),Z5708,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u128 (R u108 Z2480 108) 128),Z7356,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z3839,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u85 Z1186 85),(R Z4855 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1889 101),Z6317,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7673,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3209 u118 118),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z755,Z4200,Z755,Z755⟩,⟨(R u91 Z1391 91),Z5104,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2188,Z6734,Z2188,Z2188⟩⟩,⟨⟨Z287,Z3456,Z287,Z287⟩,⟨Z884,Z4476,Z884,Z884⟩,⟨Z1534,Z5316,Z1534,Z1534⟩,⟨Z2383,(R (R Z7013 u54 54) u118 118),Z2383,Z2383⟩⟩,⟨⟨(R u74 Z497 74),Z3668,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1029,(R Z4751 u8 8),Z1029,Z1029⟩,⟨(R u128 Z1652 128),(R (R Z5942 u54 54) u118 118),(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u116 Z2582 116),Z7428,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z650,Z3876,Z650,Z650⟩,⟨(R Z1225 u8 8),Z4911,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1940 101),(R (R Z6390 u54 54) u118 118),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2939 121),Z7742,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 Z3306 128),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z775,Z4264,Z775,Z775⟩,⟨(R u91 Z1423 91),Z5136,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2271 108),Z6823,(R u108 Z2271 108),(R u108 Z2271 108)⟩⟩,⟨⟨Z334,Z3512,Z334,Z334⟩,⟨Z914,Z4540,Z914,Z914⟩,⟨Z1550,Z5401,Z1550,Z1550⟩,⟨Z2430,Z7118,Z2430,Z2430⟩⟩,⟨⟨(R u27 Z524 27),Z3721,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4769 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1760,(R (R Z6017 u54 54) u118 118),Z1760,Z1760⟩,⟨(R u116 Z2689 116),(R (R Z7465 u54 54) u118 118),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z686,(R Z3996 u8 8),Z686,Z686⟩,⟨Z1242,Z4972,Z1242,Z1242⟩,⟨(R (R Z2009 u99 99) u119 119),(R Z6497 u99 99),(R (R Z2009 u99 99) u119 119),(R (R Z2009 u99 99) u119 119)⟩,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3339,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z802 u8 8),Z4336,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u85 Z1488 85),Z5165,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u101 Z2310 101),(R (R Z6875 u54 54) u118 118),(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨Z388,Z3578,Z388,Z388⟩,⟨(R u27 Z941 27),Z4608,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1586 91),Z5511,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u128 Z2464 128),Z7297,(R u128 Z2464 128),(R u128 Z2464 128)⟩⟩,⟨⟨Z582,Z3775,Z582,Z582⟩,⟨Z1133,(R Z4805 u8 8),Z1133,Z1133⟩,⟨(R u108 Z1855 108),(R (R Z6157 u54 54) u118 118),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u55 Z2811 55),(R (R Z7554 u54 54) u118 118),(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨(R u74 Z710 74),Z4052,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5062,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2058,(R (R Z6559 u54 54) u118 118),Z2058,Z2058⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3179 u54 54) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z737,Z4148,Z737,Z737⟩,⟨(R u91 Z1378 91),Z5088,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R (R Z6661 u54 54) u118 118),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩⟩,⟨⟨Z190,Z3403,Z190,Z190⟩,⟨Z827,Z4424,Z827,Z827⟩,⟨Z1518,Z5192,Z1518,Z1518⟩,⟨(R Z2355 u38 38),Z6982,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨(R u1 Z424 1),Z3637,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1006,(R Z4700 u124 124),Z1006,Z1006⟩,⟨Z1640,Z5713,Z1640,Z1640⟩,⟨(R u57 Z2497 57),(R Z7364 u99 99),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u108 Z611 108),Z3858,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1202,(R Z4869 u8 8),Z1202,Z1202⟩,⟨(R u101 Z1894 101),Z6332,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2917 57),Z7691,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3240 128),Z35,Z35⟩,⟨Z760,Z4216,Z760,Z760⟩,⟨(R u27 Z1395 27),Z5108,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2222 u99 99),Z6765,(R Z2222 u99 99),(R Z2222 u99 99)⟩⟩,⟨⟨(R Z295 u69 69),Z3470,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z895,Z4492,Z895,Z895⟩,⟨Z1538,Z5333,Z1538,Z1538⟩,⟨Z2395,(R (R Z7065 u54 54) u118 118),Z2395,Z2395⟩⟩,⟨⟨(R u74 Z501 74),Z3691,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u116 Z1034 116),(R Z4755 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5988,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u55 Z2606 55),Z7438,(R u55 Z2606 55),(R u55 Z2606 55)⟩⟩,⟨⟨(R Z666 u69 69),Z3882,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1229,Z4926,Z1229,Z1229⟩,⟨(R u37 Z1960 37),Z6454,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2944 121),(R (R Z7756 u54 54) u118 118),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 (R Z3313 u124 124) 128),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z780,Z4280,Z780,Z780⟩,⟨(R Z1446 u124 124),Z5144,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R (R u108 Z2275 108) u124 124),(R Z6830 u99 99),(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩⟩,⟨⟨(R Z348 u69 69),Z3546,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z924,Z4556,Z924,Z924⟩,⟨(R u27 Z1558 27),Z5424,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2434,Z7131,Z2434,Z2434⟩⟩,⟨⟨(R u91 Z541 91),Z3743,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1106,(R Z4776 u8 8),Z1106,Z1106⟩,⟨Z1773,Z6044,Z1773,Z1773⟩,⟨(R u116 Z2696 116),(R Z7503 u99 99),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u74 Z698 74),(R Z4008 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1247,Z4987,Z1247,Z1247⟩,⟨(R Z2032 u38 38),(R (R Z6522 u54 54) u118 118),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z2980 121)⟩⟩,⟨⟨⟨Z161,Z3353,Z161,Z161⟩,⟨Z808,Z4356,Z808,Z808⟩,⟨Z1501,Z5172,Z1501,Z1501⟩,⟨(R u101 Z2317 101),(R Z6923 u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨Z392,Z3593,Z392,Z392⟩,⟨(R u91 Z967 91),Z4624,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1596 91),Z5545,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2468 108),Z7310,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R Z590 u44 44),Z3782,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1148,(R (R Z4810 u8 8) u124 124),Z1148,Z1148⟩,⟨(R u116 Z1860 116),Z6233,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u55 Z2817 55),(R Z7643 u99 99),(R u55 Z2817 55),(R u55 Z2817 55)⟩⟩,⟨⟨(R u74 Z714 74),Z4080,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1307,Z5066,Z1307,Z1307⟩,⟨Z2062,(R Z6571 u99 99),Z2062,Z2062⟩,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3184 u54 54) u64 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z744,Z4164,Z744,Z744⟩,⟨(R u91 Z1382 91),Z5095,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2155 108),(R (R Z6677 u54 54) u118 118),(R u108 Z2155 108),(R u108 Z2155 108)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3433,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z852 u21 21),Z4444,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1524,Z5240,Z1524,Z1524⟩,⟨Z2374,Z6993,Z2374,Z2374⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3644,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1016,Z4716,Z1016,Z1016⟩,⟨Z1644,(R Z5783 u124 124),Z1644,Z1644⟩,⟨Z2541,(R (R Z7385 u54 54) u118 118),Z2541,Z2541⟩⟩,⟨⟨Z625,Z3862,Z625,Z625⟩,⟨Z1208,(R Z4885 u8 8),Z1208,Z1208⟩,⟨(R u101 Z1899 101),(R (R Z6340 u54 54) u118 118),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2929 57),(R (R (R Z7702 u54 54) u99 99) u118 118),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 Z3292 128),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z765,Z4232,Z765,Z765⟩,⟨(R u27 Z1399 27),Z5113,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2254 108),Z6783,(R u108 Z2254 108),(R u108 Z2254 108)⟩⟩,⟨⟨Z300,Z3475,Z300,Z300⟩,⟨Z904,Z4508,Z904,Z904⟩,⟨Z1542,Z5353,Z1542,Z1542⟩,⟨Z2406,Z7074,Z2406,Z2406⟩⟩,⟨⟨(R u74 Z508 74),Z3707,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u85 Z1070 85),(R Z4759 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1712,(R Z5994 u99 99),Z1712,Z1712⟩,⟨(R u116 Z2674 116),Z7447,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z671,Z3922,Z671,Z671⟩,⟨Z1234,(R Z4934 u124 124),Z1234,Z1234⟩,⟨(R u55 (R u37 Z1970 37) 55),Z6464,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨(R u57 Z2948 57),(R (R (R Z7773 u54 54) u99 99) u118 118),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3317,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z787,Z4300,Z787,Z787⟩,⟨Z1470,Z5155,Z1470,Z1470⟩,⟨(R u37 Z2284 37),Z6842,(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩,⟨⟨Z380,Z3564,Z380,Z380⟩,⟨Z930,Z4572,Z930,Z930⟩,⟨(R u27 Z1565 27),Z5454,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2444,(R (R (R Z7142 u54 54) u99 99) u118 118),Z2444,Z2444⟩⟩,⟨⟨(R u91 Z550 91),Z3752,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1117 u21 21) u54 54),(R Z4783 u8 8),(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1791,(R (R Z6089 u54 54) u118 118),Z1791,Z1791⟩,⟨Z2700,Z7512,Z2700,Z2700⟩⟩,⟨⟨(R u74 Z702 74),(R Z4020 u8 8),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1251,Z5017,Z1251,Z1251⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z6536 u99 99),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z2999⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3373,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z814,Z4372,Z814,Z814⟩,⟨Z1505,Z5176,Z1505,Z1505⟩,⟨Z2329,Z6935,Z2329,Z2329⟩⟩,⟨⟨Z396,Z3603,Z396,Z396⟩,⟨(R u91 Z977 91),Z4644,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1608,(R Z5569 u124 124),Z1608,Z1608⟩,⟨(R u108 Z2472 108),Z7335,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3823,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u55 Z1158 55),(R Z4822 u8 8),(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6261,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u55 Z2825 55),(R (R Z7649 u54 54) u118 118),(R u55 Z2825 55),(R u55 Z2825 55)⟩⟩,⟨⟨Z721,Z4096,Z721,Z721⟩,⟨Z1344,Z5071,Z1344,Z1344⟩,⟨(R u57 Z2076 57),(R Z6582 u99 99),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3196 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z751,(R Z4180 u124 124),Z751,Z751⟩,⟨(R u91 Z1387 91),Z5100,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6721,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3443,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4460 u124 124),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1529,Z5273,Z1529,Z1529⟩,⟨Z2379,(R Z7001 u99 99),Z2379,Z2379⟩⟩,⟨⟨(R u74 Z488 74),Z3661,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u116 Z1025 116),(R Z4738 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u128 Z1648 128),(R Z5829 u124 124),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R (R Z2563 u52 52) u54 54),(R (R Z7408 u54 54) u118 118),(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨Z642,Z3868,Z642,Z642⟩,⟨Z1216,Z4904,Z1216,Z1216⟩,⟨(R u101 Z1933 101),Z6369,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u121 Z2933 121),(R Z7733 u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u128 Z3299 128),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z771,Z4248,Z771,Z771⟩,⟨(R u27 Z1403 27),Z5131,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2262 108),Z6801,(R u108 Z2262 108),(R u108 Z2262 108)⟩⟩,⟨⟨(R Z323 u8 8),Z3495,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z908,Z4524,Z908,Z908⟩,⟨Z1546,Z5380,Z1546,Z1546⟩,⟨Z2420,(R (R Z7092 u54 54) u118 118),Z2420,Z2420⟩⟩,⟨⟨Z512,Z3713,Z512,Z512⟩,⟨(R u85 Z1077 85),(R (R Z4765 u8 8) u124 124),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z1735 u38 38),Z6000,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2680 116),(R Z7455 u99 99),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z679,(R Z3980 u8 8),Z679,Z679⟩,⟨Z1238,Z4955,Z1238,Z1238⟩,⟨(R u55 (R u37 Z1974 37) 55),(R (R Z6483 u54 54) u118 118),(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨(R u57 Z2952 57),Z7803,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3327,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z796,Z4320,Z796,Z796⟩,⟨(R u85 Z1481 85),Z5161,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u37 Z2294 37),Z6857,(R u37 Z2294 37),(R u37 Z2294 37)⟩⟩,⟨⟨Z384,Z3570,Z384,Z384⟩,⟨Z934,Z4588,Z934,Z934⟩,⟨(R u27 Z1572 27),Z5479,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2460 u44 44) u64 64),Z7158,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨(R u91 Z558 91),Z3760,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1126 85),(R Z4792 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1825,Z6130,Z1825,Z1825⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7528 u54 54) u118 118),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z706,(R Z4036 u8 8),Z706,Z706⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5057,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2054,Z6546,Z2054,Z2054⟩,(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨⟨Z176,Z3380,Z176,Z176⟩,⟨Z819,Z4388,Z819,Z819⟩,⟨Z1509,Z5181,Z1509,Z1509⟩,⟨Z2341,Z6940,Z2341,Z2341⟩⟩,⟨⟨Z400,Z3616,Z400,Z400⟩,⟨Z985,(R Z4664 u124 124),Z985,Z985⟩,⟨Z1623,Z5613,Z1623,Z1623⟩,⟨Z2476,(R Z7344 u99 99),Z2476,Z2476⟩⟩,⟨⟨(R u74 Z603 74),Z3830,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u85 Z1176 85),(R Z4849 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1881 37),Z6304,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2859,(R (R (R Z7657 u54 54) u99 99) u118 118),Z2859,Z2859⟩⟩,⟨⟨Z727,(R Z4112 u124 124),Z727,Z727⟩,⟨Z1351,Z5077,Z1351,Z1351⟩,⟨Z2122,(R (R (R Z6591 u54 54) u99 99) u118 118),Z2122,Z2122⟩,(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3158,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z733,Z4136,Z733,Z733⟩,⟨(R u27 Z1365 27),(R Z5085 u124 124),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2143 u10 10) u44 44),(R (R Z6619 u54 54) u118 118),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩⟩,⟨⟨Z186,Z3388,Z186,Z186⟩,⟨Z824,Z4408,Z824,Z824⟩,⟨Z1515,Z5189,Z1515,Z1515⟩,⟨(R Z2351 u38 38),Z6972,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨Z405,Z3632,Z405,Z405⟩,⟨Z1000,Z4688,Z1000,Z1000⟩,⟨(R Z1632 u64 64),Z5710,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u128 Z2481 128),Z7357,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z608,Z3840,Z608,Z608⟩,⟨(R u85 Z1188 85),(R (R Z4856 u8 8) u124 124),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1890 101),Z6318,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u116 Z2904 116),(R (R Z7675 u54 54) u118 118),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u55 Z3225 55),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z757,Z4204,Z757,Z757⟩,⟨(R u91 Z1392 91),Z5105,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2193 u44 44),Z6738,(R Z2193 u44 44),(R Z2193 u44 44)⟩⟩,⟨⟨Z288,Z3460,Z288,Z288⟩,⟨Z887,Z4480,Z887,Z887⟩,⟨Z1535,Z5317,Z1535,Z1535⟩,⟨Z2388,(R (R Z7024 u54 54) u118 118),Z2388,Z2388⟩⟩,⟨⟨(R u74 Z498 74),Z3670,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u116 Z1030 116),(R Z4752 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1653,Z5970,Z1653,Z1653⟩,⟨(R u116 Z2583 116),(R (R Z7431 u54 54) u118 118),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z656,Z3879,Z656,Z656⟩,⟨(R Z1226 u8 8),Z4914,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z1957 u118 118),(R (R Z6391 u54 54) u118 118),(R Z1957 u118 118),(R Z1957 u118 118)⟩,⟨(R u121 Z2940 121),Z7743,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 Z3310 128),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z776,Z4268,Z776,Z776⟩,⟨(R u91 Z1425 91),Z5137,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R u108 Z2272 108) u124 124),Z6824,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩⟩,⟨⟨Z343,Z3514,Z343,Z343⟩,⟨Z918,(R Z4544 u124 124),Z918,Z918⟩,⟨Z1552,Z5418,Z1552,Z1552⟩,⟨Z2431,(R (R Z7125 u54 54) u118 118),Z2431,Z2431⟩⟩,⟨⟨(R u27 Z528 27),Z3722,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4771 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1761,(R (R Z6018 u54 54) u118 118),Z1761,Z1761⟩,⟨(R u116 Z2692 116),(R (R Z7476 u54 54) u118 118),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z687,(R Z4000 u8 8),Z687,Z687⟩,⟨Z1243,Z4975,Z1243,Z1243⟩,⟨Z2011,Z6501,Z2011,Z2011⟩,(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3341,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z803 u8 8),Z4344,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u85 Z1493 85),(R Z5169 u124 124),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2311 101),(R (R Z6898 u54 54) u118 118),(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨Z389,Z3579,Z389,Z389⟩,⟨(R u27 Z945 27),(R Z4612 u124 124),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1590 91),Z5514,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2465,(R Z7298 u99 99),Z2465,Z2465⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3776,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1135,(R Z4806 u8 8),Z1135,Z1135⟩,⟨(R u116 Z1856 116),(R (R Z6158 u54 54) u118 118),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u55 Z2813 55),(R (R Z7558 u54 54) u118 118),(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨Z711,Z4056,Z711,Z711⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5063,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2059,(R (R Z6560 u54 54) u118 118),Z2059,Z2059⟩,(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3180 u54 54) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z738,Z4152,Z738,Z738⟩,⟨(R u91 Z1379 91),Z5089,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u74 Z2150 74),(R (R Z6662 u54 54) u118 118),(R u74 Z2150 74),(R u74 Z2150 74)⟩⟩,⟨⟨Z191,Z3408,Z191,Z191⟩,⟨Z828,Z4428,Z828,Z828⟩,⟨Z1519,Z5198,Z1519,Z1519⟩,⟨Z2356,(R Z6983 u99 99),Z2356,Z2356⟩⟩,⟨⟨(R Z429 u10 10),Z3639,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1011 u52 52),Z4704,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u128 Z1641 128),(R Z5714 u124 124),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u121 Z2516 121),(R (R (R Z7367 u54 54) u99 99) u118 118),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z618,Z3859,Z618,Z618⟩,⟨Z1203,(R Z4874 u8 8),Z1203,Z1203⟩,⟨(R u101 Z1895 101),(R (R Z6337 u54 54) u118 118),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2923 57),(R (R Z7694 u54 54) u118 118),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z3241 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z761,Z4220,Z761,Z761⟩,⟨(R u27 Z1396 27),Z5109,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2250 108),Z6771,(R u108 Z2250 108),(R u108 Z2250 108)⟩⟩,⟨⟨(R Z296 u69 69),Z3471,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z896,Z4496,Z896,Z896⟩,⟨Z1539,Z5336,Z1539,Z1539⟩,⟨Z2401,Z7068,Z2401,Z2401⟩⟩,⟨⟨(R u74 Z504 74),Z3692,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u116 Z1035 116),(R Z4756 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5990,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u55 Z2613 55),(R (R Z7441 u54 54) u118 118),(R u55 Z2613 55),(R u55 Z2613 55)⟩⟩,⟨⟨(R Z668 u69 69),Z3883,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1230,Z4927,Z1230,Z1230⟩,⟨(R u55 (R u37 Z1961 37) 55),Z6456,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨(R u121 Z2945 121),(R (R Z7760 u54 54) u118 118),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨Z88,(R u128 Z3314 128),Z88,Z88⟩,⟨Z781,Z4288,Z781,Z781⟩,⟨Z1447,Z5148,Z1447,Z1447⟩,⟨Z2276,Z6833,Z2276,Z2276⟩⟩,⟨⟨(R Z349 u69 69),Z3547,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z925,Z4560,Z925,Z925⟩,⟨(R u27 Z1559 27),Z5427,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2435,Z7132,Z2435,Z2435⟩⟩,⟨⟨(R u91 Z544 91),Z3746,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1107,(R Z4777 u8 8),Z1107,Z1107⟩,⟨Z1786,Z6060,Z1786,Z1786⟩,⟨(R (R u116 Z2697 116) u124 124),Z7504,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z699,(R Z4009 u8 8),Z699,Z699⟩,⟨Z1248,Z5002,Z1248,Z1248⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6523 u54 54) u118 118),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3355,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z809,(R Z4360 u124 124),Z809,Z809⟩,⟨Z1502,Z5173,Z1502,Z1502⟩,⟨(R u101 Z2320 101),Z6924,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨Z393,Z3596,Z393,Z393⟩,⟨(R u91 Z970 91),Z4628,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1597 91),Z5547,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u128 Z2469 128),Z7312,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3783,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1154,(R Z4811 u8 8),Z1154,Z1154⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6245,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u55 Z2819 55),Z7644,(R u55 Z2819 55),(R u55 Z2819 55)⟩⟩,⟨⟨(R u74 Z715 74),Z4084,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1329,Z5067,Z1329,Z1329⟩,⟨Z2063,(R Z6572 u99 99),Z2063,Z2063⟩,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3187 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z745,Z4168,Z745,Z745⟩,⟨(R u91 Z1383 91),Z5096,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R (R Z6678 u54 54) u118 118),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3437,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u65 Z859 65),Z4448,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1526,Z5258,Z1526,Z1526⟩,⟨Z2376,Z6995,Z2376,Z2376⟩⟩,⟨⟨(R u65 Z443 65),Z3645,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1018,(R Z4724 u124 124),Z1018,Z1018⟩,⟨(R u128 Z1645 128),Z5784,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2551,(R (R Z7389 u54 54) u118 118),Z2551,Z2551⟩⟩,⟨⟨Z631,Z3863,Z631,Z631⟩,⟨Z1210,(R (R Z4886 u8 8) u124 124),Z1210,Z1210⟩,⟨(R u101 Z1901 101),Z6362,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2930 121),(R (R Z7709 u54 54) u118 118),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 Z3293 128),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z766,Z4236,Z766,Z766⟩,⟨(R u27 Z1400 27),Z5114,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2256 108),(R Z6784 u99 99),(R u108 Z2256 108),(R u108 Z2256 108)⟩⟩,⟨⟨Z317,Z3479,Z317,Z317⟩,⟨Z905,Z4512,Z905,Z905⟩,⟨Z1543,Z5363,Z1543,Z1543⟩,⟨Z2414,(R (R Z7079 u54 54) u118 118),Z2414,Z2414⟩⟩,⟨⟨(R u74 Z509 74),Z3708,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u85 Z1072 85),(R Z4761 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1726,(R Z5996 u99 99),Z1726,Z1726⟩,⟨(R u116 Z2676 116),Z7448,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z673,Z3930,Z673,Z673⟩,⟨Z1235,Z4937,Z1235,Z1235⟩,⟨(R u37 Z1971 37),Z6472,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2949 57),(R Z7782 u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3319,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z789,(R Z4304 u124 124),Z789,Z789⟩,⟨(R Z1473 u21 21),Z5156,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u37 Z2285 37),Z6843,(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨Z381,Z3566,Z381,Z381⟩,⟨Z931,Z4576,Z931,Z931⟩,⟨(R u27 Z1566 27),Z5460,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2450,Z7146,Z2450,Z2450⟩⟩,⟨⟨(R u91 Z554 91),Z3754,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1122 85),(R Z4786 u8 8),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1818,(R (R Z6090 u54 54) u118 118),Z1818,Z1818⟩,⟨(R u55 (R u37 Z2712 37) 55),(R (R Z7519 u54 54) u118 118),(R u55 (R u37 Z2712 37) 55),(R u55 (R u37 Z2712 37) 55)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4024 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1252,Z5038,Z1252,Z1252⟩,⟨Z2050,Z6538,Z2050,Z2050⟩,(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3375,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z815,Z4376,Z815,Z815⟩,⟨Z1506,Z5177,Z1506,Z1506⟩,⟨Z2330,Z6936,Z2330,Z2330⟩⟩,⟨⟨Z397,Z3613,Z397,Z397⟩,⟨(R u91 Z979 91),Z4648,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1614,(R Z5581 u124 124),Z1614,Z1614⟩,⟨(R u128 (R u108 Z2473 108) 128),Z7338,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩⟩,⟨⟨Z596,Z3824,Z596,Z596⟩,⟨(R u55 Z1167 55),(R Z4827 u8 8),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u37 Z1878 37),Z6273,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u55 Z2829 55),(R Z7652 u99 99),(R u55 Z2829 55),(R u55 Z2829 55)⟩⟩,⟨⟨Z724,Z4100,Z724,Z724⟩,⟨(R u74 Z1345 74),Z5072,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u121 Z2093 121),(R Z6584 u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3197 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z752,Z4184,Z752,Z752⟩,⟨(R u91 Z1388 91),Z5101,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u74 Z2161 74),(R Z6722 u99 99),(R u74 Z2161 74),(R u74 Z2161 74)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3445,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u65 Z872 65),Z4464,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1531,Z5294,Z1531,Z1531⟩,⟨Z2380,(R Z7003 u99 99),Z2380,Z2380⟩⟩,⟨⟨(R u74 Z489 74),Z3663,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1026,(R Z4740 u8 8),Z1026,Z1026⟩,⟨Z1649,Z5841,Z1649,Z1649⟩,⟨(R u116 Z2570 116),Z7424,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z643,Z3873,Z643,Z643⟩,⟨Z1219,Z4905,Z1219,Z1219⟩,⟨(R u101 Z1935 101),Z6378,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2934 121),(R Z7735 u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 Z3300 128),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z772,Z4252,Z772,Z772⟩,⟨(R u27 Z1404 27),Z5132,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2264 108),(R (R Z6803 u54 54) u118 118),(R u108 Z2264 108),(R u108 Z2264 108)⟩⟩,⟨⟨(R Z324 u8 8),Z3508,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z909,Z4528,Z909,Z909⟩,⟨Z1547,Z5383,Z1547,Z1547⟩,⟨Z2425,Z7108,Z2425,Z2425⟩⟩,⟨⟨(R u27 Z515 27),Z3716,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u85 Z1079 85),(R Z4766 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1736,Z6006,Z1736,Z1736⟩,⟨(R u116 Z2683 116),(R (R (R Z7458 u54 54) u99 99) u118 118),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z680,(R Z3984 u8 8),Z680,Z680⟩,⟨Z1239,Z4962,Z1239,Z1239⟩,⟨(R u101 Z1986 101),(R (R Z6484 u54 54) u118 118),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2953 57),(R (R Z7805 u54 54) u118 118),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3331,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z798 u8 8),Z4324,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u85 Z1482 85),(R Z5162 u124 124),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u37 Z2296 37),(R (R Z6860 u54 54) u118 118),(R u37 Z2296 37),(R u37 Z2296 37)⟩⟩,⟨⟨Z385,Z3572,Z385,Z385⟩,⟨Z935,Z4596,Z935,Z935⟩,⟨(R u91 Z1580 91),Z5490,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R Z7160 u54 54) u118 118),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z560,Z3762,Z560,Z560⟩,⟨(R u85 Z1127 85),(R Z4795 u8 8),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1831,(R Z6134 u99 99),Z1831,Z1831⟩,⟨(R u55 Z2807 55),(R (R (R Z7536 u54 54) u99 99) u118 118),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z707,(R (R Z4040 u8 8) u124 124),Z707,Z707⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5058,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2055,Z6548,Z2055,Z2055⟩,(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨⟨Z179,Z3382,Z179,Z179⟩,⟨Z820,Z4392,Z820,Z820⟩,⟨Z1510,Z5182,Z1510,Z1510⟩,⟨Z2342,Z6941,Z2342,Z2342⟩⟩,⟨⟨Z401,Z3617,Z401,Z401⟩,⟨Z989,Z4668,Z989,Z989⟩,⟨(R Z1628 u64 64),Z5634,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u128 Z2477 128),Z7347,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z3833,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u85 Z1177 85),(R Z4851 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1885 37),Z6305,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u55 Z2869 55),Z7661,(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨Z728,Z4116,Z728,Z728⟩,⟨(R u74 Z1352 74),Z5078,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2134,(R (R (R Z6592 u54 54) u99 99) u118 118),Z2134,Z2134⟩,(R u121 Z3138 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41596 ok41596)
