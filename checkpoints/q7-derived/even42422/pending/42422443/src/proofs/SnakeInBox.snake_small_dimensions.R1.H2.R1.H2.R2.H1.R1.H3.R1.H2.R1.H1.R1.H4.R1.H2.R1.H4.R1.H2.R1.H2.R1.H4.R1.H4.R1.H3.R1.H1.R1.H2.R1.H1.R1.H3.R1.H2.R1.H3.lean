import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s33793 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889525345) (lf 7969660050658608447502) (lf 57349)) (node (lf 1008911880453062808) (lf 1144000076588236828) (lf 1071986469256413288) (lf 1008911880453062808)) (node (lf 4362592315) (lf 138553498501216) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 135805256433768) (lf 6913040483) (lf 6913040483))) (node (node (lf 110512261243017) (lf 3178785) (lf 8781388850795878055956) (lf 110512261243017)) (node (lf 128105521160357) (lf 1144021519816441908) (lf 128105521160357) (lf 128105521160357)) (node (lf 5973286983) (lf 7895918118056491204636) (lf 5973286983) (lf 5973286983)) (node (lf 108807751488355205353373736) (lf 972854494453497864) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5838725143) (lf 3293535) (lf 7969732118148251156512) (lf 5838725143)) (node (lf 96218744414351) (lf 123154631360608) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441649815) (lf 8486276985408123666472) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023669) (lf 936857583271591944) (lf 2023669) (lf 2023669))) (node (node (lf 10537361549) (lf 13087653934) (lf 1062946280491581482) (lf 10537361549)) (node (lf 1564823) (lf 116558836432926) (lf 1564823) (lf 1564823)) (node (lf 16846119067) (lf 1026930673720262728) (lf 16846119067) (lf 16846119067)) (node (lf 16980599019) (lf 114359947853856) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1335435) (lf 141304224751841) (lf 1062937482519379982) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 1144001176099864606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 6198817661073102192664) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132901) (lf 135803645984800) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1171471) (lf 3309867) (lf 8781541973183208931348) (lf 1171471)) (node (lf 1342104577880973346) (lf 1026926277485690944) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 128107668971721) (lf 7822257242551085383708) (lf 128107668971721) (lf 128107668971721)) (node (lf 1117020815994978472) (lf 6272559592575707807752) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 48930482233353) (lf 3309929) (lf 936857584882204704) (lf 48930482233353)) (node (lf 62126769446959) (lf 126456924340326) (lf 62126769446959) (lf 62126769446959)) (node (lf 48934106505241) (lf 9150593959243499175976) (lf 48934106505241) (lf 48934106505241)) (node (lf 8389599349) (lf 8781650052977196253192) (lf 8389599349) (lf 8389599349))) (node (node (lf 52228882915343) (lf 15302418532) (lf 1044949474571255856) (lf 52228882915343)) (node (lf 8120639513) (lf 125355600674856) (lf 8120639513) (lf 8120639513)) (node (lf 1826911) (lf 1135030259722092640) (lf 1826911) (lf 1826911)) (node (lf 17249050875) (lf 1153011673956614180) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 8560181040999756775438) (lf 10000375941)) (node (lf 6912548903) (lf 1135001673426501676) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744801) (lf 783709905562746904) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608413863) (lf 118761215909976) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403111059) (lf 3440955) (lf 6493974574551758274586) (lf 10403111059)) (node (lf 97318390292621) (lf 109960491827272) (lf 97318390292621) (lf 97318390292621)) (node (lf 15034097864) (lf 9371954881531346681884) (lf 15034097864) (lf 15034097864)) (node (lf 138554371817644) (lf 1062934183581794312) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 119307817394313) (lf 3408249) (lf 1062977066146529312) (lf 119307817394313)) (node (lf 434227) (lf 85772107743256) (lf 434227) (lf 434227)) (node (lf 119311441764553) (lf 9150485875051465343020) (lf 119311441764553) (lf 119311441764553)) (node (lf 16443547829) (lf 1044913188271620110) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140627843104918) (lf 864774700667502616) (lf 1153051258791133232) (lf 8191210140627843104918)) (node (lf 12819325099) (lf 105564793733166) (lf 12819325099) (lf 12819325099)) (node (lf 1008928926708973726) (lf 666607519627640840) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70927023726655) (lf 1153018271026380848) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 13355901063) (lf 3227925) (lf 8559982885914686996500) (lf 13355901063)) (node (lf 57727649128457) (lf 878307492533633076) (lf 57727649128457) (lf 57727649128457)) (node (lf 6778691657) (lf 8265105198911463276568) (lf 6778691657) (lf 6778691657)) (node (lf 66527500755017) (lf 1153057309192093790) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 86321931657349) (lf 3260743) (lf 8191147086930162090010) (lf 86321931657349)) (node (lf 130303739076749) (lf 1135023667417153620) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564368595) (lf 7896107270340352737310) (lf 14564368595) (lf 14564368595)) (node (lf 139654017663206) (lf 8781388844198808289288) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 102815008792731) (lf 3408255) (lf 1071971071530221604) (lf 102815008792731)) (node (lf 16443154597) (lf 139648178307096) (lf 16443154597) (lf 16443154597)) (node (lf 123709622395033) (lf 9150485876150976970798) (lf 123709622395033) (lf 123709622395033)) (node (lf 113643749955258445145505848) (lf 720660612170121242) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10625756967207516225564) (lf 711654512359882780) (lf 129757271949406) (lf 10625756967207516225564)) (node (lf 16980074653) (lf 123158724870216) (lf 16980074653) (lf 16980074653)) (node (lf 123710025179297) (lf 135800424595488) (lf 123710025179297) (lf 123710025179297)) (node (lf 9445881518900173848766) (lf 129756868739160) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 286739) (lf 70926621089857) (lf 5903651735997144842254) (lf 286739)) (node (lf 11476967587) (lf 810734803673841694) (lf 11476967587) (lf 11476967587)) (node (lf 4228341807) (lf 138553766936676) (lf 4228341807) (lf 4228341807)) (node (lf 15772475619) (lf 135805659086958) (lf 15772475619) (lf 15772475619))) (node (node (lf 7379454317793297612932) (lf 3178789) (lf 8560054943508725055508) (lf 7379454317793297612932)) (node (lf 128104984289417) (lf 963872584167505978) (lf 128104984289417) (lf 128104984289417)) (node (lf 48933166964745) (lf 9371657643955939688476) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835915977) (lf 1071933686255829000) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14429659287) (lf 3440993) (lf 936842191719186464) (lf 14429659287)) (node (lf 131404458745999) (lf 1135030264486920288) (lf 131404458745999) (lf 131404458745999)) (node (lf 9076798002144061571222) (lf 7379508369780556333096) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007219) (lf 8781541966586139164680) (lf 2007219) (lf 2007219))) (node (node (lf 10805813397) (lf 13087752250) (lf 129756332113962) (lf 10805813397)) (node (lf 2023575) (lf 10604118046) (lf 2023575) (lf 2023575)) (node (lf 16980336853) (lf 1144024264971518024) (lf 16980336853) (lf 16980336853)) (node (lf 17114816699) (lf 129753110642720) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1597603) (lf 1157564759124410592) (lf 1062939681542668302) (lf 1597603)) (node (lf 125905692598437) (lf 1026927928699289640) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581121) (lf 8412426949922274918424) (lf 1581121) (lf 1581121)) (node (lf 1062977070778040484) (lf 1153019921635999776) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 148437157003279) (lf 3309873) (lf 129756331933716) (lf 148437157003279)) (node (lf 129205167038635) (lf 107215269527616) (lf 129205167038635) (lf 129205167038635)) (node (lf 1044953874766045382) (lf 9297996768450533867548) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15906726059) (lf 7969660047360073564168) (lf 15906726059) (lf 15906726059))) (node (node (lf 84628054252200188107194376) (lf 3244399) (lf 972891879459455008) (lf 84628054252200188107194376)) (node (lf 11216124826914795126824) (lf 1144040758518464614) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 53332287332377) (lf 1035920280788975656) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389566565) (lf 1153051256106778632) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521357615247) (lf 1597552) (lf 8191327243009885143088) (lf 88521357615247)) (node (lf 16711622837) (lf 102266124582956) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 9372081019704308629600) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719085) (lf 972870987396349994) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1006706695) (lf 3227913) (lf 129756331884558) (lf 1006706695)) (node (lf 11342766215) (lf 954870335063883822) (lf 11342766215) (lf 11342766215)) (node (lf 17248559281) (lf 7822284261949826400280) (lf 17248559281) (lf 17248559281)) (node (lf 9076870068535266394278) (lf 135805256990824) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 15944596496403) (lf 3440961) (lf 8191075029336124031002) (lf 15944596496403)) (node (lf 130303739125925) (lf 1144024265844047944) (lf 130303739125925) (lf 130303739125925)) (node (lf 15034097864) (lf 1116978477548830748) (lf 15034097864) (lf 15034097864)) (node (lf 69826572574823) (lf 936836692550352904) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7969714099905612644488) (lf 3506553) (lf 6494019616045590200356) (lf 7969714099905612644488)) (node (lf 1466531) (lf 95667712540696) (lf 1466531) (lf 1466531)) (node (lf 136904298930391) (lf 9298113870836938735660) (lf 136904298930391) (lf 136904298930391)) (node (lf 974951) (lf 720657313635237908) (lf 974951) (lf 974951))) (node (node (lf 1318945) (lf 963853892469833752) (lf 129756332343366) (lf 1318945)) (node (lf 16845856923) (lf 138550143057966) (lf 16845856923) (lf 16845856923)) (node (lf 1843297) (lf 114361222889480) (lf 1843297) (lf 1843297)) (node (lf 141304358985967) (lf 1044943974597197894) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 9740061028098481635332) (lf 3408153) (lf 6493974571253223391252) (lf 9740061028098481635332)) (node (lf 89464347826474012186542088) (lf 1008905281906409524) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1468229559387750471) (lf 9371909843336049639448) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 62129454227529) (lf 130857722863726) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 117108257235077) (lf 3375445) (lf 1062958374045925402) (lf 117108257235077)) (node (lf 26941189349391) (lf 1026938372113596502) (lf 26941189349391) (lf 26941189349391)) (node (lf 134704738771093) (lf 8412679154799943008286) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144045712696983726) (lf 7969759126551875895304) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 8043492070650799079562) (lf 3309953) (lf 1062968270321811492) (lf 8043492070650799079562)) (node (lf 466983) (lf 95667980976156) (lf 466983) (lf 466983)) (node (lf 8265118743802991411352) (lf 1008911877164236864) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 141303956185273) (lf 891797398010511386) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 123705863954589) (lf 900805696709787676) (lf 1153049061915361384) (lf 123705863954589)) (node (lf 12953428125) (lf 136352864600136) (lf 12953428125) (lf 12953428125)) (node (lf 15101272273) (lf 135801095684138) (lf 15101272273) (lf 15101272273)) (node (lf 70927023841393) (lf 129757271392350) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1204357) (lf 116061638510494949099438144) (lf 1062934183984447502) (lf 1204357)) (node (lf 15235113123) (lf 963857191004717086) (lf 15235113123) (lf 15235113123)) (node (lf 8523341871) (lf 17046683760) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 972875935332892686) (lf 1876069) (lf 1876069))) (node (node (lf 1171595) (lf 3309861) (lf 7969786154746709934100) (lf 1171595)) (node (lf 8560081976655523119240) (lf 1116994971498381370) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7047028745) (lf 7895963154052764991516) (lf 7047028745) (lf 7047028745)) (node (lf 136904835899561) (lf 6493893499862860808200) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429708439) (lf 3457381) (lf 7305703374689027883040) (lf 14429708439)) (node (lf 8781505959783715651726) (lf 125353654616164) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1777753) (lf 8412616109902717845544) (lf 1777753) (lf 1777753)) (node (lf 2056419) (lf 129756331835400) (lf 2056419) (lf 2056419))) (node (node (lf 10537312397) (lf 13423370312) (lf 8781650071668893925418) (lf 10537312397)) (node (lf 3825639465) (lf 94569274638376) (lf 3825639465) (lf 3825639465)) (node (lf 15101239453) (lf 9150611998930776129622) (lf 15101239453) (lf 15101239453)) (node (lf 2072701) (lf 792723703766319140) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483101701) (lf 1157564758855778496) (lf 8560054940210190172174) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 1116999921246863400) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806208975238511067168) (lf 8412471985918548705304) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1892455) (lf 129754385907748) (lf 1892455) (lf 1892455))) (node (node (lf 95667109314694) (lf 3473717) (lf 8781623037976501747732) (lf 95667109314694)) (node (lf 6862972516324592599178) (lf 1135014321366990912) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8560262142083443769480) (lf 9150485866255372320796) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772442795) (lf 8781316786604770230280) (lf 15772442795) (lf 15772442795))) (node (node (lf 119307817394327) (lf 3342703) (lf 1071971071261786144) (lf 119307817394327)) (node (lf 97318524526761) (lf 138547794247792) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332287234073) (lf 1144006672785473576) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980582645) (lf 720654015100354574) (lf 16980582645) (lf 16980582645))) (node (node (lf 87421577519247) (lf 16913031292) (lf 9445705840024416354352) (lf 87421577519247)) (node (lf 12416524441) (lf 117659287601196) (lf 12416524441) (lf 12416524441)) (node (lf 12913288357932668993566) (lf 9372063007504822370404) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 17249050861) (lf 1153014972491497514) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 4764852231) (lf 3162383) (lf 1062971567380348942) (lf 4764852231)) (node (lf 11745419399) (lf 1026927929101942830) (lf 11745419399) (lf 11745419399)) (node (lf 141300197695649) (lf 8265042148516679974936) (lf 141300197695649) (lf 141300197695649)) (node (lf 1908841) (lf 16577822928) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 3195205) (lf 9445453626350655242266) (lf 46732801155093)) (node (lf 11879686309) (lf 1026937272601968724) (lf 11879686309) (lf 11879686309)) (node (lf 14698586323) (lf 9372080982320913285148) (lf 14698586323) (lf 14698586323)) (node (lf 1648386740367253606) (lf 1062937482116726792) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 7969822190145161560200) (lf 3375485) (lf 1062946280088928292) (lf 7969822190145161560200)) (node (lf 64324987297813) (lf 109961363914776) (lf 64324987297813) (lf 64324987297813)) (node (lf 136903762043033) (lf 1035922479812231212) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023655) (lf 891794099475628052) (lf 2023655) (lf 2023655))) (node (node (lf 35736342749209) (lf 1035935126880305176) (lf 1062971571138445382) (lf 35736342749209)) (node (lf 12953542837) (lf 136351925076026) (lf 12953542837) (lf 12953542837)) (node (lf 70925010280481) (lf 129754385678344) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304358887615) (lf 118761215590488) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 9740205152083657170950) (lf 3195163) (lf 8560009907512451268628) (lf 9740205152083657170950)) (node (lf 92919941079177) (lf 1035935128759353396) (lf 92919941079177) (lf 92919941079177)) (node (lf 127007083520135) (lf 9298167903037351002136) (lf 127007083520135) (lf 127007083520135)) (node (lf 57731139051561) (lf 666609719791747080) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7822122132367603810436) (lf 3490135) (lf 129756331982874) (lf 7822122132367603810436)) (node (lf 97318524510375) (lf 117660831318102) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232775721043) (lf 1134993975838375966) (lf 52232775721043) (lf 52232775721043)) (node (lf 70926084153393) (lf 9445498652451324379144) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1286173) (lf 13087506460) (lf 1062971568856743972) (lf 1286173)) (node (lf 1564857) (lf 123155772080156) (lf 1564857) (lf 1564857)) (node (lf 1827035) (lf 1116998268758130752) (lf 1827035) (lf 1827035)) (node (lf 9445854497302812229816) (lf 1044919785341386778) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 106113677893785) (lf 1026906486276390940) (lf 1062971572346404952) (lf 106113677893785)) (node (lf 16980025517) (lf 138552693194836) (lf 16980025517) (lf 16980025517)) (node (lf 15101206689) (lf 135802974732358) (lf 15101206689) (lf 15101206689)) (node (lf 70927023808609) (lf 1071984264059142248) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1204359) (lf 141304359002305) (lf 936836692953006094) (lf 1204359)) (node (lf 55528357437477) (lf 107212987826206) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575583) (lf 5829873772398985314328) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132963) (lf 972875935735545876) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 85771370446980) (lf 3162411) (lf 8781442893991406600212) (lf 85771370446980)) (node (lf 1400875) (lf 954870336271843392) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 9297915703657241051164) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117020816129425576) (lf 1062927586511929352) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 48929945346057) (lf 3424615) (lf 8560081971703559094304) (lf 48929945346057)) (node (lf 26941189365801) (lf 1135032463510175844) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332287348809) (lf 8265105207707556298792) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859763) (lf 8560262102494514708488) (lf 1859763) (lf 1859763))) (node (node (lf 1302559) (lf 14362894422) (lf 8781541988576371720240) (lf 1302559)) (node (lf 4362543129) (lf 109962437656616) (lf 4362543129) (lf 4362543129)) (node (lf 123159933780124) (lf 1117010363386036310) (lf 123159933780124) (lf 123159933780124)) (node (lf 208915598884980) (lf 999889286625738788) (lf 208915598884980) (lf 208915598884980)))) (node (node (node (lf 303109) (lf 3227907) (lf 8560081961807954444302) (lf 303109)) (node (lf 8412526040113556504708) (lf 878300894926897196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575601) (lf 7084333434206809341976) (lf 12953575601) (lf 12953575601)) (node (lf 131407277777123) (lf 135803646296134) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1812111379) (lf 3408183) (lf 1062977065341222932) (lf 1812111379)) (node (lf 1417261) (lf 1008916277022687304) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 8265105201110486532124) (lf 1925339) (lf 1925339)) (node (lf 130307900350637) (lf 6493947543058389352456) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 101715094446217) (lf 3359091) (lf 8781623044573571514400) (lf 101715094446217)) (node (lf 864788446912544936) (lf 1135043454868357240) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 103971162662587912732344344) (lf 7896044227642150830124) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980549861) (lf 891790800940744718) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606218043535) (lf 783709907374686232) (lf 9445732861622180626480) (lf 122606218043535)) (node (lf 34638576050203) (lf 136350985551916) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862815) (lf 1144050653250650224) (lf 140202833862815) (lf 140202833862815)) (node (lf 2072821) (lf 999895883695505456) (lf 2072821) (lf 2072821)))) (node (node (node (lf 13355786375) (lf 3293455) (lf 1153051256509431822) (lf 13355786375)) (node (lf 57727112241161) (lf 107214061568046) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728707) (lf 9371846792941266337816) (lf 1728707) (lf 1728707)) (node (lf 57731273498665) (lf 1153040263876182104) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 83418980840614172431630340) (lf 3342661) (lf 1062939682347974682) (lf 83418980840614172431630340)) (node (lf 15906250925) (lf 116557561593940) (lf 15906250925) (lf 15906250925)) (node (lf 8043744303020015894674) (lf 7822194193255813709854) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773485287) (lf 936838891573641224) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1270031589472165906) (lf 3473789) (lf 972891879727890468) (lf 1270031589472165906)) (node (lf 12416622757) (lf 125354526933016) (lf 12416622757) (lf 12416622757)) (node (lf 136903762026697) (lf 9372062976718496792620) (lf 136903762026697) (lf 136903762026697)) (node (lf 113643749955258445950943320) (lf 1044916486806503444) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 53330676293661) (lf 1134990678310223896) (lf 129756869296216) (lf 53330676293661)) (node (lf 12550840493) (lf 136352327729216) (lf 12550840493) (lf 12550840493)) (node (lf 17248821471) (lf 135799619289108) (lf 17248821471) (lf 17248821471)) (node (lf 140203773386943) (lf 130855843496046) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 110512261111943) (lf 3326235) (lf 936838892378947604) (lf 110512261111943)) (node (lf 101716705222821) (lf 1116999922052169780) (lf 101716705222821) (lf 101716705222821)) (node (lf 1035937878814244998) (lf 1035911484695953432) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500509225) (lf 765688911594078216) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7822230220957885309060) (lf 3162463) (lf 8781650062872800903194) (lf 7822230220957885309060)) (node (lf 131403519221927) (lf 1144031962425442390) (lf 131403519221927) (lf 131403519221927)) (node (lf 103367511405016791359471638) (lf 7379472340983537303592) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1657395039200673840) (lf 8560081958509419560968) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 86322065875085) (lf 13087604776) (lf 936845490925207594) (lf 86322065875085)) (node (lf 1564851) (lf 92369580261406) (lf 1564851) (lf 1564851)) (node (lf 14967070931) (lf 8265105225299742343240) (lf 14967070931) (lf 14967070931)) (node (lf 8523849851) (lf 738678309214519328) (lf 8523849851) (lf 8523849851))) (node (node (lf 1008894837821505688) (lf 1116978478823964700) (lf 1062977070307278942) (lf 1008894837821505688)) (node (lf 1135012671697289372) (lf 138552827412566) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 141302345441441) (lf 135804182691928) (lf 141302345441441) (lf 141302345441441)) (node (lf 70927023611969) (lf 1153052355886841966) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 286725) (lf 70926889525313) (lf 8559955861018387841038) (lf 286725)) (node (lf 1335331) (lf 756691608145297438) (lf 1153051262549229672) (lf 1335331)) (node (lf 4362592303) (lf 139653010145376) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 15839158412) (lf 15504023779) (lf 15504023779))) (node (node (lf 756688309476966532) (lf 3211553) (lf 6494019607249497178132) (lf 756688309476966532)) (node (lf 128104447385737) (lf 864793392365174842) (lf 128104447385737) (lf 128104447385737)) (node (lf 7047028807) (lf 8264852999531353325596) (lf 7047028807) (lf 7047028807)) (node (lf 136904835916005) (lf 999876092217769992) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10268893331) (lf 3318163) (lf 8560027928508030550048) (lf 10268893331)) (node (lf 105015105904783) (lf 123158389456992) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609976631495) (lf 9297933724652820332584) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056437) (lf 7969885227341442498568) (lf 2056437) (lf 2056437))) (node (node (lf 1286299) (lf 12080734260) (lf 9445525692740786323498) (lf 1286299)) (node (lf 2023615) (lf 117658348077086) (lf 2023615) (lf 2023615)) (node (lf 15101288661) (lf 9150611991234194735176) (lf 15101288661) (lf 15101288661)) (node (lf 16980598971) (lf 972865489838211104) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597579) (lf 141304224751809) (lf 9445453619753585475598) (lf 1597579)) (node (lf 95119098552483) (lf 878296496611885096) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819226783) (lf 6420178589958019465240) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079461) (lf 972875936540852256) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1215997190170861574) (lf 3326251) (lf 972891878654148628) (lf 1215997190170861574)) (node (lf 96218878664867) (lf 1026927930309902400) (lf 96218878664867) (lf 96218878664867)) (node (lf 119311039013001) (lf 8486340029205837201436) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040960235) (lf 6493920521460625080328) (lf 16040960235) (lf 16040960235))) (node (node (lf 84628054252200188107210772) (lf 3342697) (lf 7969885240535582031904) (lf 84628054252200188107210772)) (node (lf 62125695672361) (lf 1117019160754192486) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882073) (lf 8486529186987256873000) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121131109) (lf 1062977064535916552) (lf 8121131109) (lf 8121131109))) (node (node (lf 86441664369572614550798358) (lf 15436177510) (lf 129756332163120) (lf 86441664369572614550798358)) (node (lf 12953526453) (lf 11275206696) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 1144037459111051360) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980599021) (lf 792727002301202474) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 1062958373240619022) (lf 11074117765)) (node (lf 6912598055) (lf 1135014320024813612) (lf 6912598055) (lf 6912598055)) (node (lf 12953526449) (lf 7084360455804573614104) (lf 12953526449) (lf 12953526449)) (node (lf 131407143526599) (lf 135804183248984) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161240211) (lf 3522875) (lf 7305631313796454940698) (lf 14161240211)) (node (lf 130304007577771) (lf 109964249923656) (lf 130304007577771) (lf 130304007577771)) (node (lf 15034097864) (lf 1035913683719208988) (lf 15034097864) (lf 15034097864)) (node (lf 1135037413930598572) (lf 6051252706886319079432) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 119309428072601) (lf 3424633) (lf 9445777888822361391136) (lf 119309428072601)) (node (lf 483379) (lf 86871619387416) (lf 483379) (lf 483379)) (node (lf 136903762043093) (lf 9298059827641410191404) (lf 136903762043093) (lf 136903762043093)) (node (lf 16443416757) (lf 129751902683150) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140627843104910) (lf 878307490654584856) (lf 972891882009591878) (lf 8191210140627843104910)) (node (lf 12819325083) (lf 109962840309806) (lf 12819325083) (lf 12819325083)) (node (lf 1144037465621479582) (lf 806232303356608520) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 115457138711704186634747966) (lf 114362497990726) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13356032135) (lf 3277077) (lf 1062934184387100692) (lf 13356032135)) (node (lf 89462576903014139050622984) (lf 900818890849321012) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1459221260487163908) (lf 8486466127796380549144) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 66527500754985) (lf 129757942800488) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 99516339658901) (lf 3293511) (lf 1062946279417839642) (lf 99516339658901)) (node (lf 15906218125) (lf 1144030862913814612) (lf 15906218125) (lf 15906218125)) (node (lf 14295916693) (lf 8412616104405159706654) (lf 14295916693) (lf 14295916693)) (node (lf 131407344877742) (lf 9445471630853560107016) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 102814874558611) (lf 3441023) (lf 1153035864823037988) (lf 102814874558611)) (node (lf 16443154581) (lf 86871887822876) (lf 16443154581) (lf 16443154581)) (node (lf 136904298930329) (lf 1144009971320356910) (lf 136904298930329) (lf 136904298930329)) (node (lf 141303956283625) (lf 738675010679635994) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10625756967207516225560) (lf 756690508633669660) (lf 1071978771064406110) (lf 10625756967207516225560)) (node (lf 12953493677) (lf 125357748158536) (lf 12953493677) (lf 12953493677)) (node (lf 141302345490641) (lf 98417297686564) (lf 141302345490641) (lf 141302345490641)) (node (lf 9408965512754617893054) (lf 1071975467966120024) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1161947396767268868) (lf 70926620958785) (lf 6493947546356924235790) (lf 1161947396767268868)) (node (lf 15235063971) (lf 864777999202385950) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 139653278580836) (lf 4228341791) (lf 4228341791)) (node (lf 15504007331) (lf 140749501988992) (lf 15504007331) (lf 15504007331))) (node (node (lf 900812294652502150) (lf 3195173) (lf 1062942980480253972) (lf 900812294652502150)) (node (lf 128105521160329) (lf 1008908580441292858) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 6862945485923151052828) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915945) (lf 1152998479548645384) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10671546515) (lf 3514795) (lf 7969759139746015428640) (lf 10671546515)) (node (lf 7010555477762724118670) (lf 1144037459983581280) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076770979996205891734) (lf 8412580081105698816040) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023651) (lf 972891877848842248) (lf 2023651) (lf 2023651))) (node (node (lf 10805813389) (lf 12886040640) (lf 1071971071932874794) (lf 10805813389)) (node (lf 9076653869361316282518) (lf 136350046027806) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14698586269) (lf 1144030862041284692) (lf 14698586269) (lf 14698586269)) (node (lf 16846250171) (lf 1071944681640542240) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 7158066364012550996100) (lf 1157564759124410560) (lf 6494019603950962294798) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 1035935127954047016) (lf 99517145063557) (lf 99517145063557)) (node (lf 35738356162593) (lf 7379454317788934766616) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099005867797004452) (lf 114361223118884) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1215997190170861574) (lf 3326257) (lf 1071971070456479764) (lf 1215997190170861574)) (node (lf 129204361715875) (lf 1116998270033264704) (lf 129204361715875) (lf 129204361715875)) (node (lf 972891882211819656) (lf 9371783744745506291740) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040943843) (lf 8191020976244990836744) (lf 16040943843) (lf 16040943843))) (node (node (lf 84122774184073) (lf 3260783) (lf 999913477223727136) (lf 84122774184073)) (node (lf 11216124835161333678124) (lf 1144040762276560998) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 66526426865737) (lf 9150620980841263448104) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389566549) (lf 9445804897225986129928) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357582479) (lf 16644137080) (lf 8560262124484747264048) (lf 88521357582479)) (node (lf 12953526441) (lf 105564659515436) (lf 12953526441) (lf 12953526441)) (node (lf 1576329145255452758) (lf 1035953266137808996) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 17249050869) (lf 999892585160622122) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1543577607) (lf 3260681) (lf 8191327224318187470862) (lf 1543577607)) (node (lf 15503532199) (lf 963865987097739310) (lf 15503532199) (lf 15503532199)) (node (lf 17248559265) (lf 8412580072309605793816) (lf 17248559265) (lf 17248559265)) (node (lf 9076843046387410583718) (lf 15839395891) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 29138736029715) (lf 3522881) (lf 8560009910810986151962) (lf 29138736029715)) (node (lf 11611234445) (lf 1144024269602144328) (lf 11611234445) (lf 11611234445)) (node (lf 5839167571) (lf 1134992876326748188) (lf 5839167571) (lf 5839167571)) (node (lf 62129856897071) (lf 7969714090555602108424) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7969822190145161576596) (lf 3539321) (lf 936845490522554404) (lf 7969822190145161576596)) (node (lf 1466515) (lf 98966247473176) (lf 1466515) (lf 1466515)) (node (lf 123709622509721) (lf 9371900847131911159852) (lf 123709622509721) (lf 123709622509721)) (node (lf 974935) (lf 738671712144752660) (lf 974935) (lf 974935))) (node (node (lf 18144022470681) (lf 1008889888743620632) (lf 1071971073811923014) (lf 18144022470681)) (node (lf 105015911211163) (lf 139649654702126) (lf 105015911211163) (lf 105015911211163)) (node (lf 70925010329689) (lf 135803645788168) (lf 70925010329689) (lf 70925010329689)) (node (lf 141304358985951) (lf 129755660779590) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 9740205143286557491204) (lf 3424537) (lf 7305631310497920057364) (lf 9740205143286557491204)) (node (lf 89464347826477860678582280) (lf 1026919680415924276) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1468220762355195910) (lf 8412724187497681911832) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 62129454227497) (lf 135805659873390) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 117110136316053) (lf 3391829) (lf 972891879056801818) (lf 117110136316053)) (node (lf 61026184060971) (lf 1035945571368353878) (lf 61026184060971) (lf 61026184060971)) (node (lf 16443416725) (lf 9150593953745941037086) (lf 16443416725) (lf 16443416725)) (node (lf 70926084202601) (lf 8560054936911655288840) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 8043618172539944263818) (lf 10201686040) (lf 8781623046772594769956) (lf 8043618172539944263818)) (node (lf 466967) (lf 102265050841116) (lf 466967) (lf 466967)) (node (lf 9150593986187843240088) (lf 9150593972437638709312) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 136904835801273) (lf 114359545200666) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 106113677910169) (lf 900827138327379996) (lf 130857723101294) (lf 106113677910169)) (node (lf 16980123821) (lf 138551887888456) (lf 16980123821) (lf 16980123821)) (node (lf 17248821465) (lf 98418102992944) (lf 17248821465) (lf 17248821465)) (node (lf 70927023841377) (lf 1071978766501003358) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1335429) (lf 116061638501487749844697152) (lf 6051252710184853962766) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1008893187278503966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341855) (lf 138555109113976) (lf 8523341855) (lf 8523341855)) (node (lf 6778806309) (lf 129754385727502) (lf 6778806309) (lf 6778806309))) (node (node (lf 1269899) (lf 3408169) (lf 8191147083631627206676) (lf 1269899)) (node (lf 8560118005452542083208) (lf 900825487919087680) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745161) (lf 8486258964412544385052) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108474212521) (lf 936826796945555464) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14429642887) (lf 3539301) (lf 936845490254118944) (lf 14429642887)) (node (lf 8781505959783715618958) (lf 125357412712548) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332287348821) (lf 8486403086197690269736) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056403) (lf 1071971069651173384) (lf 2056403) (lf 2056403))) (node (node (lf 10537312397) (lf 14228217940) (lf 1062977066817617962) (lf 10537312397)) (node (lf 3825639449) (lf 95668786282536) (lf 3825639449) (lf 3825639449)) (node (lf 16980385949) (lf 1035945569556414550) (lf 16980385949) (lf 16980385949)) (node (lf 1711438235534573684) (lf 891802895568650276) (lf 1711438235534573684) (lf 1711438235534573684)))) (node (node (node (lf 73733) (lf 1157563659344150720) (lf 936845489046159374) (lf 73733)) (node (lf 8412526040113757855906) (lf 1135014319756378152) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806492703664705568816) (lf 6420241640352802766872) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 61029942616135) (lf 129754385956906) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95668115988618) (lf 3506485) (lf 8560289130689348747284) (lf 95668115988618)) (node (lf 8633859947400709554314) (lf 1144019867797536832) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874766045320) (lf 954848890426392604) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16846250155) (lf 5903651732698609958920) (lf 16846250155) (lf 16846250155))) (node (node (lf 119307280507017) (lf 3441009) (lf 8191327234213792120864) (lf 119307280507017)) (node (lf 106114751783085) (lf 138551552344176) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769369) (lf 9150368781461153497132) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712114405) (lf 738668413609869326) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606218076311) (lf 17046790270) (lf 8560289146082511536176) (lf 122606218076311)) (node (lf 16711622825) (lf 125355869110316) (lf 16711622825) (lf 16711622825)) (node (lf 123710025195679) (lf 1117019159479058534) (lf 123710025195679) (lf 123710025195679)) (node (lf 2105597) (lf 891809492638416944) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9597689991) (lf 3211535) (lf 1062977064938569742) (lf 9597689991)) (node (lf 15503581351) (lf 1035923581135798318) (lf 15503581351) (lf 15503581351)) (node (lf 141300197630113) (lf 8412616101106624823320) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129454243941) (lf 130855843815534) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46732801187861) (lf 3227973) (lf 936838892781600794) (lf 46732801187861)) (node (lf 97318390243469) (lf 1026937276360065108) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 6346436652957855711262) (lf 14295916691) (lf 14295916691)) (node (lf 1648379043718676526) (lf 8781370829800298774536) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 1269787) (lf 3391869) (lf 9445525689442251440164) (lf 1269787)) (node (lf 11363716797751741530148) (lf 116558433779736) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123709622493385) (lf 9150620983040286703660) (lf 123709622493385) (lf 123709622493385)) (node (lf 2023639) (lf 114359142547476) (lf 2023639) (lf 2023639))) (node (node (lf 53328528793625) (lf 83572212760600) (lf 1153051260267528262) (lf 53328528793625)) (node (lf 12953542829) (lf 138550948364346) (lf 12953542829) (lf 12953542829)) (node (lf 12987084341976450662432) (lf 98415821291534) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 141304358756543) (lf 122059750473822) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 9740205152083657170948) (lf 3244315) (lf 1062937482922033172) (lf 9740205152083657170948)) (node (lf 97318121824393) (lf 98965375549492) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023044231) (lf 8486529178191163850776) (lf 127008023044231) (lf 127008023044231)) (node (lf 66528037642313) (lf 693631317556019208) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7822230220957885309074) (lf 3211609) (lf 1071971070859132954) (lf 7822230220957885309074)) (node (lf 105015240155307) (lf 1117010364661170262) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232775721031) (lf 1144001175227334686) (lf 52232775721031) (lf 52232775721031)) (node (lf 1657395039200723048) (lf 936845488643506184) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 18143888236565) (lf 10604339230) (lf 1062977066414964772) (lf 18143888236565)) (node (lf 1515687) (lf 10469900316) (lf 1515687) (lf 1515687)) (node (lf 1794259) (lf 1135012667536048192) (lf 1794259) (lf 1794259)) (node (lf 9187586568371679461560) (lf 129752707989530) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 123705863938201) (lf 1035913685531148316) (lf 1062977069904625752) (lf 123705863938201)) (node (lf 864793395117523100) (lf 139652204838996) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 17248821409) (lf 13960110220) (lf 17248821409) (lf 17248821409)) (node (lf 70927023808577) (lf 1153049057351958632) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1335431) (lf 141304358969569) (lf 7969714093854136991758) (lf 1335431)) (node (lf 55528894308389) (lf 1116979578335592478) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114341567) (lf 6420169582758764707864) (lf 17114341567) (lf 17114341567)) (node (lf 128108474425509) (lf 129754385776660) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 94567463469188) (lf 3195179) (lf 9445525680646158417940) (lf 94567463469188)) (node (lf 32438747504683) (lf 963875882702389312) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107668906183) (lf 9297942725255005323292) (lf 128107668906183) (lf 128107668906183)) (node (lf 1049465172316979368) (lf 5682263782215928414216) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 18143619751945) (lf 3178857) (lf 1062946279820492832) (lf 18143619751945)) (node (lf 62125695688749) (lf 1144039659006836836) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526963769431) (lf 8486466136592473571368) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 1062968268442763272) (lf 1728691) (lf 1728691))) (node (node (lf 18144022454287) (lf 15033524320) (lf 9445624775231123537968) (lf 18144022454287)) (node (lf 8120705081) (lf 116559507521576) (lf 8120705081) (lf 8120705081)) (node (lf 138553499271324) (lf 1144031961552912470) (lf 138553499271324) (lf 138553499271324)) (node (lf 208915800236148) (lf 1044925282899525668) (lf 208915800236148) (lf 208915800236148)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 1062946278612533262) (lf 9463472261)) (node (lf 8412526040113757855876) (lf 1008900883859898412) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575585) (lf 7379481339386699038744) (lf 12953575585) (lf 12953575585)) (node (lf 128108608643271) (lf 1112516664597741638) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10134659219) (lf 3506487) (lf 1153051256912085012) (lf 10134659219)) (node (lf 26941055131685) (lf 1008916280780783688) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794187) (lf 963856089681149980) (lf 1794187) (lf 1794187)) (node (lf 139104127590573) (lf 936833394015420424) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 119307280490633) (lf 3391859) (lf 8560289137286418513952) (lf 119307280490633)) (node (lf 97318457409704) (lf 1135043458626453624) (lf 97318457409704) (lf 97318457409704)) (node (lf 103972048137830297584074776) (lf 9150422824656682041388) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980549845) (lf 114358739894286) (lf 16980549845) (lf 16980549845))) (node (node (lf 122608365592719) (lf 878297595049787416) (lf 1062977067220271152) (lf 122608365592719)) (node (lf 67623924883483) (lf 138550008840236) (lf 67623924883483) (lf 67623924883483)) (node (lf 122610245099679) (lf 1144052852273938544) (lf 122610245099679) (lf 122610245099679)) (node (lf 2072813) (lf 1044931879969292336) (lf 2072813) (lf 2072813)))) (node (node (node (lf 10134610055) (lf 3326223) (lf 5903651739295679725588) (lf 10134610055)) (node (lf 26940786647049) (lf 1116988374428614702) (lf 26940786647049) (lf 26940786647049)) (node (lf 1859779) (lf 8412670144302153367576) (lf 1859779) (lf 1859779)) (node (lf 66528037642343) (lf 1112516666208354398) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 86321931657363) (lf 3162439) (lf 1062942980882907162) (lf 86321931657363)) (node (lf 130304007577741) (lf 116561319690324) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 774706004842872862) (lf 1744981) (lf 1744981)) (node (lf 131407411994799) (lf 7969732104954111623176) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1270046982634954770) (lf 3539325) (lf 999913477492162596) (lf 1270046982634954770)) (node (lf 16443187381) (lf 10201464856) (lf 16443187381) (lf 16443187381)) (node (lf 119311307448473) (lf 9372080991117006307372) (lf 119311307448473) (lf 119311307448473)) (node (lf 113643749955258445950943288) (lf 129752305336340) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 53330676293657) (lf 1135014318682636312) (lf 1071975472529522776) (lf 53330676293657)) (node (lf 16980074677) (lf 138551351017536) (lf 16980074677) (lf 16980074677)) (node (lf 15101321377) (lf 98416626597914) (lf 15101321377) (lf 15101321377)) (node (lf 9445881521099734106334) (lf 140751448146048) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 92919001325701) (lf 3359007) (lf 7969732111551181389844) (lf 92919001325701)) (node (lf 97318121808009) (lf 1135006071473012788) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466154191170060422) (lf 9150620972045170425880) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807456308923179341512744) (lf 792710509358350344) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1237015) (lf 3211615) (lf 1153051257314738202) (lf 1237015)) (node (lf 105015240155279) (lf 1144031966183538774) (lf 105015240155279) (lf 105015240155279)) (node (lf 122610110882003) (lf 7822194198753371848744) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007733) (lf 1062946278209880072) (lf 1007733) (lf 1007733))) (node (node (lf 10537361557) (lf 11543863340) (lf 7969786166841337839658) (lf 10537361557)) (node (lf 1466535) (lf 94568603549726) (lf 1466535) (lf 1466535)) (node (lf 16846151899) (lf 9150548940839411433544) (lf 16846151899) (lf 16846151899)) (node (lf 8389615675) (lf 765699906978791456) (lf 8389615675) (lf 8389615675))) (node (node (lf 8265006124671624773784) (lf 1116999920441557020) (lf 1071986468585324638) (lf 8265006124671624773784)) (node (lf 1135009372759752860) (lf 139652339056726) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 141302345375905) (lf 122057804316766) (lf 141302345375905) (lf 141302345375905)) (node (lf 70926889590897) (lf 5682263785514463297550) (lf 70926889590897) (lf 70926889590897)))))) (node (node (node (node (node (lf 155655) (lf 70926889394241) (lf 1062930885449515022) (lf 155655)) (node (lf 2885984291) (lf 878294296917508126) (lf 2885984291) (lf 2885984291)) (node (lf 4362592287) (lf 126459138850916) (lf 4362592287) (lf 4362592287)) (node (lf 15772459235) (lf 16577822860) (lf 15772459235) (lf 15772459235))) (node (node (lf 900803497552822404) (lf 3244321) (lf 936842190913880084) (lf 900803497552822404)) (node (lf 101716705222793) (lf 900822189384204346) (lf 101716705222793) (lf 101716705222793)) (node (lf 4899528713) (lf 711654510547943452) (lf 4899528713) (lf 4899528713)) (node (lf 128108608659657) (lf 1044912088491556872) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10671562903) (lf 3342687) (lf 1062939682750627872) (lf 10671562903)) (node (lf 131403384971407) (lf 1117015862219309152) (lf 131403384971407) (lf 131403384971407)) (node (lf 122609976533143) (lf 9371720700947792756776) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007267) (lf 8560181037701221892104) (lf 2007267) (lf 2007267))) (node (node (lf 88521223348365) (lf 13087703092) (lf 972891880130543658) (lf 88521223348365)) (node (lf 1368215) (lf 123155906297886) (lf 1368215) (lf 1368215)) (node (lf 16980386011) (lf 9150620998433449492552) (lf 16980386011) (lf 16980386011)) (node (lf 17114816747) (lf 999887087602483232) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1335443) (lf 141304224555201) (lf 936838891976294414) (lf 1335443)) (node (lf 99517145063587) (lf 878300894658461736) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325167) (lf 7379409281792660979736) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611234) (lf 129754385874976) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 148436083138566) (lf 3178801) (lf 999913476418420756) (lf 148436083138566)) (node (lf 102816082665643) (lf 1035935129564659776) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107132035209) (lf 837755300114546716) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726115) (lf 7305577260705321746440) (lf 15906726115) (lf 15906726115))) (node (node (lf 84628054252196339615170568) (lf 3162479) (lf 8560181050895361425440) (lf 84628054252196339615170568)) (node (lf 62126769446957) (lf 1117019164512288870) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287332425) (lf 1026913081534218280) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121131093) (lf 8781695088973470040072) (lf 8121131093) (lf 8121131093))) (node (node (lf 86441664369572614550765582) (lf 15436636262) (lf 1071971072335527984) (lf 86441664369572614550765582)) (node (lf 12416622761) (lf 136350717116456) (lf 12416622761) (lf 12416622761)) (node (lf 53332690001951) (lf 9298276029010826690656) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599021) (lf 891806194103533610) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 11074183301) (lf 3178761) (lf 972891878251495438) (lf 11074183301)) (node (lf 11342766243) (lf 900815592314437678) (lf 11342766243) (lf 11342766243)) (node (lf 12953526433) (lf 7822230218754297856024) (lf 12953526433) (lf 12953526433)) (node (lf 131407143297191) (lf 135804585902174) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7748434236364146507923) (lf 3350935) (lf 936836693758312474) (lf 7748434236364146507923)) (node (lf 11611234469) (lf 1117002668079775816) (lf 11611234469) (lf 11611234469)) (node (lf 1712328) (lf 9150620974244193681436) (lf 1712328) (lf 1712328)) (node (lf 138554371768492) (lf 6493974564656153624584) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 119309428007049) (lf 3449251) (lf 1071986464424575008) (lf 119309428007049)) (node (lf 1482931) (lf 92369177608216) (lf 1482931) (lf 1482931)) (node (lf 119311441764505) (lf 7896161321232462676012) (lf 119311441764505) (lf 119311441764505)) (node (lf 991351) (lf 1071934786035892238) (lf 991351) (lf 991351))) (node (node (lf 8191210140627843072142) (lf 900803497686532120) (lf 999913479773864006) (lf 8191210140627843072142)) (node (lf 12550758555) (lf 11677859886) (lf 12550758555) (lf 12550758555)) (node (lf 1144037465621446814) (lf 1112477078017802248) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 115457138711704186634616894) (lf 972886380559138886) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1122313) (lf 3293461) (lf 8781343814799604269076) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 954862086377865268) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1630279) (lf 963853890657894424) (lf 1630279) (lf 1630279)) (node (lf 57731273269289) (lf 135805525622888) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 117108525703317) (lf 3342663) (lf 9445525683944693301274) (lf 117108525703317)) (node (lf 8707655931444491223180) (lf 1144030866671910996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16443449557) (lf 9150485867354883948574) (lf 16443449557) (lf 16443449557)) (node (lf 139654017663150) (lf 6494019600652427411464) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 102815008776339) (lf 3473791) (lf 8191327236412815376420) (lf 102815008776339)) (node (lf 9002839869819446395028) (lf 92369446043676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903761928345) (lf 7822284277342989189172) (lf 136903761928345) (lf 136903761928345)) (node (lf 136905641107641) (lf 765696608443908122) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10625756967207516209176) (lf 878294296783290396) (lf 129757943038056) (lf 10625756967207516209176)) (node (lf 12953493661) (lf 126457259802696) (lf 12953493661) (lf 12953493661)) (node (lf 123710025113761) (lf 135800693030948) (lf 123710025113761) (lf 123710025113761)) (node (lf 2105473) (lf 1153040261258936408) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1106053) (lf 70926084087873) (lf 936833394418073614) (lf 1106053)) (node (lf 11476983971) (lf 900806796221415454) (lf 11476983971) (lf 11476983971)) (node (lf 8523341883) (lf 16643981424) (lf 8523341883) (lf 8523341883)) (node (lf 15772442787) (lf 140754065391744) (lf 15772442787) (lf 15772442787))) (node (node (lf 900812294652502148) (lf 3227941) (lf 7305703368091958116372) (lf 900812294652502148)) (node (lf 6789194545579406164104) (lf 102263910432826) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7047159881) (lf 7379454319987958022172) (lf 7047159881) (lf 7047159881)) (node (lf 128108608430249) (lf 5460875831733246869512) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14429642899) (lf 3375461) (lf 1062942981285560352) (lf 14429642899)) (node (lf 8781505959783715651750) (lf 1035953267949748324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076798002144061472918) (lf 7822320299542938452008) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023635) (lf 999913475613114376) (lf 2023635) (lf 2023635))) (node (node (lf 10805813389) (lf 13087801408) (lf 8560262121186212380714) (lf 10805813389)) (node (lf 1515577) (lf 138549069316126) (lf 1515577) (lf 1515577)) (node (lf 16980336797) (lf 9372062998708729348180) (lf 16980336797) (lf 16980336797)) (node (lf 16846119099) (lf 1153009474933358624) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1089541) (lf 9482770506747171569856) (lf 936842190511226894) (lf 1089541)) (node (lf 125906229469349) (lf 92368305782824) (lf 125906229469349) (lf 125906229469349)) (node (lf 35737953509409) (lf 7822176175558769311768) (lf 35737953509409) (lf 35737953509409)) (node (lf 1099008066820260004) (lf 1044933530847346724) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 96217938911367) (lf 3375413) (lf 8560262109091584475156) (lf 96217938911367)) (node (lf 129205167055019) (lf 1116999922857476160) (lf 129205167055019) (lf 129205167055019)) (node (lf 1044949476249747592) (lf 7822284264148849655836) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16846282987) (lf 8559955857719852957704) (lf 16846282987) (lf 16846282987))) (node (node (lf 119307280507029) (lf 3285391) (lf 1044949473497514016) (lf 119307280507029)) (node (lf 11216124835161333678120) (lf 136348770959472) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 66526426865689) (lf 1116985074618597416) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389566517) (lf 666610819571810318) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014166282383) (lf 16644595832) (lf 1062968271127117872) (lf 105014166282383)) (node (lf 12953526425) (lf 109962706092076) (lf 12953526425) (lf 12953526425)) (node (lf 1576312652513853470) (lf 9150621013826612281444) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 17249050869) (lf 1044928581434409002) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 2617319431) (lf 3293449) (lf 8560262105793049591822) (lf 2617319431)) (node (lf 11745419427) (lf 963877534318641198) (lf 11745419427) (lf 11745419427)) (node (lf 106115288670369) (lf 7822320290746845429784) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266164902) (lf 15839396019) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004497941) (lf 3547567) (lf 1062937483324686362) (lf 29139004497941)) (node (lf 15906218155) (lf 963886877818667092) (lf 15906218155) (lf 15906218155)) (node (lf 1522263958689046546) (lf 1144000075715706908) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 69826572574767) (lf 8191075019440519381000) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7969822186296669536392) (lf 3187075) (lf 7969786163542802956324) (lf 7969822186296669536392)) (node (lf 1482805) (lf 102264782405656) (lf 1482805) (lf 1482805)) (node (lf 136903762043081) (lf 9298122878036193493036) (lf 136903762043081) (lf 136903762043081)) (node (lf 2040055) (lf 765693309909024788) (lf 2040055) (lf 2040055))) (node (node (lf 35736342749213) (lf 1026904287253135384) (lf 1153035867104739398) (lf 35736342749213)) (node (lf 138001260044443) (lf 109963645616186) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332690018337) (lf 972875934930239496) (lf 53332690018337) (lf 53332690018337)) (node (lf 141304358985919) (lf 1071965572361470022) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 9740205152082650513412) (lf 3490073) (lf 936836693355659284) (lf 9740205152082650513412)) (node (lf 89464347826477860678565896) (lf 1026927929504596020) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1468229558448218118) (lf 1008889886931681304) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 66527500738633) (lf 140754066178176) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117110136348821) (lf 3359063) (lf 999913476821073946) (lf 117110136348821)) (node (lf 61026184060943) (lf 1035945575126450262) (lf 61026184060943) (lf 61026184060943)) (node (lf 1098997070630109332) (lf 9371954882630858309662) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 62129856913457) (lf 1062942979674947592) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8043618171440365453450) (lf 13087473688) (lf 9445705833427346587684) (lf 8043618171440365453450)) (node (lf 93696104730989123072213014) (lf 109961632350236) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9150593986187843141784) (lf 9298167925027583557696) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9445854497302812360920) (lf 972862191303327770) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 123705863954585) (lf 954848892238331932) (lf 140753327751296) (lf 123705863954585)) (node (lf 16980123805) (lf 139651399532616) (lf 16980123805) (lf 16980123805)) (node (lf 15101272225) (lf 135801498337328) (lf 15101272225) (lf 15101272225)) (node (lf 70927023841345) (lf 1153043559793819742) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1597573) (lf 141304359002361) (lf 6493974567954688507918) (lf 1597573)) (node (lf 1351717) (lf 1035914785042776094) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 139654620758136) (lf 12953575611) (lf 12953575611)) (node (lf 7047258149) (lf 806232304161914900) (lf 7047258149) (lf 7047258149))) (node (node (lf 1400971) (lf 3424553) (lf 8560081965106489327636) (lf 1400971)) (node (lf 8560118009301034123400) (lf 900827140743299136) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119311039013063) (lf 756690506821730332) (lf 119311039013063) (lf 119311039013063)) (node (lf 136904835670185) (lf 7969633025762309292040) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7895918115861830975622) (lf 3359079) (lf 7969786161343779700768) (lf 7895918115861830975622)) (node (lf 8781505959233624260750) (lf 1117018061242564708) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526426882133) (lf 900812291967615016) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056371) (lf 1153035862943989768) (lf 2056371) (lf 2056371))) (node (node (lf 1286293) (lf 14228676692) (lf 936857585955946544) (lf 1286293)) (node (lf 8120639541) (lf 102265856147496) (lf 8120639541) (lf 8120639541)) (node (lf 16980287645) (lf 9150621006130030886998) (lf 16980287645) (lf 16980287645)) (node (lf 1711438235534573684) (lf 114360216289316) (lf 1711438235534573684) (lf 1711438235534573684)))) (node (node (node (lf 2483200005) (lf 3162371) (lf 7969786151448175050766) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 1144006673658003496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806492703664705568800) (lf 7822194189957278826520) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 108203214782563847118798886) (lf 129754386006064) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 783713206178758790) (lf 3522869) (lf 1062971567783002132) (lf 783713206178758790)) (node (lf 8633913991695816810634) (lf 954873081494143048) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1794243) (lf 9150539909450900865052) (lf 1794243) (lf 1794243)) (node (lf 9224444023324234498218) (lf 6051225685288554807304) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 88520954912905) (lf 3457393) (lf 8560262115688654241824) (lf 88520954912905)) (node (lf 106114751783081) (lf 139647305891952) (lf 106114751783081) (lf 106114751783081)) (node (lf 66526426767385) (lf 9297942734051098345516) (lf 66526426767385) (lf 66526426767385)) (node (lf 16712114389) (lf 765690011374141454) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014032031887) (lf 17047249022) (lf 1062971569662050352) (lf 105014032031887)) (node (lf 16711622809) (lf 126455380754476) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862871) (lf 1144040757645934694) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980549869) (lf 114361021595696) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 10134560903) (lf 3244303) (lf 8781695092272004923406) (lf 10134560903)) (node (lf 15503515783) (lf 1035935128356700206) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933327044768) (lf 900803495874592792) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500755045) (lf 135805659644014) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 83417800140907063963435012) (lf 3260741) (lf 7969732114849716273178) (lf 83417800140907063963435012)) (node (lf 130304007577765) (lf 1035944471856726100) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698602707) (lf 7379454321087469649950) (lf 14698602707) (lf 14698602707)) (node (lf 1648386740367253550) (lf 9445453616455050592264) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 32437673631771) (lf 3416479) (lf 8560181053094384680996) (lf 32437673631771)) (node (lf 11363716797751741530132) (lf 117657945423896) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 136904298930389) (lf 9298194935630231552044) (lf 136904298930389) (lf 136904298930389)) (node (lf 2039929) (lf 972858892768444436) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293663) (lf 107212585173016) (lf 999917878491463768) (lf 53330676293663)) (node (lf 12953542813) (lf 123158187999296) (lf 12953542813) (lf 12953542813)) (node (lf 15101321433) (lf 135799216635918) (lf 15101321433) (lf 15101321433)) (node (lf 140204578824415) (lf 127557308612712) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 92919001325703) (lf 3277083) (lf 8781370836397368541204) (lf 92919001325703)) (node (lf 128104984289447) (lf 107214464221236) (lf 128104984289447) (lf 128104984289447)) (node (lf 1035945575462789314) (lf 1026904285441196056) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66528037642281) (lf 720652915320291336) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7822230218758660702340) (lf 3227993) (lf 8191327230915257237530) (lf 7822230218758660702340)) (node (lf 97318524510351) (lf 1135024763170685014) (lf 97318524510351) (lf 97318524510351)) (node (lf 103367511432038939215151174) (lf 9372080983420424912926) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577380161132323209264) (lf 7969786148149640167432) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 88521223397517) (lf 13087522846) (lf 1071986464693010468) (lf 88521223397517)) (node (lf 1515671) (lf 136349911810076) (lf 1515671) (lf 1515671)) (node (lf 2056411) (lf 9298276011418640646208) (lf 2056411) (lf 2056411)) (node (lf 9445854497302006923448) (lf 1071941383105658906) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 123708011454621) (lf 85771236016156) (lf 1071986468182671448) (lf 123708011454621)) (node (lf 1135012671697354924) (lf 123159664394326) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 141302345441489) (lf 16577593484) (lf 141302345441489) (lf 141302345441489)) (node (lf 70927023743073) (lf 130857722544238) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1597575) (lf 141304358969537) (lf 8191075022739054264334) (lf 1597575)) (node (lf 55528894341157) (lf 1116999920575774750) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 7084252369413516525592) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681061) (lf 1112511164086730778) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 94568470126730) (lf 3244331) (lf 936857584076898324) (lf 94568470126730)) (node (lf 1342097980676988962) (lf 963877535526600768) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 119310502125705) (lf 7084360458003596869660) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150634525732254580904) (lf 5903624711100845686792) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 48930482233365) (lf 3211625) (lf 8781442900588476366880) (lf 48930482233365)) (node (lf 35737416622121) (lf 1144039662764933220) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287348761) (lf 9150548923247225389096) (lf 53332287348761) (lf 53332287348761)) (node (lf 9224480056518695862450) (lf 8560289124092278980616) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52229017165851) (lf 15033983072) (lf 972891880533196848) (lf 52229017165851)) (node (lf 3825541145) (lf 117659019165736) (lf 3825541145) (lf 3825541145)) (node (lf 138553096568988) (lf 9371981940512506298464) (lf 138553096568988) (lf 138553096568988)) (node (lf 141304224768237) (lf 129753379078180) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 9445525677347623534606) (lf 10000343173)) (node (lf 1368103) (lf 1026927928967725100) (lf 1368103) (lf 1368103)) (node (lf 17248559295) (lf 7822203197156533583896) (lf 17248559295) (lf 17248559295)) (node (lf 128108608643239) (lf 129755661099078) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10403094675) (lf 3359035) (lf 6051252716781923729434) (lf 10403094675)) (node (lf 97318390292645) (lf 1026930675532202056) (lf 97318390292645) (lf 97318390292645)) (node (lf 1925259) (lf 9298122869240100470812) (lf 1925259) (lf 1925259)) (node (lf 138554371817700) (lf 7969687068957837836296) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 119309428007061) (lf 3252619) (lf 1062971568588308512) (lf 119309428007061)) (node (lf 105564995961000) (lf 1144050654123114616) (lf 105564995961000) (lf 105564995961000)) (node (lf 103972048137830297449857048) (lf 9297996777246626889772) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16980549813) (lf 972855594233561102) (lf 16980549813) (lf 16980549813))) (node (node (lf 7010483411371519295630) (lf 810731505138958360) (lf 8781695110963702595632) (lf 7010483411371519295630)) (node (lf 11585104751532957909034) (lf 139649520484396) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202699579551) (lf 98415687041032) (lf 140202699579551) (lf 140202699579551)) (node (lf 2089087) (lf 129754184384560) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208351879) (lf 3178773) (lf 6493947549655459119124) (lf 11208351879)) (node (lf 57727649128485) (lf 1144009972192886830) (lf 57727649128485) (lf 57727649128485)) (node (lf 696393) (lf 954846691403137048) (lf 696393) (lf 696393)) (node (lf 62129454243913) (lf 129757271711838) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 99516071190675) (lf 3211591) (lf 936845489851465754) (lf 99516071190675)) (node (lf 11611185293) (lf 1117009265149542484) (lf 11611185293) (lf 11611185293)) (node (lf 5973385237) (lf 9150359766565317345310) (lf 5973385237) (lf 5973385237)) (node (lf 140203773485231) (lf 8560027915313891016712) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1270046982769172498) (lf 3359103) (lf 1044949473765949476) (lf 1270046982769172498)) (node (lf 101716973625493) (lf 136349643374616) (lf 101716973625493) (lf 101716973625493)) (node (lf 136903762026649) (lf 8412616113201252728878) (lf 136903762026649) (lf 136903762026649)) (node (lf 113643749955258445950812216) (lf 1071938084570775572) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10625612834976808796184) (lf 1143997877564981272) (lf 1153040265822339160) (lf 10625612834976808796184)) (node (lf 12550774941) (lf 139650862661696) (lf 12550774941) (lf 12550774941)) (node (lf 123710025179345) (lf 135800021942298) (lf 123710025179345) (lf 123710025179345)) (node (lf 9445881521099734106302) (lf 999917873928061016) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 110511187370117) (lf 3408159) (lf 8560027921910960783380) (lf 110511187370117)) (node (lf 128104984289445) (lf 1135014320561684532) (lf 128104984289445) (lf 128104984289445)) (node (lf 1035945575395639430) (lf 1116976278525575192) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751456828358694338600) (lf 891789701160681480) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2080579607) (lf 3244383) (lf 6493992592248802672672) (lf 2080579607)) (node (lf 131404458762415) (lf 1026943869671735392) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311441748167) (lf 7895981175048344272936) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007699) (lf 8781442887394336833544) (lf 1007699) (lf 1007699))) (node (node (lf 10537361557) (lf 13087637548) (lf 8191147095726255112234) (lf 10537361557)) (node (lf 1466519) (lf 95668115193886) (lf 1466519) (lf 1466519)) (node (lf 14967070875) (lf 9150593976835685220424) (lf 14967070875) (lf 14967070875)) (node (lf 8523833403) (lf 792721504743063584) (lf 8523833403) (lf 8523833403))) (node (node (lf 1008911880453079196) (lf 1134992877333479452) (lf 1153051261878141022) (lf 1008911880453079196)) (node (lf 1135012671294636188) (lf 15033303136) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 9445746397715736690848) (lf 135804585345118) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 70926889590881) (lf 5903624714399380570126) (lf 70926889590881) (lf 70926889590881)))))) (node (node (node (node (node (lf 286727) (lf 70926621089889) (lf 8781316789903305113614) (lf 286727)) (node (lf 11208532131) (lf 783713205909569566) (lf 11208532131) (lf 11208532131)) (node (lf 8523358271) (lf 136354743648356) (lf 8523358271) (lf 8523358271)) (node (lf 15369789603) (lf 130853897338990) (lf 15369789603) (lf 15369789603))) (node (node (lf 900812293645844612) (lf 3277089) (lf 7969759133148945661972) (lf 900812293645844612)) (node (lf 128105521225897) (lf 954865384912748602) (lf 128105521225897) (lf 128105521225897)) (node (lf 57730333745223) (lf 9297870667660967264284) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608659625) (lf 129751768432648) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10268893319) (lf 3375457) (lf 6494019613846566944800) (lf 10268893319)) (node (lf 131403384938639) (lf 1135030260728823904) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571270) (lf 7379481348182792060968) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007251) (lf 1062958372837965832) (lf 2007251) (lf 2007251))) (node (node (lf 10805813397) (lf 12483387450) (lf 999913477894815786) (lf 10805813397)) (node (lf 2023591) (lf 125354929586206) (lf 2023591) (lf 2023591)) (node (lf 15101288605) (lf 1117002666804641864) (lf 15101288605) (lf 15101288605)) (node (lf 17114816731) (lf 1044923083876270112) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1597587) (lf 141303956119745) (lf 7969732108252646506510) (lf 1597587)) (node (lf 125906229436579) (lf 864783496760524840) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325151) (lf 7822131139562495524888) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041039229092) (lf 135805525032992) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 148437156880390) (lf 3244337) (lf 1044949472692207636) (lf 148437156880390)) (node (lf 129204361732267) (lf 105562445316160) (lf 129204361732267) (lf 129204361732267)) (node (lf 128107668906121) (lf 9150422815860589019164) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846266603) (lf 936830095480487944) (lf 16846266603) (lf 16846266603))) (node (node (lf 84628054252200188107210760) (lf 3211631) (lf 1062958374448578592) (lf 84628054252200188107210760)) (node (lf 62126769446953) (lf 1135033563021803622) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526963769429) (lf 9150611973642008690728) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121131061) (lf 9445777875628221857800) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521357615255) (lf 1138800) (lf 1153035865628344368) (lf 88521357615255)) (node (lf 12416622745) (lf 95669054717996) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701855) (lf 9372063005305799114848) (lf 69825498701855) (lf 69825498701855)) (node (lf 2072827) (lf 114360618942506) (lf 2072827) (lf 2072827)))) (node (node (node (lf 738671712145571973) (lf 3211529) (lf 1044949472289554446) (lf 738671712145571973)) (node (lf 11745435815) (lf 954858787842981934) (lf 11745435815) (lf 11745435815)) (node (lf 12953460897) (lf 8264952076524132401176) (lf 12953460897) (lf 12953460897)) (node (lf 9076870068535266394310) (lf 127557308932200) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1220629) (lf 3375425) (lf 7969714100451206758426) (lf 1220629)) (node (lf 95119232770189) (lf 1135017070347386952) (lf 95119232770189) (lf 95119232770189)) (node (lf 1835217) (lf 9298194926834138529820) (lf 1835217) (lf 1835217)) (node (lf 1957999) (lf 7305631303900850290696) (lf 1957999) (lf 1957999))) (node (node (lf 6789122479188201341064) (lf 3473785) (lf 1153051257717391392) (lf 6789122479188201341064)) (node (lf 1532083) (lf 94568200896536) (lf 1532083) (lf 1532083)) (node (lf 123709622509769) (lf 9150539918246993887276) (lf 123709622509769) (lf 123709622509769)) (node (lf 1040503) (lf 1152999579328708622) (lf 1040503) (lf 1040503))) (node (node (lf 8191210140077751713934) (lf 954846693215076376) (lf 1044949476047650886) (lf 8191210140077751713934)) (node (lf 16845856939) (lf 136351119769646) (lf 16845856939) (lf 16845856939)) (node (lf 1144036915530088606) (lf 806234502379896840) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 115457138711701987074490430) (lf 999907978323411014) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 40134926082057) (lf 3375385) (lf 6051252713483388846100) (lf 40134926082057)) (node (lf 89464347790445215167578120) (lf 963869285632622644) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 56630687899719) (lf 9150548914451132366872) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642341) (lf 1153057309863182440) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 99516071190661) (lf 3293523) (lf 8560181047596826542106) (lf 99516071190661)) (node (lf 1433647) (lf 1008923973604081750) (lf 1433647) (lf 1433647)) (node (lf 14564368533) (lf 9371846796239801221150) (lf 14564368533) (lf 14564368533)) (node (lf 139654017630382) (lf 936842190108573704) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 6862900449933387776138) (lf 3539327) (lf 8560262117887677497380) (lf 6862900449933387776138)) (node (lf 516153) (lf 94568469331996) (lf 516153) (lf 516153)) (node (lf 9150593986187843240136) (lf 900825486107148352) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 141303956185305) (lf 792718206208180250) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88521357631641) (lf 864776899690758172) (lf 1071984268622545000) (lf 88521357631641)) (node (lf 16980123829) (lf 13422690376) (lf 16980123829) (lf 16980123829)) (node (lf 141302345490593) (lf 98417700339754) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023841401) (lf 1044957168736731230) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1138821) (lf 116061638510497148122693696) (lf 7969687072256372719630) (lf 1138821)) (node (lf 15235080355) (lf 954849991749959710) (lf 15235080355) (lf 15235080355)) (node (lf 4228243487) (lf 16912449648) (lf 4228243487) (lf 4228243487)) (node (lf 8634112179769926238370) (lf 806225706689396750) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155211) (lf 3260709) (lf 936845489448812564) (lf 1155211)) (node (lf 8560118009301034123428) (lf 107214866874426) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5973286921) (lf 7822176177757792567324) (lf 5973286921) (lf 5973286921)) (node (lf 136904835899593) (lf 5903597689503081414664) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10671546503) (lf 3391845) (lf 8781415878990712094752) (lf 10671546503)) (node (lf 8781442908838841073806) (lf 1035953271707844708) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798001593970114710) (lf 8265042157312772997160) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 1044949471886901256) (lf 2023603) (lf 2023603))) (node (node (lf 1319069) (lf 13422911560) (lf 1062971569259397162) (lf 1319069)) (node (lf 4362543157) (lf 139648580960286) (lf 4362543157) (lf 4362543157)) (node (lf 16980386005) (lf 9150593984532266614870) (lf 16980386005) (lf 16980386005)) (node (lf 9372081034554964132026) (lf 765702106002047012) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1409359877) (lf 1157564759124213952) (lf 7969759129850410778638) (lf 1409359877)) (node (lf 125906229436549) (lf 107213658914856) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862469153) (lf 8264898033328603856920) (lf 70922862469153) (lf 70922862469153)) (node (lf 1099008067021611172) (lf 1112516662316040228) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 86871016292486) (lf 3391797) (lf 1062968269248069652) (lf 86871016292486)) (node (lf 129205167022243) (lf 1135012668542779456) (lf 129205167022243) (lf 129205167022243)) (node (lf 1044953874296258696) (lf 8486403079600620503068) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943787) (lf 1062930885046861832) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520954929289) (lf 3309935) (lf 129756332032032) (lf 88520954929289)) (node (lf 11216124835161333661736) (lf 136352529055856) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 66526963769417) (lf 1134999473396514856) (lf 66526963769417) (lf 66526963769417)) (node (lf 7852433461) (lf 693632417336082446) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606352326799) (lf 16912572540) (lf 8781623053369664536624) (lf 122606352326799)) (node (lf 16711688377) (lf 116559775957036) (lf 16711688377) (lf 16711688377)) (node (lf 1576329145255452702) (lf 1117018059967430756) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 17249050861) (lf 129753781731370) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 4764803079) (lf 3326217) (lf 1062968268845416462) (lf 4764803079)) (node (lf 15503515811) (lf 1008901983371526190) (lf 15503515811) (lf 15503515811)) (node (lf 141300197695665) (lf 7896107267041817853976) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870067985174806694) (lf 15839395959) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46731190542357) (lf 3178821) (lf 8781370839695903424538) (lf 46731190542357)) (node (lf 130303739125901) (lf 1008922874092453972) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430150867) (lf 9298275991627431346204) (lf 14430150867) (lf 14430150867)) (node (lf 69826438291503) (lf 8560009900915381501960) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7969822190145161576584) (lf 3219847) (lf 8191147092427720228900) (lf 7969822190145161576584)) (node (lf 31339638464533) (lf 105563317338136) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441666201) (lf 9150611975841031946284) (lf 119311441666201) (lf 119311441666201)) (node (lf 2089207) (lf 792714907673296916) (lf 2089207) (lf 2089207))) (node (node (lf 53328528793629) (lf 1035911486507892760) (lf 8560262136579375169606) (lf 53328528793629)) (node (lf 9224227823600260169882) (lf 123157785346106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 70925010329633) (lf 1112507864343838728) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358887647) (lf 1153030365654286406) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 79791760605869319544422404) (lf 3162395) (lf 8191075026037589147668) (lf 79791760605869319544422404)) (node (lf 97318121824421) (lf 1035926879670681652) (lf 97318121824421) (lf 97318121824421)) (node (lf 127008023060679) (lf 9150593950447406153752) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738601) (lf 639588122027474952) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 6641530511650192507012) (lf 3424599) (lf 1044949473094860826) (lf 6641530511650192507012)) (node (lf 61026049810447) (lf 117657073221718) (lf 61026049810447) (lf 61026049810447)) (node (lf 1761367) (lf 9298194927933650157598) (lf 1761367) (lf 1761367)) (node (lf 70926084202545) (lf 8781415865796572561416) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 8043618172539877081226) (lf 10470121500) (lf 8560289139485441769508) (lf 8043618172539877081226)) (node (lf 1515699) (lf 116558702215196) (lf 1515699) (lf 1515699)) (node (lf 9150593986187708924056) (lf 9371954901322555981888) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 9445854497302812360888) (lf 999883789067599898) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 123708011454623) (lf 963856091493089308) (lf 1153052360450244718) (lf 123708011454623)) (node (lf 12148121757) (lf 136353669906516) (lf 12148121757) (lf 12148121757)) (node (lf 17248821457) (lf 108863664783430) (lf 17248821457) (lf 17248821457)) (node (lf 70927023808625) (lf 129757942481000) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 1138823) (lf 141304359002337) (lf 7305631307199385174030) (lf 1138823)) (node (lf 29140078370853) (lf 86870747643934) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 139654889193596) (lf 12953575599) (lf 12953575599)) (node (lf 13134604255219359170596) (lf 114361222987796) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 774704907278172292) (lf 3457321) (lf 1062946279015186452) (lf 774704907278172292)) (node (lf 8560118009301034107016) (lf 954868683447631936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035271) (lf 9150341751067296202780) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 8559928836122088685576) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1253401) (lf 3408231) (lf 8191147090228696973344) (lf 1253401)) (node (lf 1450033) (lf 1117018065000661092) (lf 1450033) (lf 1450033)) (node (lf 48934106603545) (lf 9150485872852442087464) (lf 48934106603545) (lf 48934106603545)) (node (lf 1859795) (lf 8191327221019652587528) (lf 1859795) (lf 1859795))) (node (node (lf 1286285) (lf 14362435670) (lf 1062958375522320432) (lf 1286285)) (node (lf 4362543145) (lf 105564391079976) (lf 4362543145) (lf 4362543145)) (node (lf 138553499271380) (lf 9371981935014948159574) (lf 138553499271380) (lf 138553499271380)) (node (lf 208915800236154) (lf 972867688861466660) (lf 208915800236154) (lf 208915800236154)))) (node (node (node (lf 172037) (lf 3195139) (lf 8191147080333092323342) (lf 172037)) (node (lf 8412526037914533249156) (lf 1144021519011135528) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268019740704) (lf 8264916047727113371672) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 108203214782563847118569510) (lf 114362498310214) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1204243) (lf 3359031) (lf 8781650059574266019860) (lf 1204243)) (node (lf 8633913990596238000266) (lf 963880280748900424) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1925315) (lf 9298113862040845713436) (lf 1925315) (lf 1925315)) (node (lf 139104127639781) (lf 6272586614173472079880) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 119307817394325) (lf 3482023) (lf 1062968270053376032) (lf 119307817394325)) (node (lf 864788446912544936) (lf 139651063988336) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 103972048137830297584173128) (lf 7822257251347178405932) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16712114357) (lf 792711609138413582) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606218076303) (lf 774702708119928856) (lf 8781650074967428808752) (lf 122606218076303)) (node (lf 1531963) (lf 11543642156) (lf 1531963) (lf 1531963)) (node (lf 123710025162911) (lf 1135043453861691504) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980549869) (lf 972874285931233328) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11208302727) (lf 3260687) (lf 1071986463216615438) (lf 11208302727)) (node (lf 1384489) (lf 95666840666158) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 9150485864056349065240) (lf 1630403) (lf 1630403)) (node (lf 57731273498697) (lf 129756869058648) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 83418980732527781374738436) (lf 3293509) (lf 8560027925209495666714) (lf 83418980732527781374738436)) (node (lf 11879686285) (lf 1035944475614822484) (lf 11879686285) (lf 11879686285)) (node (lf 14430134419) (lf 8264898036627138740254) (lf 14430134419) (lf 14430134419)) (node (lf 13503584177088541540398) (lf 6493992579054663139336) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 32437539397651) (lf 3441021) (lf 1062958374717014052) (lf 32437539397651)) (node (lf 93091568007182266614972436) (lf 123155503644696) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123709622493337) (lf 9298276000423524368428) (lf 123709622493337) (lf 123709622493337)) (node (lf 70926621024345) (lf 999880490532716564) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 35736342732825) (lf 1116976279800709144) (lf 1044953874765250648) (lf 35736342732825)) (node (lf 16980123835) (lf 12885819456) (lf 16980123835) (lf 16980123835)) (node (lf 15101321425) (lf 98416223944724) (lf 15101321425) (lf 15101321425)) (node (lf 140204578824383) (lf 15839395980) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 110511187370119) (lf 3293467) (lf 6493992585651732906004) (lf 110511187370119)) (node (lf 128104447402121) (lf 1116991672963498036) (lf 128104447402121) (lf 128104447402121)) (node (lf 963880284776317062) (lf 9150611964845915668504) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129453998121) (lf 738667313829806088) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7822230220957683957892) (lf 3277145) (lf 1062971568185655322) (lf 7822230220957683957892)) (node (lf 97318524477583) (lf 1135024766928781398) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215151126) (lf 6862963506918730334248) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577380161132323209264) (lf 8191147077034557440008) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10805813403) (lf 11275427880) (lf 1153051257985826852) (lf 10805813403)) (node (lf 2023609) (lf 138548935098396) (lf 2023609) (lf 2023609)) (node (lf 1794203) (lf 9298113886230101524552) (lf 1794203) (lf 1794203)) (node (lf 2056315) (lf 1153006176398475290) (lf 2056315) (lf 2056315))) (node (node (lf 123708011454617) (lf 107212853608476) (lf 1153051261475487832) (lf 123708011454617)) (node (lf 1135012671697354908) (lf 136353804124246) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 123709622460577) (lf 118759269433432) (lf 123709622460577) (lf 123709622460577)) (node (lf 70927023743041) (lf 140753327194240) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1204363) (lf 141304358772929) (lf 8560009904213916385294) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 1134993976845107230) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325087) (lf 8412417942723020161048) (lf 12819325087) (lf 12819325087)) (node (lf 134706081112293) (lf 114361223086112) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 774704907278172292) (lf 3260715) (lf 1062958373643272212) (lf 774704907278172292)) (node (lf 1342104577746755618) (lf 1008911878976176192) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 128106595147913) (lf 7379535384781250838556) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129196200) (lf 6051198663690790535176) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 48929945329673) (lf 3228009) (lf 9445525687243228184608) (lf 48929945329673)) (node (lf 62125695688745) (lf 126453166243942) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526426882121) (lf 1008898683024703528) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007157) (lf 1062971566977695752) (lf 2007157) (lf 2007157))) (node (node (lf 52229017165839) (lf 15301959780) (lf 999913478297468976) (lf 52229017165839)) (node (lf 8120639529) (lf 123156577386536) (lf 8120639529) (lf 8120639529)) (node (lf 138553499222172) (lf 1117015860944175200) (lf 138553499222172) (lf 138553499222172)) (node (lf 17249050875) (lf 1071946880663797796) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 936857583674245134) (lf 11074084997)) (node (lf 3154452519) (lf 1116987274916986924) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744817) (lf 8264925054926368129048) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777095) (lf 1153030368271532102) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161191059) (lf 3391803) (lf 6272613645666841002010) (lf 14161191059)) (node (lf 11879686315) (lf 1035937874786959432) (lf 11879686315) (lf 11879686315)) (node (lf 128657491771530) (lf 9371909845535072895004) (lf 128657491771530) (lf 128657491771530)) (node (lf 130307833233580) (lf 8559982879317617229832) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 101715631349897) (lf 3375481) (lf 8781650066171335786528) (lf 101715631349897)) (node (lf 105564995944616) (lf 1144052856904466556) (lf 105564995944616) (lf 105564995944616)) (node (lf 123709622509781) (lf 9371783753541599313964) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443547861) (lf 999877191997833230) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191075032088930599054) (lf 837753102903230488) (lf 1071986465498316848) (lf 8191075032088930599054)) (node (lf 11585104751532957909018) (lf 102266258800686) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1144037465621479638) (lf 135799082385416) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70927023726687) (lf 1071953477733564464) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 13355835527) (lf 3195157) (lf 936833394820726804) (lf 13355835527)) (node (lf 57727112224777) (lf 864790093830291508) (lf 57727112224777) (lf 57727112224777)) (node (lf 827465) (lf 9150539907251877609496) (lf 827465) (lf 827465)) (node (lf 62129454243881) (lf 1112519964743286878) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 117108257235091) (lf 3227975) (lf 7969786158045244817434) (lf 117108257235091)) (node (lf 15906218149) (lf 1135023663659057236) (lf 15906218149) (lf 15906218149)) (node (lf 12544308436063486623764) (lf 9297942726354516951070) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 140203773452463) (lf 1062939681140015112) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 87421711769747) (lf 3383707) (lf 129756332064804) (lf 87421711769747)) (node (lf 12148056213) (lf 138548666662936) (lf 12148056213) (lf 12148056213)) (node (lf 136904298930377) (lf 900815590502498350) (lf 136904298930377) (lf 136904298930377)) (node (lf 113643491687329514818043960) (lf 1153002877863591956) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10625756950164884652056) (lf 1144021517937393688) (lf 1044957173300133982) (lf 10625756950164884652056)) (node (lf 16980074669) (lf 117661166649416) (lf 16980074669) (lf 16980074669)) (node (lf 141302345490649) (lf 98417029251104) (lf 141302345490649) (lf 141302345490649)) (node (lf 9445881521099733975230) (lf 1044953870201847896) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110512261111941) (lf 3440927) (lf 1062939681945321492) (lf 110512261111941)) (node (lf 101716168319113) (lf 1144013270727770164) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 1143997876692451352) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487591464) (lf 114358605643784) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5838675991) (lf 3277151) (lf 936838893184253984) (lf 5838675991)) (node (lf 131403519221903) (lf 1026943873429831776) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110881991) (lf 8412490009113151242280) (lf 122610110881991) (lf 122610110881991)) (node (lf 111830139851395718072385586) (lf 9445525674049088651272) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10537361549) (lf 11678081070) (lf 8560081977201117233194) (lf 10537361549)) (node (lf 1564839) (lf 109961766567966) (lf 1564839) (lf 1564839)) (node (lf 14698569883) (lf 8486529204579442917448) (lf 14698569883) (lf 14698569883)) (node (lf 17114833147) (lf 891800696545394720) (lf 17114833147) (lf 17114833147))) (node (node (lf 1008911880453079192) (lf 1135014318951071772) (lf 9445804944504986124382) (lf 1008911880453079192)) (node (lf 1564735) (lf 136354475212896) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 127555362455656) (lf 1859683) (lf 1859683)) (node (lf 70926889590849) (lf 936830095883141134) (lf 70926889590849) (lf 70926889590849)))))))
set_option maxRecDepth 524288 in
private def p33793 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18be1d7837306e225dc59c8095012226dc4df8a9b142a18bc11f8a4b062a1b7c57787f715f126fe59c8977157e034400f800f07520ed407a83af002e153404489bf1526019c7568677154d26fe0078017076a15340448549167225dc4db8abf01a21cbc00f83a901ea0e341ba837306e21d3404980910046144452b87110c9649fc0e388b315723a9450949b7936e007c00783a9076a03d41ba8371012602444df81c7139d295e2a48abf01a21cbc1c6851114ae22cc546cb0b0fee2c02459c34103b6048c4368355107e22ca52bc37106de025404983cf0a9a15243b2874d12ee2ce43ee87df0dbe13ec38e8603254a20345468a57047e18ba55fc3b5075e27044e485491513272c40689d2936f007c00783a9076a03d41d7837106de02540498241257a18bc4db8a1586e20dbc04a809315120f3c3c4878315f21fb457a49cf802e003c4e78aeb142a03442a68089157e3a960338eaa937f007c00783a9076a03d400b89bf139e2bac068854d09fe022455f8a8580ce3ab44ecc4831d4926fe00f800f07520ed407a83af06e20dbc04a809304824af43178a85136f15244db89bf13b21e0c1e749b781a226da542c37506e20dbc25d80950126024454483cf0f1216fc2e385e1037926de1da837106de02540498017001e15342a48089136e2ae454287f9079e1e2456452bd876a0ebc00b800f153627042a680d101122a4c4dbc0670cca3ab2317c72f06820ed43b283af071a10041b688b7108622b41aa835301a2085410b821b139226dc4e6854913b21aec31752a18e621dba59ccb3912ed24d649b89349673269c59c92a113554ab640687f515654a86950856313661fd44cd52a1a54225ac4d987f50fd2266c4d785550abe263c0338593132625ac00f800f12de03c495e4b39934e12ec59c92ad259626ac4cd8559100226bc1f68598a5974b2c9568b392572269c4cd880125420084007896b135e263c1f383eb00ce260c118897b042e3b62950c017001e4a82965cb39255a106c3a789a71356154496287df0efe266c40089aea58b12ec04980910046008400b800f0b8249ac0f581bca55b4b1495652bf8e820d92956c017001e4a8459c85d501224b2c20d8093038626ac3b58549255a115495f83e906754b2e2f081ef03ea26ac956c01f001e15542af80f112d6263c4c9897312de019c0678eaa8863231c2184b39967217b49564eab812602447468eab03423a6a964c74f084a1f7c3f0871505f20e2a962c56313554ab696289a6a54b2b3c57e846115712ce64d392c5255a4ae44d392a516721dac2b185490baa4afe212874f0fbe1c5495f4b39884a1d3c4d38aab10062ce43bf92c78baa1f7a956d2b9134e0cf496292a59356158c952855f1316263c19392ad1de54b164c5880d13354b0e961880d10022aba961ca9f10062c1a960caab101a2c1295fc0930122007c00b84250fc2070c17c811507154af606792bb811e39c2850c467214118de3a586cb08ce18da95cc4a109894ade4028b00a56b20fc43652b38b7a071a958c3470e9e1e2438e52af86f21c721b2c34506c94a9600b800f254927664e589d9100a2702956c06712d54aae574846115994aa609d8088a54f102414d877b077b0d0c1de52a5894e021a951c067131d4a862538088a53f1fe4553529d92be23b2188c77f0fb90c3e187837f06214a6e3549296a53306241005297812a0824159529581ae2354431c92d10c54a4e26784eca52315dc0b4528f8ea604242678508a4db1d34399926ca4cf1d3493346298ea2093c305864882a318a4382862e829305441ba8148a51b0ec40a7838505254a2e6b88db70fda36e2944c73f0c494a1e40f841b0fbd4a161d88294a507010c92e5281829e05340c2c185011e010404c444f875a07ac0a7443f889e10fc1c5527f89fe11da490c8d70cf620ee41d89208137023c17080430135234e49e88d2a4fb01040c98098a4f70ebc3ba52798a7a49de468894f11e511e622b8478a4eb1d34939c3b30ee949c659e8b050ff22aaa937c109029d0a5e125864c85230a441b98296a4db0ecc3b9526b820a040c2e084bb005549a61da8774a4cf0ed43b95265812202c2931c2530c061922930c7330ed9497e04880af0162021c042811108460ec490d52438916490a92ec08f0135496e4a6889885a70b4c04d52598336495e02880a4a4ab00c412f806c914320ec45052538d4612fa448c9031121494635186bea49f487c14e489b929e226a926c049014d492e028924985da029a90fd21f1135491e2be84bea48b00e412d84852487013c036524185d60a7291fc7310ee148f60108013059e026a91dc03904ba185411052398512021a91bc087010a0ec41475235875a115249dc9551275236e4a688daa4670db4456895f116d48c613d8086a45f0144053522d8506021a070c4270efe0382915c2d50d7d48a64a68850825f04bc1c55227908a48964a6886ea447028c910c871243f253c429488d927a223290ec72b0f29205e26584f681c31d3c2dc88170fbd036e06d80e10055486e3a8824b071507c61d681f1029548663a786df242f094c3275215a42a36cc3358d2aa42b194c32c8d2ca427194c32b8d86a423092c324520f8a9e482a906c6530c02185a905c1090a1109d6143827507154826030847ca40f0e3c21952058c0218d23acc7450eb1) (ReplayFast.packedGroup 6 0x26ca560cac90fde2b02598c6750cf22b0258fc98b156e17fc56cc7f31365270600f800f01e2024c04881bf13ce2a5c4e08b1114152ade52585ff003e003c3a78ab70efe17b42ea85930b1e2b3c94380f1142e2b644f38a9713822c460e58b1095b3007c00780f11012274c4fa8ad903a22c460678b06961720244d34a179416202450b4b07812602447fe8af5a0de068482d4aeb92be24fa53dc39f0e8a29ea574c9af0ffe262a44bc937112d2b9e22a837306152b3e04980910b7206fa55fc09501260d1c3c483ce957b27f43fd89f4956f2adc2ff4ab981fe03f45084ab7935e1fec4d34aaf9566202c5854943928a250a553c42709f61702544c99b100e1fc459a4a87a56a2522525ca4b0bfd2a0e3f887f3153d292e525899a94f709ac3af8a6f912e24dc4a34a4b900e269a4ecc80b154d273e1cf874506821c9c10b89cb8ebe0d4c4e3ca85128126fe21381bc8387139c07b41bf837e0e040e149b7a196120c86148b39082232a435c94510d517fe2ff89aa8c5f031c09145ff96721d342ff88670c5e1cd42aa876f136e29a2317cb390bfe18bc4bb88b310ce29a43a689bf0ede26de1d789b714bd26fe3988a7b100229ca459c86714ca13bc0118017001e158c2af808908ee26f45318067157e29bc457846114d522be3a6873315be0dcc3b748678e9a1cdc1d4876e8bff18bc277874d12ee2ce40118021003e005c007834d0bfe1dbc3998735046e219c2b1855f01ea022423b89c7115e27344df8abc915f086c23089c501a241f43358ac090cf2ce43a685ff0ede1cc439a8a568bff25dc1c8834d0c5e1d2c277874d167212ec0498091003e003c288836f06e20dd41d78765076a272c2af855901ea22bc2ff8a97153e270439780d101fe22cc54189cf1566295c3bf87df0b42170440b81bd11da072442188670245273e3a584ef09761ef42d1840d0b7e096485948b3812a024c1e787830f122abc3f58ab28bff13bc011801f09761364007834d01ea0dd41b8836f0e962a2407f88b3159e132c39780d10bfe1c444e78a8b0f064ac458387ed1615273e397839106821d2c0498091080209641aa900320c222b442188ed102e16840d081c7142517fe1c88341012a024c1e7871d151617fc200825906aa422483088ad077624e642189390dfd22ce1c8880d15b203fc39780d1116522de94e8866915f18bc2778023139615642af83b5075e25dc1c8874d1672005c28888af08fa2ae4544837306e20dbc1c883410e96025404980ff156e2b3c4e789d914961fe40938ae310ce1dfc42183cf116e2a1c200836c95732a5c4e08ab789961cbc06880ff024a21a441e8a1591d6137a457c9cb0ab2157c1da8765075e25dc1c8834d068218bc59c8021001e144450a8237115e2a5c4e08aa10e5e034407f821b024a0d5c5428868915f007c007834d01ea2a2407f88af159e2c0457e80d10cd6086c83e48af87220d040ed880d024e2b6458888690e5e034410d883d115e0d5a50ac021001e180c315862504621aec9618b31256e2a9a4e5c3b5075e18bc277874d12ee2ce40118017001e022423b89cb0aaa2adc55c8067157e019c00b802308ee0dcc50a4adf8c06192a50ac4c1142a19dc7874a15869a00840078b1f0c96180c11b8b110436285255fc66508ce3c1255cca93157220345604ab7951227024e5c62f09de005c00783b501120ebc4bb834d0e9a2ce400f80f50ad2272c4b54a8592aa22ba4e5c02309de005c23b837306e20e441a0874b0a2203fc4e58ab5152e019c4e789d9024e219c42188b706da101c200840515c62a1c50785b914cf1e243ef49d986ea0dc40498091039207440de8a0e939f090411f8ad5148e193436f8ad90fee2b8a4e5c4ef002e008c23b80d1150a263a12cc3910682097c12c923306ad272642188b706d918be3a689771672008c00f8017001e273c3b783b5075218bc2aa85490abe03d45668a67139211dc55b8089137f0344542462f96721d344e7876f075e18bc2a689be8c5f2ce43a689cf0ede18bc1da83af12ee005c00780891396150c4df4895928a22524e5c74d0ede0ea41da837506e2024c048801f001e03d42b48abf14d22b3c4e58ab901a203f40338ead13b2284a55fc74d0ede0ed42b483a9075e0dd41b880930122295c55f8a5f137a1fe407e8a7f2566282255fc00f003e1d343b783a9076a03d41d7837506e2024c0488abf152e270454980d101fa019c5738a0a93b327640e34abf801e007c3a6876f07520ed407a837506e2024c048880d0ff22afc07e8adf141e4acc571491592be245256fc093012203f40688adf159228840338ae7838e3ab44ecc4ff13b12b7e3bf87df0b7a285a52bc4bb0b2d292e56f8805152d273e25d87310e6a1cdc4e78a4b14cd273e39a87310976273c525c5490b2d271e4e38ad1156a086c0338a158ce23b724e7c73112ee2bd44e78ae710022bba4e7c73315d2086c39a8acd00421cdc0078237003e005c2b1855f01ea27240448ab701a2019c74f462f875e18bc2a18555137f2a6c573880d15dd18be4df83af0c5e2b3454b8549159e203456c49bf87520ebc52f8a670a9229a44dbc80d14e518be00f800f07520ed407a83af12ee005c288872f0c5e2afc06889b70a9a02249518dc0936f0d041c6837506e2024c0488a9b06aa22bc41e8869024607240e881bd1421)) (q (ReplayFast.packedGroup 6 0x23b630c871c90d32a5c4a486870d1a27f4550484388c22a822ffc413107e03ec288884115561d143f78ab30e9e1dfc0708a0b10d21c1438f873b0e7a1ce454b8a5f15420e54333875f127e210c47685ff0fbe25241bf864b08ca273c54d854713fb118454949cf8202132c27c45ff8b4216d42ff8a9a90d31dfc3a78869152617543ef894906f20dfc5018aa10b1e118454b49c1938e0962434c5d50aa615842f68593138121063a689fc882720fc07d880910821d3c3bf886913fa104c2a985610baa1f7c2138a1b0e9e27f44eb8add003e003c2f6859313f203c458844138e9e21a44fe89cf049617b42094a038046005c3018adf0e3a13f423b4413939e2b142098a910efe1d3c011801f002e003c5678a1b140649fc23b87df11d214fc2a584fd06f2190c56e89d70e3a074439e8a7701ea03445834a0381262b7c58a86690b2627e40e681552195273e4a485e10b6a16e44e749fd87664a824e7c01708f2024c0488ac516462bcc50d865d08ce4494873819b208121a64348687139d21a6434868d139f17544a4c77f0e9e12f44a44869897a12ec0118021003e21a43458ac50b1e2c542308adc90d31dfc3a7860f0d2e1cc42aa854909b21c741bc92c690831fdc404883f01f62cf43a683b30e621dbc34a8555133e2b245718461163520fe41f884101f620fc43483b30e9a1cc43b7868b004612f4010899f0c1e283c04a8091139e1b8c212824706160cc435f8a08907f03ec1d5883f0e72267c4fe8b2d14062a224fec0fb075620fc39c899f14062a244fe4a038e7212f404a80910e9e106c18889d90dc61a1c30187bb0c49276612383350615267e3a686910edd20fe4d380fb107e19441f583e707ae14444cf8a031356201c5458a6915fa0d0c39389d8941f12842604a09811e3f5a501ca3f100e28ea4cfc0fb107e12f41f586bf07ce1a54260800f004208e44c1899f12f608748af483f8756269c41f874d254120fe41f89aa93fb2cf43fa8b0493db128c26149e789fe17024f0c4e10e39276610e89cb8e8a0e544e549cf8efe1f74957877f097623a455387dc92931f7c47488b5884a1b8a434c869160227645964869a58221a44038a9e90d320244058b0089eb13d4938484190822a3454f4841a55a4a7c59a483f900e266a41ec7450e4a205c3af8aeb11d917fe080881689eb2a0c557412794fe034c57140fb9496049c2ff856101f6164c27a83e515d113d6288898312ee263c574867907d2273c4bd441388422afa1aac841116909661a0835481f7049c2a585610aae17fc3a2851109ea278c4f689e913de0e7c39286790ebe24fc42188ed01f616842f0881710d204044f040fb84b2144420981270aae13d44f6854b13de17fc39289e3073e1d142b089e90cf21d7c49f884311da27f407d8137107a2af207dc54b13de155c4f680fb107d09662ff84f513c60e7c093855713da1c943a285110ac227a433c875f127e210c476854b13de050c1d6883d04b103ee28880fb0262041440b89e113ce2c1a41fc56113d2152c00b802308ee20fc4a449fd824e158400b800f010d25260a38eab03da278241fc065090a051c2fb909c89eb049c2ff84f503ee2c2c4c544f58826049c2a585610aae17fc288894909ea131441f48e98e9e1dfc3ed483f93ea265c4c987450126024439284cb09be23a442188ed203220fc86249f5839a262a27ac1270bfe155c2b0854b13ea04ec28889fd0bba280c4b985b9141213d454d87f315f1282657187f3152d280e5018a270b721fcc51a44f58b4225cc2dc84f515921fcc54944f5873e132c3928745011e19e43af893f108623b427a84851cfd27f60498091037e285a4fac7450126024428889f49293104c093854b0ac2155c2ff874501260244288894913eb17540df8977073e27cc5078a0d0e4a19e43af894112aa28442658a1493e7023c5838f5713cf024c048819f033a3fea4a4c949003e003c093855707ce03da4a4c1270aae23ae25d859c90db25544754413882625ba41ec4cb0e8a20f423389f30ea221a44f08101102e16842d48a010efe4a1c4f3880913e921a60498091037e04142dc81bd140210643f989e6907f04040d08816907b024c04884f909ea04042d081bf13c1104e04785ed0bd2104c0b98f808827024c2f4808f1ed509664fe87ff13cd049e55b8127136504a65438124824f17fc09387e7135d049e4b58a4b163e164c55b85ff0e8a14441d0812707ce04a40e481ef13061c9c4bb896f136625cc066841301fa09640918a870ebd04a658f812907ce292c2c98093012225bc2ea81bf1306033475289728253049c55b8a4b0bfe007c007859301e2154c6e080671581049e58f8a4b003e003c2c9812707ce03ba093ca4b163e14442ff83a1107a04a41f38127024a024c0488017001e4aec2ea8089037e151c55c412794962c7c28885ff074220f409485930126024409385d5037d049e1d0851112de033450480fd0396049a094c1c903ea07bc094812701fa0f9c4f080cd141120f62ff83a1163e2adc52587450a2221a4436883d107e23ac4a48a650e4a1d7c53983e7145929ce3f78675146928b63928511145a29cc59880d10a8e137c2658aee9d4b072c5834a65963e292c7528593003e005c00780f113da0f9c53280cd01064aea752c58f1495370655b85ff146a1fbc5164b398fde) (ReplayFast.packedGroup 6 0x163c1d6845507ce0e0407b814a881f038c01083ed135d075625d85c3081e16fa071c021135e21a40e481d5130612f407186e50a9d038e4c580e30a2207540e48869147620fc27a89d90126024425d81bf0b7e04440de841f07fe168432887671366261c4d587470efa0e6c3e2876112bb2bac4ae454f9316024c0e4809110d206fc25d81d5107e16fc07184ff022206f41bf8753130619342a7896712fd153e04981c9012221a40df84bb03aa20fc2df80e309fe260c4bd89b312fe268c4b586cf0a9e4664241898e92f7076c4cd4967812a02444c940e383aa07244348a3b107e13d40e48093012212ec0df85bf022206f420f83ff0b4228ec4cd898b1366261c0ec81db0e8e1df44b7896b0f8a052c4b388b301c513d63f284f5024e282a41fc021135e27344348093039202440df85b7130628ec0ea84bd13e220fc4ec88210dca26ac4b5899712fe148c4bd483f8fca20fc505c74d247d273604981c9012221a40df8021135e27344f8c5df024e27624e6c1d510d207240498091020a06f401089af070606fc4e685d913b127363f28a09107d260e0498095012227c2434c1d510d2260c4c589d9004212ec5058a150b8e26cc3f98753139a26ac4d7854b1411282e5108a1f0fe6049c50d874d141227324c1c86913b2075425d85c3142a284c50587f9144121a60ea84bb1306176407241d5804207240ea8acf10d226ba504c3b5247d273e20c882e932745fc81c82ef237925ee04a809112f5260e2e180e492f745ec81a82ef235d103e0498091083204440de41f1892e13020eac9cf131500860f88791039212f404980950122266c0ea8983004225ac0e98973083206f41f483d5070a25ec4c3830b12fe0a6c3609180804303940ea81f10f2212ec010840f0a8a165a207c4bb258a106c2df402181ca260c0ea81f10392008420740e58392024c04881bf142d00861d6802101ca052a4c1c1f10f22231e25d859a8043008c010800f002e0424935440f83e21e4452b41d583e202440e4899b0f2212ec049898b100a273c0ea81db03b2276441681bf147625ac4b785bf020a1544463814a83e307c4504898a83e3298c50a8a5d141207242078455082a284451f8a5f012a07c44bf898712de0fa41f281950b2225ec4c18993053603448414a3f839625aa508ca3f0976298c50a8a5d0392103c22a841b0b8e0e0c1c089d90f22152c0a58a1102e21674275877113561f9c4d94a1194c6285452e8117141207c60f8896e881f29744ec83ab07460ebc1d6838d0392297c5318a15142226ac4bb897f12d6260c3a287e7047e103c0e580fd068226cc1b6896f0b6a22ec2c889971216264c29188f1102d298e51f897294bf0254048841715cd297651f89730bb228521dfc34302aa0efa525c343077d28fe50481c9097a024c04a8091159e06fc2db8a3f0bbe26cc4cb898b0832209c0de89a713560e14082830b12d625fc37285230d9a46ba51fc1c9141227e44c54a3b8126024451ac37506e206f24fcc093012227e2516c4331197232c466895b0f25231e0498091020a06f41ff81bf0b4226cc07187470ef21f144638a2792be2572504ca090bb2276440189a69413282450bc973142b024c0488a1121c2066c81b4a11812602440ce819f201528260e4809301222b3c0df85d913b21fb44d94a038e9a0ecc3b74a01834205620f8c18f032a17544c5896b075a07c44fec38108a9038e0498091020a038c0de89830832481c4c548d1929e23424fcc41908aa0dd40de49f58d2a49ca4f9c111099e142a4f8c423061627be1c281bc93d3237c49e885493bb0294002815893b3023c7e049d7919623344ad49cf8392024c0118021001e005c04881d5037e16f421381bd24d6266c0ed896a83ab25cc0ea899a939b25cc0e8896a937b04ec042494981a2096245ec95f117921a62c9884392de27d44b9483f93162b644d545ff8496192a093c9a7107e163c0934413882e2762093c413107e049c3a7877f0baa4a1a093c0fb082620fc2ff884107ce164c42180930122007c00780f70bda17540df88690fde049c4f98a2090d3024c04881bf15ba29dc50d80d313e517fe07d85ff0d222ce44d5484393f21fbc50045ff8ca203ec209883f0b2614442ff87ef15c62c6c421856108c22b02421cae30e4a28043a289dd07ce0e840678a7f13821d7a2ffc593097a12ec04a8091003e003c434819912921b844e7884301e20f9c4e686950a92171c4eb89bd15a22b8c55a85ff1599275e25e86e10b2627c44f48a010bfe27ba4dec093137a27cc2fb90a520be06844eb49bd819e034c4de49d78122023c79649cd803e003c078809301222cf456e89f913ae17544fe80cf20ca401c0d090b692931a2c3468add162a1184562486981260244434868b129121a625e809501221b8442189cf139a29745718b1b16521b2c2308868939b164c00f800f139e03c41f3801713fa21a423f84790d2e152495585ff14d62c3456889cd01a242824fec6cd0d92294a4e7c5630ac21a5a434c593012602441f388690abe252650d85d503de06fa434c01f001e03c40478a63156a27140688f5c8bff008c00b84ef08fa21a423386c90bfd21a62308ad490870cd418745ff811e3f32209c5ff082620fc07d886915561a542aa86911526210c54b48698bfe104c41f80fb0fde2acc2c785d510d1))) (q (q (ReplayFast.packedGroup 6 0xada90bc5ad242723fc470521191b62112907c0590109482e3e785bea413042c087802aa40f48a40525205817205628d7d24f015546660098096a1cf081414e50b78e2e18b2859c63f08e9428617380a6a13b0164015415b85660ad410183b7107221cc0ad5089908a236c23550838282022a832cae3010541860249248a0bf0bbc14e5041840e00aa81bc63308d9402e23690078da624bc4715003807e09ec0414ffb85ce0aca755c0bd02d13a9617f926495d701240524a8785fe02ca4e5c05f0169261e0d08a01000a02924b5c63f08f125a613982850715257e02f80ae92ab48a40534953812a016422b8aea929f014c92f494d8e4e272a41ec515107918de32e8636811b129c046493d8bea283a49bc095130524b601e8986924b1d244b5491f85763ef2169c08f05a5242e3a492048c6b1d2431a44f78e9613da40bc74b102d1d763a2875c8ec31d143b0475b8e8a1d6a3afc7450ebd13e63a584f88f8b1d1c3e247c78e8e1f1a3e1c7470f85233632a921286a70d041a9435786820d5a462c095150d230e46688c2914723144514879918a21e242dc8c510b5002e4a7800a9117253c44548f1921623c2488c9371221243e4aa89529207255448748bf92aa22fa43dc95f10f523e6481896891ef24b447b4839927a20e247ac93d123d239e49e88f491bf24f446f4835929a20d245dc94d124922e64a688f8899b239c266436d91760db241bc8b906d9002e41b800a907320e40054835906a002a6e0c093012206fa5eac175013128263a68a0893eb1d344fa483f882220fa2ffc7510bfd21a626b886886231d3c188499f8766267a457c683115d2b7e3a88ade967b1d3c9434b3981264a4259ac74d24d12cc63a6926096531d3493d4b238ea2498a14bc751052d05ae049816a82cf024c0b3416d812605b20b7c09302dd0ade04a82b685630254158447d88ae11f223ac45708e902d604880b4963f115c90447db8e9e1f6a1e7c347079d1f8e3a787e28fbb1d3c3ee42b5812a0ad2159c095056505a6049816889b3116426c409d811e027204bc08f012d1dce3a687728edf1d343b7476d8e9a1db23f0c74f0fc103161a580c48ee31d343b8464b8ea2192a58dc751242d193e3a8864e8c8f1d443234b158ea24842324c7510c9119363a8864c88f7115c23d447788ae11da307c45b0c1d084e1a482128167024405940af812202ba04cc08f01312c463a9920e935f1d4c90545078ea6141a287c7530a1d14263a985088a1b1d4c286470f8e1e26ba093c7e5024d03ee3f280fa961b15149474b0b85924a6a583c69124d92c06047927c92571b542d7892b11ff24b447f4afd91a2211a57cc7bf1b712b562ba8ad495d700fc104802a95d30bdc1c5492f920624ba573c7bf0da92b6609a8ad883f3211c429806b014a045c0cc81f895c7015402b838a95b32b6407849d9811e276256ec02f023e01aa56cc01901052afe047818d00760262427c8c5109d02360a082890117022c006808c927717bc26346ff809e2afa11dc36d0dfe24ec45c42338476004c11940b18122017418380b095ab15cc38e4ad1894e0212145c28b07152a46450887690e3253c43848879522221a567c6a10d3e180c3274acd807e0a0c11d4ab9812215f40db8ab8959309840004ac584520a42560c459097d2afe090848900d527e604989f8957b15c42cc4ab982d200640574ab78f0e1f7a181c30307152ad6029803d01052ace3e883090dc92abe090806a95572f745ea87f117b1142e3a9850a928b1c74539845b097d21be43780d7129a217248cc945123122ae46288aa954f133c38e4aa18baa139c2cc4a9f84c2490a54dc04102f202f407b4a97803608d2549c34d01ed2a46496884a90bf04144bf484984c204840004073929e217a038c93d10920006039800100e12a3621387de889f041422749f38ea627ca545c5bf0ea604442854861927a2182477c94511dd2a2604889cd0b8202bc267854100b6142a543c45b0d6212fa0eec1dd10de25344404a838ece20a253fc05324c90fb62b883ec94ef12fc539c6ad0d561c72535c23706ba0e2a163c5f10985027e0478043058e027a534c45b0e39299e35784be94cb082411845fb8bf6131a531c1350109297623f84c294af0b1c9414a3f8bc6131a51dc92d110d226644c894d1149288604889f1001a02ba50fc5710b85285e2b887cf0bb2170a508c08f1421285604980bd2521284e0488a1180a602ba4fcc0bd0afa05a24f8c09113b3063404c49cd8ea61d3c2e349b38ea61d3c2df49af86f61c6432449a384fe02224cbc83b11ad21d60c782008f5b0d3411b47a1925a21d2228c7a10f5a1c72220c44108a20e2a4c9c34b069200aa454c9031151263e00f8011013d261e14581390111260e35484be92ff021c04283b1029525ee0d581ad071525ae120920492cf0ec40a748c789721702434c10d0a1121463a7842114cd1f7e3a787de907f1de43a387e90d9a1f0a3bac4bb09ce16722a7c0a500d613d6428894d1089103e57489aa87db176c2cd41d58e9a157c4fa41cb80da039649e884881c71d343ba4021804226bc07283ed01c503960e580e30392153c20784f501c6072440c81d501c9153e46384f5804226bc0e580e303922094207c9f912e5072e07180210392003c00f8a15081e25bc0e781cb135e266c4b585d50bb2) (ReplayFast.packedGroup 6 0x250c4994cc38cc6330aa1bc8bd12a150d633a865f1b0919de32e86730cee34aaa19c4831f8550c63a8874f0dc150be024806ca85b12e404b8013056d50ae0308478a85350a4243848b1e1550a68e184931e01509e9739425a4422802a11c68515bd5086a1094230cee19a46935423a84234b43388daea84319cc33c866d1a49507e5718088a83b5074a0f8d810cde361aa0fc66b0cea360aa0ecd151a2e199c688541b836e284aa0cc1990b81505e02f927ea82b00ec042541380a211b2533c09514cd4d661769358821f043c082808490bf0214043885f048e4d1aa08c4f30a71503e01d9360a81b1efc2d7540b832e0b5c04e540982ee2ce2a03c4f3280b01442355291825e4a42a01c6a9056d500624c84c2a7ff06a405753fd82da009415b53fb809e11aa9fcc11b02e602e406b885d24524d4a9fbc00d003215dc0c0816d012e0f7c2cd53f5878a05b29f9c49d0112154423b53f1890a3c2a9f7c2530c914fb63bf85b516794fae2da8b3d0e2626ba9f4c02b132609341c553e7899e151428553e5861206b405953e3893e01644b553e18be2131a9efc77d14954f7602f9264a7b71de43e153d980b211dc2a58084886b1fb42038434a7af1c0c38385b50a120e043ef470d8e021c3427653d58a4e1d72091c0d102454f4e9e98d171a26195468853d3a7a619bc3318d7ea7a7361432c8d82a7a31a8c36053cf8efe1f7a9e6c571097d4f2e31993c98cf620ec47153c7884e1f8a9e2c5eb27354f0e0c0809ca783136496e42d380860b4a9dfc8c70b7e109c3ee53bd8d461af29ddc89711614d969b28eaaa77306bc0ff53b78ae217029dac5770b31224e906890311254ece25c8598a763176490553af816e2ce29d6c0412757064c04b52f9805e4be29d4c4e109ca4b72977c18d25dd050e2bb816c8263050c098838aa40f481c42252db8e9a1a623c0c6c50d7e1e0496d53a7835e02ba9d2c7af0be6166c9d1c4b90d794e8638b86b48f5b1eb406c539f840a002a9cec453067d4e6e3d78596a73308141104a87835e2a1a9cbd2291149268e09c89a2a72b17642cd4a7788ae29da9c9c64107154e4600c8088a48f15f40e246af8d5e491a9c7c6a30dc94e3602480330a9d27e60db89f8a7172274446822095a304ec5685089891242229c4cae9037306e405753878af61acc25f4aa18ae2064c550538590b64c3a9c1ca11084629fa9c0c2ed01514dfe02c8479129e11da9bec05908ae127493f537b80764d8a9bcc3950eb54dde177922ea6eb182423e5373817200dc9b940d5906a211442e806f042e03529b9d30d10ba48940ac536da6da035a9b8c59b0b321cec3c0871ca6df126c4b5536d800a01aa9b5c457093649fa9b4c0b926591e263c484210fb94d9e2bb81c526cb107c0b65363830202629b0c2db24b94d7e47b88e0a35f0bbc8d7535d858249729adc04f005e122c81b921125f14d660cd80a926af1b4c9aac92f10b14c4e017804925f22114914931290bf217c042535383362baa9a8c29f016e0edc0b6534f91be21ca9a5c05315d225a49a5534d8baa165a9a5c13915694d26088850c851709dc1455347828a04cc1c5529b85ea4a6a9a2c62325b94ce6029933926792ba60578ae924c90c1e183830907154d0e27192dca68308241648234a67f04ec254533d80a6400a181c30106054cee28b81dea67302bc932813902562ba62118ae8a66f00fc0299230a66b05f4999c0bd02d9422637f804f09e64222998c5710b2d4cbe1b881c0a65b06740ac532b8bd6165a994d2dd097d4c9e2ef87dca64b04e45715323803608da096c13d025a0e2a990d21f01514c7e2478aaea63b115c929531b833e173498781df263328ec42b5317908a48a4987530d89ba4c32954c03d25514c56031838aa627066c05253118172035a987c19f01494c3608e80d6a617139c09d80f0a613082415e8234a60f0bbc05453058f6a13ac2ce53038d46491e0499246a603084430752c3a5861c7297fc25f24854bf609092fb809201aa97cc11b00d54bde123830ca333107418944f185d2029a1ddd19905650ee601d809884770ee41dd823a899b13c426652f58d521afa065c2050576087c0658838a5e70b84978c043012d4bbe16d809ca5db218443952eb8e6e0ea43b852e989e611a2973c1a101514b96112802aa5c706bc50952e1816225ec50952df8be6166a234c63308d14b7635392db8d4a1c7257cc75715f14b66108862aa5af066459c52d58f5e1b02969c34d01b14b464548328a59f13cc235505f840a417a966c0bf0e3903e607c821ea5972b5438e86a7097d4b1e83092c589ea01a2961c0bf09b14b06012823481f30d34079c0f9002203ca95ec6a905860aca950c6230c3a4a8295dc7a30e394ade35b84bea56b15fc38e52b3950e0bfc05881ad035625ec13a844d06794abe1828b0aa55b245c4818616a5571af4952c7b515831e8c56a8ac10e394a8e30f861925432b542cd85990f462782915c6a324554a7e0d080a4a5370b0c144833aa52325a4041528f8f5e1af2943c7670bf220ca2c6c58d0ae215d42c387e3105d15a62b586890ad149f641988310efe1f8a93dc4210f121f8a476c61f11d949ce3018648a4e30ba4917526d85de4932935c05f24d30bd49325263815e016c1c55261899e1422097c13f025d497e46d88cea49f188435f523f8412)) (q (ReplayFast.packedGroup 6 0x1794263558789321312ac2c4170625560e01f82830c42130404486a10bae17bca8c83b50e0e1dc2ac0c7bb078155fe1738b0a855f1e2c15786b4aafb1f7c372557b8e82189293fc45724fd22d645a86e0aaf312641635387812a4e1aabbc6030d0e2c52abac5db0b314aa624e92a8a9470114a5155738076025a50ac17d142955c63dd83c103824d362b8934c878315dc0c1859c85e70afc1e082f3056155be35483c1056955b6171925caad70014441807301ad55a62e684f30b59559e2eb84c694c700f45315565826a400a918c03f24612b4601e805315a1558e211830caac300fc14182090c4208d2aafd34701114c2e09d930aaabb04740ef54778076016424c948728ed556e1678096aab318545d041f9809207e2aabc0dd005555562c284beaaa713fc24d90b2aaa3017c9b7554f80924c3aaa6c8c50e3929a622c8a68a62f012498b931eaa9713745a9536982e64da2988c1732621552639a876c8443001c11055478dc61b9c21386ad0b721f7aaa2c6a90565550e260858f0d81550612d8049006254fea9d806caa7b010404b553b908a48a42785539899e141aa9bc0531d4954d610291aeaa67129426255318a8e1432a8cc54b135d271ea8c89c726f1410622b8063208154be0848545029554b63f0885108360fe2a95c6dd097d54a63bc88cb0869549e39495258ef61e4a485c2430d96242aa91c39f0eb554862738596838f04440e3551f8bee131aa8ec41d0615546e39086750eb509663968258aa331c9c1a9551790460ebc50555158eae3fbaa89c7310ed9544621287e0aa1f14542d6550d8f2a542e4878940a6434c8482f55098bb607eaa83c7b30b351f163be87c4a1eb067c87a55058e864a4aa81c3a50e8208b41b25501892e25aaa7fc73707521dcaa7ec3f10b3953ee25e913385aa1b02825d1332036067482551338342066c89954f98f761b024cdc45708b2517242fc99d133600aa40ac8151415043e2118085010e043c42f8139048e0e2a4dec03d137953de1298312a9eb492c02889e9206d53ce2519488a9e3216c48254ef93ea2cd4041530b807a4e44985539781524e5c19554ed807e0d6413f8230a9d7060404b54e9840a49029fac57727e9539e3dc871c8a87150c94954e38ae2538aa70c57703065382a6fc11f29bd539602f802aa9c7175c2e154e1878a05aaa6fc4930001537683082ed29b74e5c19454d98e3a29cc22d93cca9af010c16e925ca9ab010c04c541788ae505a803c63305d6401a45dc8bb0da5534e02f895f08ee066427785aca40b05cc90249a3807e268aa68c213005552eea5d80a6a99f13fca3254cd802205b2a65c059010d53260289036a98f12dc01554c585fe4f72a61c41f071553062b18b34a97f1efc5f654bd8f7e24aa54bc00d152d52ee42c892f0da952e600d862908f11b46471892f0da14bfe01892fea00f401c23654b78ba22ffa676c7bf19d952d636988a3914624c2a59c4992963016423c54af8c06191aa56d21100dd52ae158802502d952a601d925ca94f013c2459243242240daa52c053050a09cc4bd80b490eb111c43a41a78182069c0b454a386be08c2a50c05f12d527e60bd89f8a93f061c22583fca93b09c41038230a90b0b7c3549484a937188c30e871c925702bc932819905ce24aaa4cc1e912bd525e1d380eb029952560cf9206a6bb00ec9ae5493878a0ad291fc2c9247d524635193cd156e12faa47c2350466082c1b0871ca91b0b8c04e5385a80e01449c288e4a917122402784f3242e11aaa44c5dd0985521e251803b27b25002a0cc2cb24b9029646d922900a2501405284ef2831521610483c5056d520e2f49481892a130a236c04f08d951fe2eb84c283cb10bc2e881e4a8fb08241584441815e07fc02d805d088151ee29f8508a8f318843625477810a11dc084897ea8eb030c26c45e38bc61302a39c1af12bd51c63d886c4a8df110c13c833ea8db15c42ec939aa8d715c449b41238726048a40bc101102d4c560309314a8d3109c0b753b583024ed2a33c1050b8151962b885be993b128c09d856e9887013c242806a983b0994537875e89bf132c26f40cf993a30740678c429acb47642478f10988703346b24c1d98863072a31c457097d51860088b389887310c0698c48a8bf017c23b545d8212142aa2dc38106e2053aa2cc04f259d4c8e4818940995b4c8c0414c9d983a32740688caca8af068457554558bd2130aa29c18d013951463dd87b90c49513e0ca80f29413158c504544d8b72109c3f05435a052185482940e98496021a06fc0e901be00aa689d4351a2e196c68952078092481c03641c3868a0d2c0e14d7d868e0d146be544b831e0fe2a24c4852385511e787848f23ad5116080883c98a303ac6285443889620caa20d41d1fa9040e083810300554f6e0c78d8f8f66167a6bec18f08961ecc1fb4987a44a48a44c34d7b8c322b526bcc04900a239f2633cf2f01723cb2630c10d0055315e321847c98a31d0c1b24961821600aa290c7ab0e7e167a28ec77927b61e5448789608a331464290851d18a2146c62b451d8a4614746be45218a3235e462785331af5146628c852118c214bc63345218a6a14c46c745198a32147c2908c6ea87f014405554218922120c7804be7973250d45f3541da8425072a1ec26104ba3b7a9bcc72726f150ee1aa895aa873) (q (ReplayFast.packedGroup 6 0xb2c8c4820509ce2a6c87882b90326096c0198001248a01b408b91c9000a03cc07c83f1111222342cf922524b6229c2f5932d248247b40eb91eb065e554437891e48f73096c08d8001108e2114438888b11364da4878857703021ee4a1691888f7300cc15d8205248248ec8f591e52aa247240279351106907760ce81dd26d1055e090811b2145035e788912f01ae476409094d722be096c00088471136055c87881b7030257ec59c80110032025c05a82b905ce0a94873918882af00cc8ec812122be096c000884700e629dc8548091275a0ae40c9889b1116457c12d8e511c9a00cc1659189040a490410f91eb069a1ee427184eb2c7227ac8e4829f009e055c00547b983264eb42b88041255a4ccc07b87a70f721aac9664a7789ba4c424f5c57114e629dc9e684ab13d5035e788803301ad2a4e15d9188929f222c15d82050016087c05b8a9281af44bc2ea8aa12152046ca6b915f04b60004423884500e6236c06b90f1036e4edc27784ff27f6472206bd12f154242a408d81730172035c26d894eac8717ac2cd564188361f82af9c4e72be558fe0c9926ea9b31e7c3d594d8ac7315c4b1c84eb14ed58f61659180ac7706742d756398ae229dc3dc92acac6f11dc23e863f096558d6322847ca4df21a407b80f1074e49ba07cd3ad03260ae407c56338416183ab18c2b927590b7602182dca72b15c49ca480f885e1efc407562f8f7229ca999c571279a167401383f101ed4ab60c9859c82f305e499946358c024ab431a562d8b6e17f2b15c49b08f158a6b0c8fd6ac4f06749b95625a6f643c2b11c381070a0c32b10c7170c49587e060802aac3b0d141a48236ac3715842ad859685bb0b749d55619832e0ee2b0bc6332be958561a283490e121c643128236ac2700f409580bb01e158461bf81c0ac1f09fc138838aac1b0c14932560b89d61c720bdc17b02d9582627995fcac0f04141c556058a7213cc7d556038412580a181c02b01760c0a0b2c10b02c9580e16294a2a7270c149ee492d893e24b49c98478ac03107418655ff82224982416c3b702b916f62de882cabe70d7ca2755b78612272a22ece5108b953f61828a7ea7e306dcadb816e88bb393422e95f329414f569f893d51e0152868e484851e210eee0cb82cb07752a6e54d81790aee53f49d6538b820a030459c41e1885e173c0f0494f8baa15c40cb859888bf15dc2ce445d929e57cc7eb845d00be4dac6b2445d88fe528422f942d21e23c448f0912f0066117443790a905964eb2437c11b26d205cc05c886e88bf3c4401991eb23464624175845f29ae457c12d820505764e2c87355fd833a16b2a66cf13091e476aa16c2cb078a05fca1694cd012d20de45f8836abf70604afcc57702d5558e4af956327b957de0c1816aabeb0bac369494f929e57d2af9c47f2be63f5a0b2c41f02ca0702afac47f286657cca10d421238e12147875433a8663f52af9c053007628440878a7e929f11fc02f847708f23f5c4a791e509223c42af8d5ef0b321ee456a55ef8b36167c2728ad4abdb15dc99a55eb8122014c01f8992abd3014c02f84aeabcf08cc1f3833ea583004496041b980b606e2af2c457095a2642af1c44707f9578625c86c0abbf017457441ab80be257c0d58ae8abbb1d443a995db80be11f2aecc49d02825752aebc2fb035a02d2aeac9610115574e09a8ab4aba30b64ae7c7bb0d89573635482c30d7d56c63dd95b12b8d572e4b093dd05f60bdc4af845700a6024401e9597156a264c09c934b2b3e57263a8847c92c34f7417d895f2a6e014c144828512c201fc23c84770e1e044490d4961850a0a249ee82fb05ee257c22b953700a602444c9937f2b3e11f43a8862912c14cfe029803d156a4cfc04355c785b253e2a3dc4cf28f5571635e84b90b2d570e09d933cab83013cac6538980a64e2291cc053007a48e2adfc345068e0feaadec34b068e05b2addc0af03622ba2adcc17703522ce4adbc019015d56d62fa84c0ab6702f40bd804506be03da95ac581256956c625c859aab5f12e436155ad8eae14f2ad5c1af016556a602e9264ab4f00540148230ab4b1eec1fc435986b208caad1c7030e2218aa931c97b24c556862ce859b09c217f2acfc75302220e2a96dc75125b556763dd818f07d9566e31986eb0f7e36d24b0c053012225a403f8960ab33110c19f559782562ad2acac6eb0f7e3042ac9c105029555861af8232a4d3014c93455298fda54a24a7c03b129d2a264af8a88aa5b23a4a96551b8e521e4a990c2ef26414f6624e93d8a61b00dc986531f80664c7a9b9c17326e51a6e16a869aa893129491c49c7872a271a9fcc7fb2a354fc62479448a7ab12049f84d13805e4fe233bc6771a25493e39293d4929b0b54927463786822532121c2430c6d18361649560855f1834157556f859a55ba485c6531215527601f949c8f8b10343e253db8be64f6a9f5c54b27d54f7e20693de924b1964492523f8376109405a4a098d5248fa410c82114114c06358930098a30e9c62853e782124f9a434c75310d1267e399899eab2348840ae4c17982a2f743ff8c16ab1f111c19f558d890640daac5c059093248c29f9c49709891a6e144803f0c4208cc9158235040e082c36287af27e6006c34d53f3893e129c32792eb0d311a6e044869b0d420ed432793f31415562608281c48bcb) (ReplayFast.packedGroup 6 0x6dc0dc933f2cce54dc048857107ea5afc2ea95710106150400a85bf097e1a9c3ee43f58f7615c42548457097e1a943538649079e11f42db85030b2e13b438487432b3e110c1fa5683832a5a0ab5fc0530266156cab880aead7b4afc1fa566785b2599ab5dc5eb0f5e20bab5cc4e727895ade08281c0ad6b014c05a81eb066d5ace28487170c912eb61988bacad63233c46d8468ad531eec996564d851259a40298087002a022c91c9537012202bc08296a90296517cb2656af8b6e1422a73c7b326591e9e3d394e687ab05bc0b483d507ba0cfa9c5c18327155ab6af08596ad571c1435a56a9820a052c1d683b5067e1a8435c84bf09aa16ec28456a7875a052ab52c4e3017e03c20c3c1870f762a6aa09c65328254aa602c92a8ad47012497c5247a48e05b2b50c4e109b15a7e2b889e684df09e4137838aad3b139c6c7569b80b2126423b56998bd227b2b4bc38506e6052ab4ad25b21cd5a4e16a95e6989b047c26e8c4cabcf09f431095e728f15a2e19c83732d1552ae1e294aaad23016424c8a62ad1f518c257568d8d8a1afc928833f06761a94a8b8b1b0d3154862eb9520ad170dc418a52c3a60a16743d192c2acf30b640ca87bb2ba2571cb4195e10d4e59e4a4d558f85120b64ac755758ae20624aba500d833a4032b44c7af0be620bab43c2d928e15a1625c859c95b300f456c56838f765744ae395e10d4a4c143154abd8bae2af2b40c6112b9959fe1ed80f6acfb127c23b567b8f761b0ab3cc4e30b3959de908846caceb0684a0656738f7e16aa992c03d010e4c940455671876a158c0a5566fa5d61dc43998236acbf106c372441f883e071217cc2f92cbd1ee61a587b8acdb128c918566ba9064552b34c7510e9a1a7ab33c449067d59961e783f4a67f572c99f566387120ddc0a55661868a0d2411854cb8932532ab2fc2fd07154fd60c193f4acbb48bc3659412acb7097c9cc5659898a131c2f484aeacaf282c3b887350b3929ae022961d0036016c535565588860cf2a44c4a129110d361a2834ca5f7213c97d56538242153aa23c04506be511ca51802504164a2407b4aab8fce271a3fcc7bd15561fcc3fc8bfeaca3124478a564f91b611b2b26c3b5159d592e02995d72a6e57749ee95d508f20bdc387812ea77356ac17d85e1035e253c9d3805d277130761cf8c1ca77304c4931844d2771473e22382f5066d3c168e78f05091a120c7814f05a39e3c642408f04a39f12442478485239d592631f90b328561b8445a85090e261f7ab23c18f07ed11ee02c847aa60318ec98056458bda050443a563f84de0bc419b56398be2166a2a7c0490a9d58de3a786e6ac57009400980f6ac5317b41a75561a6aa2b9aa90c57101492b660c48ad8a88f0b44ab051c3a88e123424191c2a88f475c24091c6a7f71cd42ae92668ed318fc3b4942b267609d295ad2b502dd4dfe25284c8a6a3215446f9406a53304d494c47698c7e25ac34f942b00c61da41c5933b85fa1f4437353338d421a7c301862c951b09449f444e988ae518c37293cd0aea2a3209ec13d09d215ba998c59713c313944f0532d8aee060c2cd410f80a629fc0878a12a59b17a4a9052ad8bde130222fc17d08bd48b62eb9330a3cf1734b0445138a264cea3d6c00904061eb28e5c1950b3d393e1e295ec9c9747cc30a91689b1f06546c74bd582ee57e254dc5ed09ce167a2b5c13709ce15aa4f8c261294d184e30991e693d7116c105802a9073173c21781e28f730d1407a46138906472a266c2530c990e3609d95f286a304ec273856e869f063c2cf434d87460e2a11dc03f2459012e02587b91aca012c7eb87b9007611fc72691d926fe12048e440d9a88e12342488f0a81af017c23c804da7ba094cab1404b8096035c7eb90f115362f52025c0d71fae27c400693a70082010c01d802d0f72468c8ec8f1122be42a48f0825b023e0d448f5804b0332257c8e4804f295a4b3a025ce4f1c96514c15c834d0172047c26e825b05d60814873889d113e2284430888d10721e8426680d92732012c026815d069e08ea1a8d3a723c202e478891d9023e137412d8e511c9a393c72593e501625834057926524c646240cc82e7071a0aec10290e7113a227c4508861111a20e43d084cd01b24e64025804d02ba08ee1a8861304751ee606b8fd713e22a6c878800d008242a405c804322be00ec788802d1ca239348d194530f720ae48f582cb23120bac10290e7113a223441c923b009e47944f591c893e3035c4f88fd6953700349ff47b981624f943dc49eba7ba558c129962a929f1d4c3a785c48f73498c09885ed031a15b622282008ad70624078445d90320c4216ec2a505c9087e3d9883283af1d342b640f98e9a15aa06bc45d2c523f5c8d1912f01ae3c4407c803323c2476484481212392017c0eb90a905ba457c12d8001108e222c44d93ad043e0d361659188865f066450a421fa75a0ae40c98041040a490410f91eb069a58dc434963f099e26bc07742dd8066476484491c900be075c16e90a883af00cc8ec9089239204842e684dd10de43c4a6b942d22be462412d82bb040a0004423884b113623dc920853923d613bcb1b40f99e22035c8f094d722be1ee485484e7275a0ae40c9804104b600cc1659189040a03e4423888b1136253c91d9241009e47948f59551239103e63dc90a9275a))))) (q (q (q (ReplayFast.packedGroup 6 0x14ca9b8acf267a09ecac5966d020a1934ac983b5142606647ad8f891f963f847f7863326e63dcca0d8fe90a1a2a462798a90959f04cc0468f9c94c704cc046897b05a6457a4bdc08d1fad079e01d805329520ee453f8a130662079c0414483890638e243ac5d7038116363198615180904ce099835b80760a1616b925c84e754dc0ffc08d1fe904ce0468fd71eb624ecb4c8ff71fc24f8426e8a7f05f60bdc01c808d1f1254cc08e85d11fde04cc30a875724f2118a0d5c1ab1f9212347e241ab890612047ef4133811a380c7028fef091a120c7f08fcb268e5262046c133011a06aca078f951bea4cf413d82d50b1a0bdcb5a41aba7c204ca046c13327c2014c099808d2b96298cae982892c8a12a2046d40f2a6e3f640468273050a04cca0781ab028237d46f985ed294a25ec19a81fe811b014c09995d725c6503ca9b8a7f05ee21d4aec808d0282420c326835b0fc23f64046933e90eb503ca9b8fd903572b3c5688133142606a453f82f700a6575c971940f1faa3d4c6fa8df31fa23f4c30a812f2bce3f0c0d5887495a304cca07847f2c9650ca567d58f026525fe6ee8ddb071525866f48de7071505163df8d9a826705144bf8d0114fe0bdca9b81452b9625fca99864d098a128c56782fb00a602bc09982b9281e2ad4acb89610272470c9a58ad12b3e1d346fc8df10c662a4427995671bf92a4668d8d930cea36524bfcacf281e25fc5484acf828a08547348215028a2a4414496829523503c5678145828a014c057819914fe0bec17b81330572503ca9b8bad2a66131c54884c509463e6c7a58f9f1ef237946f184991f2e19347c99373023a18cc7b1941b036256ec7cc953112d213cc19f83ad18c52eb60a2940f12fe051453f82fb05ee04cc15c940f12c23e546fa933d268e4a6a4b0cde307eb00fcb30414594fe0beca07896103720514ab38df51be625a20a2c9612ace014c0578961036e06e491c819914fe0bec17b926902660ae4a078f811ea637d46f98f6b07ea4dcc574808b028a3f424b0cbad2a6e014ca079239267252f426284c703aa128c2e48a7f12c20a5c14280af03320b9c0998e271f163824703944b2b763dd299ccbad12764ce25d6d239042a014c057819914fe0bdc17381330572503ca9b9667297a131c26284a3067e172424c8b290c9a389c5d68f8a9c4f389c7e38fdd1fce3fb431987570dd636ca713c2150572389c47d890111fa21c449788df2ba2571ca6987bb09724e2493e939b0e7e16740b88159000a02e4ac68f50a97b3e047ec8fd51fa63f6c2e786eb29794ce653f8335050a48e410a82fb24d204cc15c940f00a637d46f99338975b2eb4a69c7bb2ba20f0439f927ca7133dc47bb8f6f0dd62b9a99fcfd51fa63f0cacd8fdaa67356ecb4387b12a06568cb32523980a602bc0cc81330572503ca9b953305120cfc7c08f531fb237d46f9966708863f6cadd93891ed63f4c9b487bf0b9e354643888fb0b5d2eb6a258f7492ff09ec7ca4133826625fc5d68d0184f639a25d6c97f14fe0bdca9b81332b9654cc326940f156a565c09c8ad11cd2503cacb91c3007a572c16a966126721d346f886331aa6340433a8d5095a3014c6ff8e0115d125fe099897f15a2570cb41497f94fe503c4bf95cb24724cfc2548baca473503c1448acfab2e2b3a8e1ca7f05f654dc7048e0726952b3e53f82fb1bea37cc9a5497fab9611fc91c9432853f235c46a88a111ee0a7c7d496051f4904ce099847f098a04cca07897f14fe0bdc17d8acf2bba52646f99346959f0bdc23f940f2a6e50cc144966901162b3c16c87bb0ac61574b56497f826611fc02995370122534c0dc857114fe25fc17b80152c9a12fc8e186a50c9211e2a69c13308fe014ca9b8a7f015e0bdcb2691c32baa517c23c81052d6549de2408fc2826754dc0998a7f142654cc26282e705ea0bdc17d81990932193454884c70b9213142518499281e24ecab387e129a63f8c7cf8f8b1eba3fac7e68ff1023a137427980390c2a14e493b8462a9a7534c7cd8f932ae33e84acd8f98a9a7534c7a68f5721ce389c47f889ea9a7534c8738fa91f4a3eac7d686152bcd534e01c889d113e234c47f8e271fba3f9ca37c4dd0c2a118a713c5af0f7e3f947c695691f9d2a4626284a31c4e284a099d40f00a62a4499e803f04f60b54b30929b026605146fa8ae8a5375a4c16a933709524f7417b82fb28dd2a46a07953715220bd4935929b05864af43148fd51fb23f0c3198bb49523503c0298a911f023d4c7d38f9514fe02bc1738199036e439c7e9889d113e234c47f94d32ae23f42a69c03709ba1734ab484631f861854a69849f1fa955c6a078df31bea06d40d889690f764cb4ab896bf0aae022aaf3c03709ba13ccb5884629523503c7ca8053015e066453f82e7281e3dac7c08f531f4e481454890e6a9331274aea544b9fc64dcc7ae539b9fce3d649b48f86a4fb1b0436286a50c5539a6a9996829c4f4cf413d82d5020a5a9c19f458d80a6575c99e803f2cc204ba226ce691cd60e2a1adc4530bf2080493e858d0ab24e6a0d5c2d92bba06ac226926b08ae0244a4c87bb2896578c1e7835b0e261c449654e259c4a389c1c5546fabce09ec01f9661267a51bc25456bf8f765afaad8c1952b615a0e16c9682ad7f0f042a996a8a8df57744af810528de0e2a1fac053015e) (ReplayFast.packedGroup 6 0x4fe28b9c11122e5560e252958281d30954074536d805e4db2a47d61d291d4dc625c9370ad8b0234b2c56c38f0a12fab60d44d2a2202cab5ac5dd098d51662449458ad67121ca7a4a898336153a2c5c5910b162a22b58c19b26e55ab608d966aad4315f40cc8168937b12744de5221a4424da2496c05912595a362fb94808477016411d520b8062096c036461f8c32187a105c20b0c86482ab30c7af2bc24b7a3b4c49b0ed149063769240ab8b1b8445a8ab6ab7b418427a8ac8aabb00cc24894db84c2481a55acab510a52b262488ac8a8f70184060847702222ce2945c475285651ea8b9c5b728f545be1938b90a2cf0ff415283f6a2bb0e44ae25155802200640434dbba2aa4a2c6dd95bca2ab1fbc3fb87e91ae9440e38b89aea1af108c1894dbb90121fcc3ff8dbaa0fb0df438d85089f373fbc76ec6151f3938bea6d80a69c5b1734aae49ed93da41f45808f9a93db5a34881915d2cc245bc4f6847f1c5a435c9b48173017221cc430930d28aa459a716cf9b1c5a4dec76e4e2d93da11fc7cd915d1c5e38b4242848f22aa459c22b808f030215dc2f484fd097e4fdc9b8860908f127b64f6917321ad59ae0cf854ea2e73e6c0c0917293db59848b7968d220645749b4819d10e64dcc07291670bd259ac4f68edcacd7457497c804f2cd55a56244804f28b2484456e568d9f3606348b9567f8aee05f42cc55698db6094c6f4417b8b0205ea909d2cf242655a2aebd5d707814b7e3d792deac871ebcb21417582ea0ee2b3cd5e10b3559b62be809328c5487e90f82a0accb0dcc6f45173a91a45cab30d56722b9593601d956cac97175c2b896458f7606542cd45b38b66131ab02c7bb245957d60bf94d4abcf014c05a55d9849e182c32555d7832a02f4b3f95ec860702441048302a42f13cc90b9404abab158c97555d3875e1ccc4138770ab9707dc1d68109029557161a993bb04d1570e1c980d106ad56fe022835f0471041e0828107015d56f63f38bdaa4171a94307414d870a0dcc0a649f38ae2482c4f98a16ab77499421180aeab4b1df41de55998f5e4f42086c4d7021a0312acbc5eb2a0d2e5e2f484c686932e8c5cb832117250ac61a48347057a0ac2ac6c05f08f154fe0c481372a6f139c07954e58c6257d2a69d21f21cd5346024953ea97b126ca5e434f8f760d3aa5ec63f0d3d062e0c5948ca96b02441a4834b08ae5392a56c6a3279952ae1478082a94b02340254337862a0cda920d24105d6226644c83289bb7374c0cd8ddaa9331f8c414544b80f601d40155449809213c2a0dc1950f7615c42ce5403859a0d241a39402959b0b7c3108acca7e31aa41a48347059e0ada84ec08f007642729e4c11b16854e860ca93a09bb706641a3834b1ba6376c0cf816f0afa37ea1fac2d507e94eae1a483470586500a1fac27b07e94e863dd95bea7370bfc35186e2a13b0d241a5845721394e260c092e8a69715f49f8533f83064ba299ec561029d4ce63969524a66f0b8c04b52e98aee56f294dc1970f760b8cadf527981e20e9c07b52698f021ed4362464180be115c048945f08f221a432094d08c3f187c96541df9102077a0bdc0bd079205ea91cc509239f1c4c9d051c382221422734c59b28f616726f4c6090c9135ee3a0871c95a30afc56844fd89fa37a2368c61f1af50a5e14b94af0c5208d2139c6332b821bac3df86d081ab39a406a804104e5035673480d505a206547eb87bb2b7e51e46fa9678a2eb09f4310968ca10705fca464e69a81602347c08e7f1ea639a49ad8fd49cd30354713d6931fad37a606196a09bcf1efc62c4de5836e02d227dc5d509f64efa6eec57d036e170206acf951bea03526cac5eb0f5e57149d486bc843f112410f4d938d96439a6a8c19d1aa24da268dc19d2915340627994590f7e318e47088ff0b550356a0580d4906b5a5444440d581aa02440ca8fd705b21eecadf88352d052ba624286150c66097c9e495c0906b1eec0ca82d92b9e571caf086190c3e12dc2ce84e325950a7e2be81b702d103566318fd71f021eec16c804f090a00e404680911a0208147a98df302362ba47ea95cf2b8e578430886190c3e12dc965829f106a3dac05c817301a920d623281830782030c59c84e1252606dc0a484ab1fa2313c2798fd2853f046c1028299009e121401c8465053e3dac05c8835108a4be214fc7bb03060f04b5480c3167205b426d84e10b9206dc1db829f08c534067d386a92b8d318e0468e7e975b00c45d64c058f22117a5d6c25f294d0b5e16b93c295d3122c027825f295a40da568c577030652aa567c2bd239d2ad6438920490f321e49b44a638f7e172c27985b0947b111c16c95a494731d5c6cf4879abfa21e448242f7890e0bda4bdc6eb0da521d624392e88b1b52d487342f789e655a4909846883ff28e410d8a3c83cf0424286413385b25662046c13303ce09ec01e808d05ee0b4cb0a8e0503fd0bde0f382d303ce4cdc252897a84e70b5c9d541ff8266014c55a959702722ba20f3c133160254dc0ff81332b9654dc029803d12f6512453f82f70c9a02340a88f9d1f9616347f7413382660b4c0f38272826754dc046813322ea079e43a81e700a621d4aeb808d159e4cf453f82f71c063814097487580a6298c53f8a1305f62b4401d94a90662020c263810526f621d2568ca6314fe0bdca998a13011a)) (q (ReplayFast.packedGroup 6 0x89684d8454825f2dbc1f283d107ce0e9c1a2859f18a203ac0979497028e13842ae855b0a8a07ac21d844b17aa031431e82250456486c5cd838712ba183caf7463d87a22f54225843b07ca0f9c31e8b9b94de0d342e28bce8c7b112c21d83e507ce167c3a183450c7a166a54bc721173518f61038387097215c455b8ad50c1e18f45c1941d23f104be1f283e70b3e31441f1803f025e09c4664412f87ca0f9c1e8834514de2a5c0f5843b025e112c5ea8dab929e2f3a54bc3e507ce167c628803f01d62dbc1f183a72a5e052c270855d0ab636ac25d84b50aee15d40628075152e523c4f584770ea2195c34e8e649b570f941f3859a80eb00fc03a92e49b0334a41b24d7f874e03ac2ab814a9a57043406284d30acd34a601f8a97010d2f3e3a68753170638747308bcf1919333e1c395de998b102c0aa8796997b39ec7dd825f1f212f3e65e8bcf02aa2dc43fe8b76979f2f4c3fe8bce997b2e143fe8b8c991b2dd45e8815517152dbe1f383e30d89257625e84b72dbd0efe20583be8fe32dbc3928b748a4f149c3f8895c990f0c645b24bf58aca1a3ca7f4ba18e4a1cac6674b9b86323312295c52b0eb12c466678c87193232f45888cb6919b32344664b8f97422e6c2308b988caf1944325865692bb1d644ae87c497072fd46948b8f0b462e0a694c5a50b4e2fea693c0af061534960f58ccd88320702128c41704a20d32518c1eb14612f960319634951b2f943fd87e71999053606e80e70666105c1d3834d029a2a3419d4cc9840e08d2662c23f1839330e7c580d51efd205e2d48816980725a49924bf598062fd42d48b84992f1dc4a8b88270b3d324e3a6874f10512f9e1cf81010b5220f25f2cccb199e1fbc668467797ca2f9c33b86610cf234a232fc65f192e324c32d8c94992f19d4661465f992e332432f8cc4995f1b04af093c0946310645184c8d991a198433c8c92991b32343318cae9a4701dc3384ca3993e19846514cc189b21e3c38e4a6f8e9e106c1a64263873e098c537875c9963105c3a8825306992f965f386771b6619946964a31997e06f2466ccb1192e1994662467183ee4cf2337c6110cde28c232bd3d3119a195c338866d1a55233646686610cca349a466cd230cf236b232ec8cd17ca19746d586731b591976330865d1b5d2f966c18d7f0cb63602466c8cd17ca19a43368db2997f491c0b34c89849e3222337c66f0cce28ba518ca31165e19ac58b4cb99a4a48546d791a71b59322612a9556990713cc4cc4c819902320c65c85a91981320e2d385a5197d32066418c810b463222b77c05d015d2c460808249873e20f2122cb1108f2143a0a6c3a7068a0e2c4b4814d04920914aabc0e72aad5b7e12496deaddb243c3909524aad70294422541584be18540378afd95fa118a4c3c14100b21274a0a41df8336261c0ef531b8dd61d5c6dc4e2d833e4c6cab58e2cadd712049c256e9a63e548442256e7916a4f3a9cdc6a301620bfc9cd942301661b9407086bcadcb1db459887310d795b8e0cf938088df11bc25456e18e7e18aab6fc24500555b6e944871709d95b66301862a8f8f1c8c333875a88231b343f784110eb625743e356d78f0a1f6a29bc4f30b9614dab6ac2470625494e048925293cf17cc3d7859e937f17542b884ff24fe279ca328061137d43d64af80af00b61432825d04b218e43d480747278e4e54349bc565b8d520ad2a69c03100d150de2fa9480a4bf115c257511f8cd6447a8e0c607042546e62db9348a33700c4b2d4cf5a336450266fccf119be1b3467a51b1820a16e40e04d0b8cbe194c68551a78cbe349a692d1a72362349432a8d28a36319bc3318daaa34f19d432d86671a45466e30a91048d171a2c2ff49658d9225928c1c869005611cc089850c92cb1f0c37b893512c9454e127860b0425447e10d89eca1cb119c7844191832250da84dc37f06e20a3281ec2e909e20aeca6950078342481a7e0c6ed200d3bfe50a95ed02fa51ec20f4c5fa8b65ada0fcc1f921362c047e04c5d90ce15ba525cc5d185a19d462f41f9adaa3bfc8d381f9091e12148d894832335162e92f846283f3469c7e096d51dfe162c81e8049006e292c87280b92626447c0c685f101320274021915303f2002c10291c1059e460a525ca4b1f81162e2c5911f1f82062c8e0458ba34e07247e096d51dfe046c0638b972362052426e848f16a22d4c52590e502e64dcc4378b410332162c8dc56d5a34e5b5455f8fc0adab5b64b6b91b9223e3f049bd90e528fe128c8d893730332066cb6a56d9818e55e4a3b8fc0adaf5b6cb6b88db244a466cb4c91b109e61204b6e846b207a0014509819902b25b62b6ec481280d5b5eb6b96db82e20ee47e056d7adae5b66872937b1f815b5e42e8fc101722afc88f930d2d3246c2b6aca1320795b4e272934cada300940b7553d8116021c02b934686130c2405a44d189a613440b6543785c654f2525c181291a47024ebc91912651e6e401843313ae549a3cbc77b0f2650dc52546fb8f2e1bec3cd56cf883207bc0e256cd8d0a49ca4e0c72713824de2b65c25b04c227b26ddc7bd1b755b260e480d4ac7f0af4b1f413d8eca04f2437c02f10dd53a615d94e88417187410555cb8a96572a9b2c0bd26c9570e39795c2ab4b1034ad244fd8afe13f254dc18915355b1e0069362ac3b0b54a3c53f9873e) (q (ReplayFast.packedGroup 6 0xf44121821319f6351c69b93f90e421feca85952484270e9c1e883e303ee083c12180750e56084c20d8a6f27d6115411e8317049e18f43fd867927f20e7c33a89471282225c436890f04ca549410a8d39257e145406384de8cf333dc6628cd28c7b1cac11283e307a234ec3bd8cdd081b0efc461895b0f31093e20d81f70b7211bc3ef8d2502f6051a109c72b044a0f8c1e8824f1a7635643f4840d0a3a1b343648212849f1fec127895712a2250c45e8a2727f2341467b87790c160efc669424383ee35fc11283e307a20f9c6818d571a9234f41cf86750e4a090c6ad87ef0c7a24fc3ad424387ce07dc6bf83e31a9208946ab87250cea0e7c5218a41041e0e9c3a7841b14de4fac22a823d1a9a0c5c28a8a7b0ebe019449f81470ce2245407380dd1912350c1288d55048634d231ec8bd144e18f2307c39f0a2215843ae87610e4a1c8433c8d7685371df420688bd144e0a6c3e18c9b0d9232c4663452b8ef61e4c5d08721196910266528ca919563284653877917421e4c4ab894327f2322c90d860f193e328c295429b853610241de463d87ce10343be83bf27be1f143e181530b42349466f8cf119621b24677460f810219c2305d3df0f8a054c2d08d248b4b542c37d420f83ee0e9c10785eb0295093e395824e841f0d7c40f843d03ee35fc03a874107c60f941f383a70bd65a142ec814f29f2083c385862c841f0f9c1f288eb2d0a0d7c06e80e700ea1d041d38345041e2b54307862689ef106c3ef4251882e09449f4447b8836207422a4225844a158c2ae83e507ce167a112c07517ea08920d1c1010b4a068a1ffc5a502aa102c08081a3834621fc43e88ef117e13dc37e83be856b48a442e4277a3462a4c8af424faa4a48743bc8d3e8457106420b95e6844b1cdc3a683a7068a53fc3b8844b087a052c0a7834d04ee4c92109cd331962354a097c4bd298d01ee25d84b5005501d61f283d107ce0e9c1a2812f03ee35fcb42822511d601d438084b50ae615d42b89519167a01ec07380dd02760d8c64b8213087a093c0408d230d324b6c015860b0455093e350921b0d2d084e1d3812f03ee35fc112807b02760f941b18c970e0215c42ba8b3d00ea0f8ca5483e716de17f42528213049e3fdc3f38c0717de11845f4424f98162fcc2308bec84272fc4604846117d503a67db84811f6501ee1d383e3025e07dc0a5856100ea59c41e883e707ca35fcb42822511d61c0425a824f0bd601eca5485770ae2349434e8d2906ca1c1438f85110aea2cf42b995190ca201945b780e9001a11dc109823d06fe115418b863c842732c43a883e307ce084c1a640e9874e0f8c09781f70296158403a967107a20f9c1f28d7f2d0a08944758701096a093c2f5807b295215dc2b88d250d3a32c469483650e0a1c7c15a91530ea215d459e85732a3219445b780e900560d3402c821387fe10e432786c708f501ee1d3807b05065b7c144944b06ca11543828417056a084a380c3e7025e07dc6bf83e50b390e1e20c83870379195e20b93e88c7b195c5dd8bb9177a1f9c31e46578cae29ec5c74657974a301c646821921b118f631e8d471a8211846a7463d8eb229ec49f8cd319f6341467e929d102d183e1b180dd01ce0f441f383a7068a083c49681e7198111ee23d860f17722dec5d88bbd17222f9c5d7460f9f7a0c645c7447b97962f245e387e70a3901d61f18225295204bc0fb83e516de0f441d380750022006401280dd2ce2572c0a585610bd6175423b824f08de05ac06287070e2e0d9411a85ff0cba3fba237c4192d9e0e1e0468454849f15dc2b980c480eb04bc1f283e700ea093c2eb951909aa39a2127c3a707ce0f9409781f71afe23ac03a87530a96266cae5835f01ce18f4a7f83e3044a52a45b7838708de079c2fe8059087a00ac1a6824f0ee911be2a594a903ee17647f7895d08de32e21c3c3a707ce0f9409781f71afe23ac03a87530a96266cae5835f01ce18f4a7f83e3044a52a45b78439069a32243ba4075874e0f9c5b7812f03ee35fc1f2822507c652a43078b9b0e9a0e1c1c1875111d6167425a857100ea11542f5814b06be0a3c65c8e0080eb1d343858701070e1d440fb83a7089217f409d856106ca11ec03a86571cc92e6e3a687511cca13140408cb88c1f04bc0fb8d7f07ca0f9c307841b103e2e6c2eb8ab70b392e6e09781f70c1e106c1f28225074e207c22a8be3068a25a453783e307ce35fc47583a7068a2b8c5cd814b264a12a422b8c8908f92e6e1d3813b0ac23602307c3e3044a52a409781f716de0e9c307873706c20d8c0a585610bd617a45cd8fee97c70d841d38b6f025e07dc112873706c6052c2b085eb0bd22e6ca058fd497370d144ae843915c611dca058edd28662f8a4aec45506fe0a3ca0e460f87ce0f9409781f71afe23ac112968516de0f8c1e883a7068a08ac22d860f06ca039c09d93ad192e18f44ae807700b23fbc76e81ab17c5257622d802b0c161dd665c8fee841f116c1a2834d15c6083c015463dadbe0d3421c828e8c1f1c4422d8717007e523c475807484572b546604225868a0e9c09781f707ce0f94338814701ce03741af814f0ac6152c2f585e90eea089435083e707ca0f8c09781f7074e19c40a393ad029e158c2f4834501ce03741af854b0bd61dd4a208225844a10e490d869708ea0a4ca1089912dbd) (ReplayFast.packedGroup 6 0x3844a1a84dd15a50ac638c87090c5629345288a491376145c725429b83461b1ca99870f0e321c2403b862b04560dbc26284a30ee632e4107cdff281e398a0d1c22b041e559c0d18df303d707ac1154077aa6601da0d1d3e10345099623f84c48347068c11582651bde503c71e42658346039c02c849908ee5a6483e407784560fd413d807683470df4115837906f60dbc0d18ddf281e38920d1c22b034637eca078e5c834708ac0d19699041d068e132837d045602341bc81c50536068c107429b84560dec1bc836f06fa381ca07844c83471314115819f0e360df4232850f0e320dec1b784a50c96068c35186e10dc624ec96441a384561c6438486251c06068c72b8e630c2a13cc6744265845602346e9940f1c25098e2448d0084a31efc6a8424f85ea0ac211ec633152108be30a8cfe845738d494d8dea844f164c26342258bb606bc50f420f9be607aea078e4c83470b4c71841558ac61dc20a6c6331bdd04be5298a551325039e71b909d1be503761768e2e80f74fc46f94077807e585203ad07d08f9015e02b80dd044a01d41f183e507a20f9c1d3859f18a203aca4b8227045e051c2ad854503d610ec2258bd51a5601dc03d859a80ef2f5469581c90b3e1384288822f045a1d041a28017003a01dcb1c814d069a094498a823d01ce508410a86510c361c743bb81a3041e04bc1318b7716ea2d943908c1c825f0554097420f97522f445ca8bd3152e2efa0d1cb7b16f22e2c5be8a97171904be1df88c1128604bc5ff8c01173e0e7c390875e825f102c0d18b9d17ee2fe41cf87fd0ec1039e5e68bdf17c22dfc1ff8b6c80ef2f542b88ab71b5608b41a2834d2bde4a8412a861b0cee2e0c8fc405781ba01d41f283e700ae04d40a0859f0e8213b42b9859a80af0e9c1f383e501ba08ac1af814b049e01d41158057045e08b40434057874e08ac1af814b00ea08bc116812f01ce10f406e822507ca0f441f383450032015c03b805315c629bc5188cbf0ea61d444a7820f119a32045418e5a8457039c06e8075074e4afc6288d8e8427116c25b821282cf1294315412f87c60f94ab940e7874e039c1af814b01ba01d41f183e507ce0d14978812f0706106420d859f254254bc2e28b831fd104be1d3822b07ca0f8c07392f102ce0d7c0a58075045e04bc06e83d107ce0d141078cbf22aa093e2ad859e841f052c2cf855b010e54f402b824e82cf0e9c073835f029601d4117812f01ba0f8c1f283d107ce0d14107952f0ab608ac04391551462015c0b38a6f0b8a32041328439179e54f2132d2f108aa105c7dc826396d2321c5b3420f81ce01d411783e307ca025c1d380e706be052c03a822f025e037411283e5068a083c20b8cb10cbe098c2538ff316ea2dc44038b7284c7159c3a9953c841f0e9c073835f0296144410a812f00ca037411283e307ca0f9c107422b811a08ac22a420f96d22d945bb87f116ea2dc45b38319047e1ff4131414d8e9e36aa097c075045a039e1f283e701ba31442cf40dd87ca0f9c0fb8d7f0b3a053403a812f2a060374073822d0e8212ec25a96df0c5a1c2c303834d289610e484d414d87ce0f941f181f71afe090a097c1f71afe0f8c1f283e704860e9c0fb812f029615841f2807507ce35fc3a08345029a1894b348ad50b3905361d381f7025e052c03a85610c060532097c1f71afe01d43a083e307ca0f9c1d3835f025e19c403b824311d618b422d86072aad04be1af80750e820534301862d00ea0e9c10781f707ce0f941f187411afe0d7c14d826508aa105c0a6860308360dfc06e80e7068a55bc9c791c10d8232bc3278473025d0a6e38596690486189a132c345074e07dc21c829b0ea6152c132429b86be03740fb8d7f044a01d43a083e307ce0d1414d8caf2cd249f214dd33302a1093e4bf8de102e63762109c6c10c5905360a6820f03ee35fc112807507c60f941e883e7074e1a7c33b8213257e051c0a5822f012e3e1c7ac81730baa3dc423795f884270d7c1098fef04875a14a7c4213832205420a6c14d07ca08945ba414d844a0f941d381f7041e090c658865f082e11546bf83d107ce0e1c1098c9913ca322c4f18c8f192a1fec295895712861d642888515029632443a9814c84270f9c1f2822503ee35fc1c383a7041e090c658865f04260f4417c8ca91996093c5468cd12a460a6c49f424f83ee105c22a93eb049e4b242d08b1085f30e7c1f383e5044a07dc6bf8387074e083c20b845507a20d14204874f27d6093c96482f90b421f743bb840d0ff632cc65d944519091036a86952288130e1c546952308125bb44a0424387ca2da4109822507ca0f441f38242870f2e843908cb684cb052c601814e84872d945bb8b7516d64a9c460894327f22dca109c3e307ca2d9c1f183e7177608941f18bb907c60f445d4824304261dec395840d0e560f8c1c384df04ca2ef226fc8c312b654943f38bbc870f083c1f183a7049e2dea132c77b0fce48744a88a270c16336a121c1f71afe08941f183d119f6351c69b839f0ef609946a587e7048509960fb8d7f07a20f8c69b8343044a351c3a2820f074e29bc9f5824f047a351466c840b077e040441b424383ee35fc1e883e31a6e1dec1128d470e42083c1f283e7074e54944ab8951128622f430783bf0296053c66c80dd08de0e1c4fc8a30842707dc6bf822507c6)))) (q (q (ReplayFast.packedGroup 6 0xddc1ba9290951b1cfcb6d405581260154b0f4a7f8d0a52ba537c419082e02ca202c73f25250e7607e8405139109a61ce82692776570a52ac7210ffa1d721a9c417066a1152149c35305264832529c803064e10ca528c1112d5d275e38396208def1b2c48589d70ded29364cf86c4916322c44888616949715c42cd4a49a62a11f2521d259056a4c42520c6e104a61b92518d3872a99280eaec864b08b600aa4fcc6a30dc1251627184eb12892796027811f00dd278e01c9398938300e43be491f9f5e247c7ce41d78ea6075a4dfc6a3286229a456a9252937721f492948ef8b3a5a1425a88ee936f1ec41af82df293d102e123840a92ff0b7c36242438f76090a3c0c2df0f010f864b590b3001a49ba121d4f907c2090a4b0c5750b391ea61af962b0f5125766cf8da10ffe35a249fc5f32a0d24b624e86432961245696f86d1274923be43e86bc8adb1d5c29b4131a4c604c42b648cdabde57c427087a691831aa445fc2cd29f111d63a9875108e922de16686a9126e21f4b3d489988961ec4943489786ea0dc40e2416186e20dd40f4816103811ee63dc8ad52d4a4aec2ce487f8f76090a43ec5730976187a436c7b1059a4f4241bc4650c6652bc6d94817896e0b8c3f8c7a50d811ea616f95be872b0e544e0479d8f3a1ea453447a58f4a1edc53447c5832e0b2c04e4301841a0c04aa2458d857616323e1c25b006217123ccc4f520c11df630a93988b7716ec8e14245821209123bac41903891dbe35196e48ebf17544df93f726d511369f9844c8e8b016424f80888e4720743ee471b83425644a2b4701a84a515a30dc61b285d1bf67c48473857211ca36bc183028519c605f8665808a06541af84e301ed178e2bc84be8ab756ec18643e189724c149a1422787c242fc11382b9219a1aa4a7c44df89ba2bf4a6f43e189be43041138f6105720aec94190bc844f433433884df21820f8480486d70ab6433c9288f61059e0b8411390bf217a55047594227a18a19c42ad90cf0d461af411383b88ab70f8480485e321861b5c2ad90cb09be53d486045e387c24024862855b2196137c86084570dfa178c33290cf0e323acc24c94b12d3652e47b0808f0076460a332c3e120121b5c338855b2196137c86092510e023acc1308033009250bc422922909e219947b04701ab0e43122f1c5e308ae3d8404794ac8bc70f8480490c50ab6432c26f90c1219e1c64759849909be43042ad90cb07c2402486787191d660bb437686fd218e431436b85e321a21d5ca58870101c6357c1b894f68e030f8480484df2182433c17686d70ce2156c8658d831a82358430a8701061d1c66376826129b91c0616490bc8dfb520c86246d7a18a156c8658491091a26dc75990c7290e3d8234fc2ed0f7e1b5a34ed5bb03810f86862855b2196137c86083e1217e3d8404d90bd04ba00e430a93991112496c87382e714fe4f74b2c43e18ce23d8435482cf247a1b0c04e83e1056d19c67b090cd0ce242fc33cc2cf08e519c633c8eb31ec24334862809b217a00e4338847f0c22156c865919b1122235c580846320b613745cb90c68cf33d84b2690cc8ce313148624665859e42fa32fc0630c8a11e231ec6330b1b0bac2c6462785ce183e16795448c0f0b849d6455b8ab642f47b0809b2199156e8628607218a54cc75990c50c1e4ae4863804f09be430412d80311ec2156c027884511b64b3cab390c88c1f183c2428eb28c3713d4053460faa664312305c89929d1181e9f990c28b8b0124a17856789ea49222aec7bf0dde36222adc06f023e2c0482d4559898218fc94541038206052a2a1c059093a48c229ac449105514ae35195c689bf43347b082db08e7065c04e446f898e131417f93dd2735113616a9174860701141814439868210149198408881b0ebc3b7440b8846581a204c72d06a50ffe2ac954887eb1554aa443bf8e6a0ed42ae8770870f00f4042436581ea01143154155876a055218cc73707520d9217cc7230a6a1d7a158c11318c10a6e08180568527244445841d38e6a15543b841238a5203f40e98122824b03fc26580d109f222dc09242638e6a150a107d6d711d21b020f5c2e3032e1eecb3c41a3832e52320a6c6510d8e1f9437587bf11d236246da86610cca36e45018d30825f172c131407f80fe4f84097407f845601fc0a68e031bae0b649d0414d80fe2c0494d8e1a80ff0df403b807f06de053c097822b0e120dec38d8345018e13b40a68dd11b9a370c6de82db09ba04741698c35188a371c10b821d185a316c1498693098905361be807700fe0dbc0a787090e36031c276814d023e552a0a6ce57253637da097c0771b9201fc720848f1c9a08ac384836f0e360df41a28df305b64a0404d93611c56010470b84ed023e313426e84b3186a311410e821718b61a4c616407f80fe37cc03f929b1c9901fe95c84c5092a01dcb2c407989ba292a03bc07900ee37ca03cc1eb00ef08ac03b93ab26ba380a03bc1a30d8e54cc38787190e1201dc315822b00f201fc32e820e80ff1c241b7876f2b6a1dca03cc29b06f2068c363837b0456023418a95330e1e52cc1b7837d00f201fc1588dd31bfe2584177814d025d0ac61be871b03461b1ca99870f2966128c285829b010201fc03c837906f608ac04683150e321c2403b862b011e503c580899309da0ac471982ef1c1e) (ReplayFast.packedGroup 6 0x180451792eb14ea086c458840881ff043c401842908b6116422b899f0e6622bc0aa87ed15b628bc4ea8b2115764ac439583970e9209045788a8f099603fc28b8343080227241b688ad11e2252427c8a7508ce0e84433439d81e22cec087839d179210c43f6810f100612dc22b944d10ba1d2c45786e290bb2da434495468e972efc561443995962c742308ae4873b043c5dd80f1073910c62c889fa873b2cec087880308b611644fb87ed14b228642c88abb08062b6c578874b020210e4589899f0e6628bc0aa92b1072e08fc18e89d5151e07441a1839d086110e6087880308c22b0c0ea855f145e4bac1cb823f14ea086c21c40f1821e10a45de885d02e2005401380f1077e03dcaea8bc881e305c40878015004e03bc07892eb0aaa2eea0f6c42703da46c25e4cbbb021d2efe589846115b52da62af8b6924bd2ef60b8810f0852217425a84590b36167439a855509d92eee5dd8b33101a2c225ddc803100a2c0a4ecc029002a276411c4b3b9676043a55dc45908ae2aea5d7c45b0e6618b24ffc45b0c4a18b434895a693f7043c25a801508b2009c2cd89ff0b3a1ffc4fd8555077e4bac39a8ba981de13b25d2c029002a0ebcb374b9b8052005439c8b9a971b12dc536c4172cbd19be263855f09890d8633189a484db19bc5c6423188b600a400a81510c4a0d841184267882e0c3210bc26d06d2099a0ffc1ff042e086453643a190ba1a3c56142f987420be25c8c42706212cfe25b86910d792cee3ff89ac957715242da85068cb3194c32c8a2e952b1d3c3bf8a6888130e3c2044a5d8fce26b2331c66312f1290e399862a8acb159404149d9933e08c242ec85d16662cbc3ff8aa88fab1f544d447ed8fda1fdc4018b3e8fdb2cdc3f68b3290df1fdc4da485d90ba2ac43fd8aac90bb20244018b3a8fab26b43fd89b0821f043c5c884b708b6008c7058e0d1fee4a9436045338bd24cc228dc5ff13490d4e1d5835283b7144422c8457135a14cc28d896d28ba2662087cb911fb62e445d48fe50bd2297425b84b508b611645c88e0d1c161e9c5d283dd17523f942f4859713c21e3c26d81951ebe00dc0c18f7707d2115c7e789d91f1a00543ea8e8b021e128c7a38abb152a076c52147d5806e046c43793111fda21743ea88db1ff25704a448ff297532e445d281831eee06547af80b902e2115c7e789d91f1a4dcc98681990336218c7fb8f4710960b6416f8a1303f23e849228e8a974b116c22c8b911c1a382c3d384b50b362e942f48fda974b2e4422d84591c1a382c3d384b50b36115c7f28fdb0bae141c22b8b911f9e175c6418fec821f128c08746638cc626b22a5c4b50b86171c2a5899a974348a446d965c973f092c3274b9d934a1b244da4b9b8e7a08da5cac0e5263d2e4600a8b8f832e02625c6cb13145219d458b4b77802a49741f4809896eb1e9c2ce4b738c2a45da3f8c4b705b21fc25b8c74309d92dbe32884a9132127669f0801513b23f6a5b6c457284257925b5c2610b892da600a801d29dd04a607f83a10a4604a43ae49fd86ea27f2560c0592cf914fe2e385c30a7e142a416d35f0a711ea60ca87a88f73024c2bb931c8d6f176c94c45798d520f1416696d1056d12ee1e282cd27f90016310861d05be514400293d11fe1001630e862128a238043118dff15aa12ec7f380050d6e3d642bc8f710f723f7c4f08597278a58a42e48ff304a23e1a3dcc0b90f72166c0b8818f1f0e4da4976930c8f7317243dc8ff30f7e35447c385f11fa915e630e862128a212ec7f38e010c22001435b8f5916ce5aa40c183c11672136c0cc85791fe61ee62f78fd48af3172401b87bf1faa16bc47d88d104ca118a25dc62109763dc4b5485d71fa912ee31084bb2b3a3e1a25dc6211c0237fc31186b7293615e453484bb0332066c7a08091256e3f542eb922d099e4eda25dc6211c0237fc30e80050d6e526c7ac9451097613849b98fde8d6f1a9c332c2df29f112ee9168fd486cb4f847ea40058c4238046ff861d0c462b54b22862106ca1994700861d0c4637fc56a80051ee228540be91b92586138c0bd949a800b18843328fc90976175c7f385f11f0e17241b281ab1fbe1874b04819d11f6484c4388005032a0d7c16f9451105a0fea332c6211c0218743118dff15aa115c35b92cb1582199235bc4bb0c420d947ef809101263d047b886b708fe126474280330f72175c2f88fe71f0e0684b2947b9898e12ea35bc4bb05be0d7c35b40ed8b2e03b42cd46b7897a007c02284c10d82550c2c980f6897718847ea43658c423f545b586210f723e1c1b28e8500661adc048809309763d047b8819b240e095c27393c501f63fca560c027017e4ca235bc6211c0237fc30e862316d21adc5604b698c4238046ff861d0c462da25b5c62106ca3a147ea848529063f225b4cad525991ee631086230c3a3804022813709ce06243dc43658c3a188c31083651c0237fc56a92cd1fa90d963108dff1c0204ec31180450c3a139c3dc8ad52d721e8c2c9949b017e0d944338c9d1fa92d9e1a580c329352d96284966d0a152cf63238b1194822b7c370440d9046103257ec26129292b8e8b78bb68fb3192c32686090fb21b92324c37f0fa2192212ac05904aa192a569d45909124bec4724a978d521af2205c3b108152a4e214832706910b1610482c529d92a461b8837306de)) (q (ReplayFast.packedGroup 6 0x100e4c089a90642100c08c87e5096e116c22b89ad0e420e6c21986e30496192c328868d0d0e1d6ca1c869688670e6c39081190fca49ec4c4879b0866268446495771286269432d875a822b08fc4c689a9064208ac08c874f08b611642d087cb0e3a10dc40d85b90b6a177c4d68975133204541cd81cd020226444b885910ce620f44ca4155847e26044c689a9064208ac4d881190e9e116c22c845702aa1f2c38e84370bce177c8888115222a12044c84437823212d441987350b2d05564c0898d13520c842018119047e12dc0aa85fb086e20cc0fa86e3134a147e36591a4886f04643f2845908ae17e440d8507135a2664390839b086e23244a1875d0eb6147c5b74155847e115c88891170cc2131c262854702aa320c88a4661847e444a08aca3f0e9e00740138457095212ac330828b010216e42da81148def0bbc8bc46e98d1a192a330c457098e20cc34a84a88b87142c08885c282530344094461788b2115c088850e8c271cb43908a788a97091c9324467861e107450442458f7a12dc00a801d08ae26944c88b6d010a185c122840b0dd226043678612848b26943de8459003a115c4ba854b048a266423385a92389185e22b87530e9a26644d684670cc238ea300c457010212b21dec77b08020ef22f1c24721ad16f6078845908ae0444285850f0bbe16f22b1c0f10fca26c44d289ad13422634390839b0c021d6c9918616866312dc22d85410e6608a436086248513115c2b184ae847f0cc411f83171362046414485e30e5e1d9c28887e50ca226b43908759128e24d437c89a88d2f19444d481190fca116c22b86970c9e1bd636386f48bc7194408c89a90fca0c5c26286930d2a1a344d089ad134a1bdc37c898112660cd44a1898d07361f1a198c9b10232115c19885bb16d90cc622b845b047e17fc4d289a904f60cc432d8653135a15044d04331847e115c22d85ff096e00542f1833124ba1b047f745e3934a26a425b801513021b8c3658ff126c2480211fc31712f226c411f85e30cdf26b44d493f9128e24d433a872a8bc704643f283170cde19444d482170e5e131c262882710361a244c689b50bc62692397c45709564f544c842178ca225e400a801d00ca021c34786891342269439482170432086c4be898507c60f644c68989072e10043cd42179126085a337c015003a115c3378b6d0952021a337d4ff130a25e40148015003a115c4d484c5095e020c9338733134208dc88f423f8e5e08fc33789ac8acb005400e8564847f26c439787470a2204644bc83170eaa1c844d48833105619d42fa823f16da019453d466f802a00743378b6d0acb159404347478892046211fc45b08ae08fc120898124322692397c9b102321d9c4bc89a9135a4fe44a389350ca20c5c395c1190fca1be2391c45b0e3e1ca4390862d162d1a2e3b1871c8cdb0e5c2008a528bc71de420389648b77131c26285f5095d158e25685478bea131a2a0c45b1485049609286630cea2c821d0c573074113ee25c93be89f31ccc4ff44bb8d5212ea265c033188511ee0c7893e88c311642f1445d811e260a21cc48b1f810d0608e834085f319b417c44058a821012218c5d52d3d1036398840c87cb13542dd43bf8836117208cc7910231032e44680ca875315ccad043a18e2613ea1cec05d14d50e4e2ec89f286af123c6264341806e29da0eec17303b907d622d84570d15075608c89b0824b116c22b86510cc6192c5924119821e1f541a080f1075e07d408c84b7024a2da40ea855f0d121a3c9758771174a1af438f87030526106c23d87230dc60ccc5bb8f9d03ff07fc5148a25043a288a149cb37146e2cac58e8a81072209a610d8292824b0d0407f80f10232115c134835717da10e45728a812ba6267c45785110a92158c51b8b2b15f6277c1c8812484d307d40788341075e11ec3a6831700fe1fc41c980ff073a0ccc1b6834101e21ccc4ff83e504d10e763a6831700fe1fc419d82d1175e0db21c9c0ff133e0db64d0899108c226521a1c1a1044d09a625a80ff0b3907d60788269096a0d0407f81f50b390d060878029002a007401389a91002217a078c0f1131909a64d6810f0ff626a208cc1191362297408741198f7a043c014801506860e7407f826906ae0d0453e872f06da2ca4ae986511632118408c8ac686db115c28885490abe158c57b8ac713b611841c98b19133e22bc5198125164d0d5e1a2836c8683043c3f4839d01fe09a422b8a75068214442a4855f0ac62bc456189d5177e0e4c4cf88af145e2c84092c06708ce04921a0c10f073a03fc134872b0fd20d0c01480151652574c3288bbf158604660ea8689046e0462134cae10fd22b6a08cc7bd096e1b84087811916322ccc53e8a33164e0e4410d86c9124a45ac48b84dd150a0d5a08cc7bd096e1b843a387e90ef229d45898a2f16420d0410d8601048204644cd8af1099624e44868616823329d41c8834109b61d1c00a802701ea275406895c304d2420483d88ad0f8204644e4439d873a1fa43f58b02873b2ccc3fa8b0886db1d3425b84b50e6e29a41e8878e868703c40878ab10fd22aa20aac45908ae16d42a3850681e303c44d840ff802a116401383bf0e6a074c2aa859107522ea2078c10f17760e740788b3b086203fc087880308b6115c3f68adb16262efc90c872b15862c840ea855f0cb2) (q (ReplayFast.packedGroup 6 0xc8c1f1897c822b07b44d881190fca045430980cd03ea04943288979135226b44c29523064625044be890f07a64ce44c441f783ee48d20f6c11503ab03344bc866f1361049608a80cd024a09b40148015046e07544f64125822a033425b84b508b6115c09281f5136204640f683610c96191c520881f03fe166a0f6c12503da03340fa81ff87d208b20f6c0cd002a00740ff8083010e12d422b81ed2c3612a20f6c0150132033409281f5096e116c22b84c7103e2c4459e89a9173a3fc2092c115002a049404c823f1f7626a44d680cd0cea25e2092c0cd045a08fc115811508b6115c1f480f106aa20ac4198125102e084c0f98f7d1f760d8432586470c920e1405887cf038a3cdc7dc819f140a286433a8a1c824b0454066822d07d203c4419882b07ba05c411f84b508b60074013845702a21894a6b8703042607cc0f6816f0b724f1c0828427038a49940589219024a3eea0f6c11501e2084c08b88330b9220ac066823f08b6007422b81ed015e3eec1b086470f9e3df47dc8f3703be3d9a116c4b70d8208c210dc5611065084e0668015003a020c0ffc289098a2db2092c1250cc628aa0eac0cd02a725e44c2821b134104a62d38974822b033411f84b7022a1b04ad384f902a6131c0ff915103ea209c0ea4115936212dc08a8153098a090435e84c70b921d34066823f08b6116422b81191036209c0fa822b042608b438e871f0ec60a2403280230c8e0a4c0948a29145619648dd4129848a2a945308d0b025109163bc81190fca0e5c20388cb14a5008e25b80150046007401384571482280c370422d847e12dc25a80150f1e0f741e3822c84831a3c2a0421382321f945178a75166e2aa41c8872d0ef2101c51641f592f226a4193898c82a7033400a801d08ae054c03280870aca12a4328868f13621a240fa8979130a26844d283910e5a09a20faca2f162629d4590821b0e5209048ae412982521cb41c88119161e2bfc120881b104e09ac1498aa3112a101c4648a5282a72db44d885b5023104a610d9150822b26c40668029002a08dc399801d0232045409484c50a8e0a2493380828253005400e845716da021c2b284a8822b04640668029002a08dc00e868f0ece021c262872e819b04544d88119042612dc12286bd066220ac212845708b6486441986c106aa07d420187e5048e08fc22c801d059a349c97b85bd0f9204a40a9861307ee0d1c95888ed0ac61cfc5628065086626b44c2896d12e210dc066839482a7116c22c83451af504a62dc82e308b20f74094828f1be623b2094c3ef0c2607a408c87e508b611641ba836f07620704476871d02a62b1439f80650252262420087968253270c5308aad153a04a454c424588060054122925d1fad091610981f5136204643f28115047e091417c8299131a26243bd83bd1186256ca93879313420cc439142f9847e07d400a8b8f05c9091600a83dd054a08b604c82e484270454123823f03ea0eac1478651080626c408c87e5096e084c3608b3f135a0f8c4c283d30e4e1dec4c44213848e0eac1478b770ca204643f2821305ca0f8c1e98299130a2624396877b0f261c9c4a889ad117a2074ad289b4842739343288119096e116c014845912fa247c15b83c707a2261402582132b0a26b4a18868a842704643f285a526f107d64d881190fca116c22b821503ea0cc411689a9135a26144e386510cb6146a0fac4031362046408a84b708b6115c35e8e4d048a084c17c81f5243220aa1aac74d0e9e20aa17cc21502321f9422d8459135225b44c689a1134a0e64394920d1226240c48883551282256420487c7130a26b439b874d0e3a1ddca8d4213896e1af42018115048e08fc109804b2b09084e08a8245042a26c408c87e5048e116c22b896d13421ca41b481f52432084c4d689b513221de4a8682f8848b100c25b86bd042a26c408c8115048e08fc22d801d08ae09142fc80af2b0a26841b4864b03ea4864109828310521cbc2ab836c86d31ca44d486c7023212dc0148015003a009c37089a5103a207c329920d135a217c31a890303b60da44a08a548bf3393425b840b0ea21d3ca188e6b173a26a22b1c247096e007469392f72862102a122c403136204642b18245050616d63b3872e8b230e0418542458806180425b86bd1c9a04542b181f50b22109412289b48b23158c9fd8115047e007420184b70d7a39343a6840b015e07d44d88119096a5b54370881b0b2d158e20189b10232045422d8457105648642b186510c0219722b1c9b1023220ac22d811508ae486410a8562886f196c5768a7115ae04a44e84433965e2bc44ea8a7502522b6a201c9b112760462109c45b08ae1ba208ac4b7022a1b940aa89b1136a26044d489a502321fa441f89631232250c48589a1066220ac4d6865b26f22614116874107c6084a198c6910661045608a841b01e21f4c219881b1362100c4c644338e9e04541bc845b08b2106c07887cd0e3a10dc4d841159362046408a881f103a10ca28fc51f05da0bac816451f8dee40ca219c01d0052005401389811352217c4d681db0a3e1c844d481190fca12dc22d84570d8e1b8c125864b0ca210ca28fc72102321f940aa89a50d96196c219c759128e24d4379415588b6115c5cf41159362046411f84b7131a26044d4832102aa045420181f510361b8c4d284c70a3d) (ReplayFast.packedGroup 6 0x5ee33895b302f6582a20ac7bb032a0b7c1af83fb07fa10541e746638d461986049857704b1197616f967a8cb3188416f92508caf48bc34c88550c62237c23645958d4e1652323c6a52c6518de35482cd292518d6744808d1e89189e2bb82888c4b02e42d3461f8aea096230cc18f1199185e22386b6897712ec97a461385fe08b4959460b8ae6165a300c5ed0f76063c95186bc8bff1ecc2259286826317b409845f98d5623322dec2cf28a516e692c819b156916d6968884c8b4f00d49cf45a58f5e324c48a45a3a452080c313922e8b33066c12f92068b2b15ec12c45658af61ab412c456385be51c22b0c0030f59157e1c48383037a27322a0c11b1ea9149e351836928621b441e3451bab9a12ee36881fe874315dc1d044598bd61162208c6a9059a59ea1d0c183097503c620880f1074113e608d9000897f066c83144b78d464a3a25ad6c71d4911763d785eb19261172241cd950da24f1222ecd951506186436887c913c24f1222dc87126d1085e3519431042d11663d78c931b29115ea748ea088a340c481c94e920a910de047826a88674ea42cb441385d653a44518ae688231ed4b6943a187424b72206c7bb032e292a078c5d50f5e51b43b38c93105213840788d948813014481e44078d6a0962201c2ff04591006008939087df2e8442243e7806242221eec03300723b6a159c30505650f4616186c0878f1eec35e424580a2091202ac3c7056d005600a8054877f005445b43bd802a28c21cfc0152aa90e6600a92088537005414d42b1802a0ac2081c01502050e5e00a845c872b005432b4391802a5b7a1b6c0152aad0da600a925286c300548c14355802a4c0a1a3c01529590c0e00a8302866b005430f4331802a57aa17cc01525950a9600a952a81bf005406f4293802a51aa145c01529210a2600a8a66850f0054357426d802a264a135c015279909a600a93e884b3005425f40db802a036a015c0150055092616f9478848b0bbc805424196163dea11fc3930b3108e621189ef062508de00a937b2706014c01d8a110162023c04d94ad03820dd41c48107042e52aa118c2872ca9085e00a86a324a6023ca56821710fa18e435e928f2dce27e2116c7512c6d086e2b893b0842f0054351809113764aaa109c2eb04b60aec30541ff802a24da0fac73f154d07b60c993ad0aee02f4020817902d24d940e2810507b203ba0edc14307b64cb20eac7bb08bd074615e823282ff19dc591941c82ab005455b96c30fbd054e00a80950bae12fc46289b326e104a624a945e824b0acc94b92d88233024404a830e821f065cacb41018f2a50ec12c40ff854a0c3a07cc9ed2326550479140f18f9623b2070d137023642ba068d541230d03366618fd92d923f0a033c17f266d009e2418e4880470ddc1c18454803b0a2c35040158232043c011801d019a005401380f1131a26a44c28067101203844d6897501fe1cc44108995152a25b407a836f06f203440e88815279e178470a40f1819a0d1439e8a9500cf0464087801d131a21bc4d44023819a008c3d9810e80531d4c07c4023933a00744c6880d1351007608080cd0046265439d80f1002a019c04c84b708b600a400e802707ce112c1eb83eb130a25f415b858f10be1eec48f821513b208e44d681db0c4a194431b4101819a019c07880150132116c22c83eb12fa040408c812508aa0e0c3d3412587ae00a425b83eb056e0f9c1bb83ab0f4a569c48f41198f660332080c0cd01e20dbc1bc87b308a903c600a8023019a12dc25a845b0052116400e8027062e040440c882500fe265442f89b513521cec078879f0e3a1d44a1889b3023104060808125021e04a44ce4101862e01fc06681010e762a544da4125804603342c789948203008c4ca4067819a008c2ca89948047008c066845b0052005422c801d004e049408780670e9e1dfc080885f1352054c403871d0e6226b2080c9a9019a019c070897527da2664080841b024a4f3c2d0877f0e9e008c12b845b08b2054c38e87390e6209b412489ac82a7033403f832307d625f2033c125021e008c12b84db019a12dc22b89b502a626744d487ef135a545c20688210aca157c2a4896d06da26444cc80670d061b844d28b9d21c9054e08781298fea26a2092c02304ae033422d8029002a116400e80271032209441189a9136a217c4d68675073e1c9407884110a4e26044c483470f060f7c92e81250f3a1c7439c873d1736054c7ce4125936a00a40138015003a217c07889a9096e12d44d9943108b6115c58d8119973a397a078c0f10251008e26d80cd12f2008c1df8155136a26a408c8825098e03341df8b9d08b6116472a8e5308a10466066810f0fde26b442086950d220db2011c97909b612dc092802302321b82092cb8d03aa0eac06684b708b600a400e845710324f3c22a93a707ae0fac15b84130249075625b845b08ae0cd4092c6e30bfe0466343868d06d9045630a91ba81e316842d18617133103360668119024a03c43f28403022a14440ea8979136226a44c68b6d072e19443b3882b106626b42ef8761128e252c49a88b30cda262437a927a83ab045409280f1019a005400e80870106159410d411583aa0454a7f8403023203344d889a9042e1cba0eac11903a9049625b811507c61b045bb8119047e3ef208cc0cd12f2045406681f51352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15cc9f1849d125a4aa409d865f05f20a3c1d2813d0b0e54da004c19d0c2a00e424685cd060e0564004923b1112223c44888b91476235c0e343078b9a21cc912887111a6220447d81c7838e118a09fc34f1ed602441a38fd3033a4c740468fb51be615cc0e495dd00a605cc9028873244a218444083411fa2127449684770cbe0be428083070685022e7c084a7026a032c0738091263a15d41a795dd00a653f49f28a1325c204fc0458444860f13943518ab30bd6070402980b306120c1c9a387650add197634e80ae888b4c742ba83e5079e1112296c4eb0b3d13c61e783f68117127449685ed011627841d9856e888b4c742b986a318ae0be495286bd0e821114b234135ac9a199427893e3026a19740b887bb1f2a14b49be8347272a23acaa489ab0cd33f547e887571fb514b63dc852b037e1ee49f18fd51e763dac7e98fb50c2a066c0b9825d170e25cc7a98b79263a16645838fd1171617342468b8516fe160c0408b810a5a2d0a32ec66509e21ee432e937d068e3cec7b58fd103364dcc7a9819512dd197679d813509e21ee40df86650a563dac7e98fb503362d8c32e819503c23d4c7ed80b910da509c1748fa68ccb593409a8f808cbb220c4408871245227722d1c49d08ed166602c89bc8a4300f43654513a2a611f2278d64d094d07ee7d982bb1f49071e28985ac826b2afc35184a727c604d449687bb03f61c2431586bc826b129c9f180590f7256743dd852b038e063c9f180591be63cec6fa8f951faa3ed47e88fdb1ed63f4c01c861504ba12343ab86f10b960684340891d1236234445c84630b5a136c26e84ef0b3a3d4c62b8ad5026a0d8ca2741fb831e17b424e892d08ea23320e3c7bb031e56743dc84b70be6112c290882f106618ac93387d118ae071c0fd44a781963f0a245c8e510b602aa1ddc68b1d090156166805487230e44147435985be0d621a7c57706d10ace26d861108c5032e29580ca846f120437b421785be4f420bad49b0cb9032e06581278d461992068c6a32c1a0b3400d82b28197198c06586a301a208ac7da914b2066437410b843701f605d40c591a10d221bd48cf91792226211c438888b26d22704b18908e81a3032c06881a3024d05d635183050775049e79d8f951cfe37cc01885271faa122c54f884511b611b431881271f4e0aec34c41278d460c1437140d18196593406840fb80762afc047805304da08da068cf3b1f2a37cc2938fd50072097402994fd24ca3e9c17382bb106a1df2065c0cb0d4611747da40cb819603ec1aa80d1024e3c348ad91d51fa600c412d84890302481caa08199230e2ce4008955a824f01440508127069e06040f68174869f01440bb8b0102eb05d41a784a722b10d3e278927110aa237ca2c834e89e33b9cb4a9084894f3c2c8c28257214505d6167955b131e00b459c819924ae215446f834f28b205d48ac434fadba3c2a0bac25b090a481a093cf951cfe3f44018825b09125164908942e81a30d54068915b1fa600ec0c0955b0812461a068c0d1024e00ec03341279fa25bac7c040d182ea3e541d080d081f71a8c06580fb024e05063dd82e327a1049e7ca8e7f1fa23dac24486f72a823f4c38f8fa681f7032cb268f951fa23dac24086f71fa60a4c068c4091f4d032e33186a301a203ec1488691019625dc13540cb81a203ec34882910142032c0df8b7903ae16648ef40cb81f60344028846509e2049c786915b23be43b47e990a500624bfc05c80cb108e211400585a3230d049e07d80d10d4618042328127095a5084348829105c633e2093cf951cfe3dac7ea92ff09ea515a07dc0d10d4603ec1358293011e3e9c7ca8fd5057600e433440fb894e1a8c300846500a2034407d81d7014206fcb268f951faa00e45bd8669059a3e9a07dc5ed157e3e547e98f6b1faa00e494f94330c2a214c468846309b60d3a068c0fb02821a8c0938f0d22b63f4c242867901a1049e093845d85c653e212bc0310195049e7ca8e7f1ed600c412d8485200d03ee351826b0526023c7ca8df31f4e117415d92711fb6214c07d81271116095c35e861113c5050635181410c030ae4a7c41418282129eb268fd282831a8c0a084a703ae495c429885710e2222c51d87270f7653e435e82e30c223e547b58f810c023e9c4f1936902e2095c9858f528e4f1a8c45f46019be63e0422e834383c23f6a0ebc19f0685050625385ed02822afc0eb8df30c011c96290857309d91bde02886f68e470da42ba84b70c3a188c4df471f812a09aa38ec4890916475a278c4ad0bda2a6ca9f813709ce1ebc62e40cb84b613c4a9d8855019601a237cc60f0026556a37bd351253d1bd68d092ff1de5166678690ed22b644ac018848b0b311bce24393848d171a2c12e8e768dd325dc4d3832713151b2e04980bd005519a612e805109e20ba442988551116237c9cc8e2f0cd2504a35bcb0b1f4d1abe12f91508d3339fc7ea8fa71f2a097c97f884711162702348c6910d323c3a350cb112b461a243ef46998d223bcc12e8ed88d2f0b341594691ad96468412f914a8d175b2c65e468986fe2b7c45a42f38d4e278213cc44704120bcc567963f04f2498a1a8c4a70ece17ac1a8468785a2511a21dc18f087607ea33bc13515b2022c27384a88ab7156c93246758332066c50a8f728ce71e7c995466f8f7625fa336c4eb2685) (ReplayFast.packedGroup 6 0x2c04429845b21510d468af84d521e23f5c0259049225e067ca5482cb05724624174820526424b9c8f5885310aa21c444588df26d248ec85491e527c60d448e496dd23b113567eb875f29ae13523afc04b0ebd13568af804b1fae06042bb9049225e067c01d809705720b2c087918923b20ba410293212dd602a48f584d5239117fe8f0804b209247b47eb8abf1e221d8487881a128ae557442a91e501ca535c8248f110092457c90585ff1ac91d868f6857708f51d7e9b1804326c60604008809d02862ce444b875f070a0a343e283d32a3a0c723afc1c50eea426c3af474585061d123afc42306391d6675593652c26071226ac85327c6222c91d91e4883720cc20d882882db135426b816c8e9b3abc78d811d1da11d2e08f907282031cb40804737a69243d21ddd6cb0775077608d81dc840317cc0c7844b0e3a4f6c9fd82008b6b09842da94de81df21a407780f68e3b17cc3d994428dcb50a4787871d238d1b1612c86b3aad211f22aad3cb10e913d627a8adc894f04842e6853881df2c3407742b1823a055c785423b804a0ac2101c49f047507ae2f5969c8047111c01182030865008e01184470fca0c5c03f84331c8a07aa219c0231fa5009e3dd82d92b8e57842194023888e009c01182038fca1eec94d81eb0e9a080a011c027088e1bd43df84a711821acc01142038fca0ddc1c1874f08aa0342011d6a92b021f942fe8555267e1eec004820f0406008c06844a78e96009c37a84a70f7e2304359c2df1f6a3e9c7ca86ef0e6d129e37a87bf0b9e1aca101c7bb2b02060ca7c86c507521cfc96e40278e96111ca0595d12b8e1a9435387e500120b6418b807f0b9e1bd43df82030bfa009c06a84a70d6737d47b582431aa23d4a253d5812d7e07d44f0945f1c71009e3f280090b9e0c5c03f86f50f7e080c2fe95c70d4a1a9c16c820f0d66194437584a72b025afc4f08d8908ea009a253c4a7037e33ca359d5c7097a0b6418b807f1bea3f5412186b31ea635447b54203ab8e1a9435387e505b2083c3dd95e12ba21b942cb8da90e7e1fec1018da708861d344f087708dcb1f943728da3085223a4a88828b149a0ce23a9c49b28bd1d2e22387e51c42387c0f58f808e8f5b5c3ed878704b107ae0f587470bf91d262c986c48e8f11740cb82e3275221fa39ec2d904851ace3dd95d103060ea419a4447888e1acc00491e3233e1bbc7e9809b157e19e48ad8f0d0426461a394c6110cdd111e3f287290f7e111c377800903161eec0c788c11bea37cc7d382eb0d3a3e5416f866f049253e443f952d0c3a188c35389e10eda19a46dc473785d61a7239ac2532c01111e004818b088e3ed2398cfa929d23e5a397cfa529d23e4a395c0e301a11ca6004818b1fb11be637c851e8e3f23047d3469d8d3a53a237ac0091fb11b966d196411ad11ace00484468d3f28547b544478fca1eecae3818f05b2111caf095e30b365b5c06885ed25d51a7645186d48d33515c1a4d4f12ce90c2618488e902690c7e6b38d870fe6362218ec349063a2a4c18f431d97ae0c745e241278972049a34bc4672da919ce376961682f74cfc0bd417f8ca205fa0edc18303b5054e2b8815284874e84121463d857618f2332c49b0cc90ac600882b08a2b2cc428a42039006080a2d4c5750ce507d63a981f48a5b12242d4437b86f614b202ac6b300a9191e30e86468d17139c8e5467d8d8e20da0a6c5a10299090e0ca82428c7b1bb431e4665a82e1d7a2d6c37f0fb10efea0183be8b5300bc4f2456f8dde1a7a296c385199d0c7e18f8bc085034bac5058281046509c6428841d0dcd015e01f838506e609c4a4e805720c90ac626b82b08a1f1a240aa8b1085630ac428740ed8b2e03b4a8241278aea15cca4d86bc8013049c004412594da049228ac86724ea08ca1c7c38f2a51129e0eb900d2031111602c813d093a197caaf43a58a0a519a184c309074a200c4048c12874b2f643fd8bda860f20041834343aca247a2185cc0d18221f9c6074135826a0c2c40487f718290c2e60687f318210c266078c0d0ffe2f5a086c10d00550c1e403880d1ae90a3e07d95b6851725741458da5101235b2145c80310021fec6b542038fd220046b741c7982a2e2c2d48bf6827f109c0aa413d8ea6572209dc7f9182d04d65eb8bd90fde2f72092ca4106161b9207dc42708461b92068cdbb182d0026351845d0011032e1fd83f907464afa045c2bb13c501d6024861a80133e540658fc300121a8c068863f13f222d46f98e7f00ea3cec0458095002e3e9c4b5847f2a8214ac7da407581a218fc048805f0a4e55441a3807481a3002429582911cfe3f543dc8f6b0a563ed4248825f007203ec15d8fa705263f4c06890071e7503ee73f87b91ed6124412f803901f63cec903897703420d1c7e940fb9cfe017c07d960d1f4d03ee30a919b1112496c87382e727b9022e351943104b20a2c36884b680c34dbc030931504ea1daca5e4009826a023407d84a7026a02441a3834f01160724aee93e300a602343518df31f2a3f547da8f6b1fa6067409f8f5302763f442e6800902e21eec09e82b905765664b3d8fa70bfa0c142968124827b185412e80390d46071c91d93990279071e24688891122222c45c88d7123a16b423184ef0a2a11f4318867c827b080c34b8fa680133f4c7e88fd50d461804004413ba63a)) (q (ReplayFast.packedGroup 6 0x6340e98211048a12c42e287c3005e41e2258c6c700fe423c8ce85db023e00bc8cf854f00ea06643b282e70a3e5024012860e848b2afc34882911de61bb42598d1484232afc3488291096608420e9c6c709621b9412292f3013e0c3c28f8d5f03a64792122c2910d221adc1228e93207e411c5d69024848b1a44148824523423c3c3e189ec848b0844122955b005a529c2e291948d6f1b1c40342459de653d478042119a2a074e37691a2838f0c5c400415d9ea63cec7e88fd5048a05747da82011cfe069e13084930fa9057679d8fd51fa23d4c0ae8fd7034e39fc024849315ba211491480a705ce0bbc35b41a782ba3cec7eb82d51fa23d4c363959d007e09ec7e9939d09ba3f6c334877d04221efc5e395111829057679d8fd51fa23d4c7ca80351fae057473f959d0926047c12f8fd30a9e01d40cc81a105ce0bbc7b5875f1f4d05767a98f3b1fae3e5401a8fd51fa21b1c02c959d1fa6137424686150422118c0c788cf02ba48a47b580a90aee069c0cc92df281205a45ea8fdb0cd2004493d87bf15222fcc5c181d3038d09167ea8fd11e763f0cb598fb51fae09147e1481b9f063e1c363893b2ace0b547c6820f1f0a206628a86178dd62be2294cb0b1f45145e02c956480df2c047e88fd5091a062401c8615102e0b64b308fdb0cd21bac30b8e7f0092097c340891d1236248c46888b9109e118c03784db0a2e14a4aba96731fa5185e580881703120b64b308fdb0c2e008a40bcb011fad20560d18ed0901b097430a8681132e118a403c30f0a3e341a401d40b20d23b1488c9015222a00dc2ff84930092137488d809b282a43f2400c1a30847502c8d14233957e3c420aec037017206840ae887310c2234c23186110c2a3e5413d82d5200608cc08b92d282bb02e40ae83b71479084602c8fd50d8e0b9c1778fa70fa60a4c95e842316163f6c3348fd30026084493d8f950f7e2a4430a80e31b625b846c647ff972216fa397c4dd006e0c5c7c9861508c6235c45088c10e5d15b630a825d1242118a1b2c1ab048a3e047988f871f063d24ab394c909ba3e14470893b11ee15b47c6424586ca4f8412246499fba1b1c32447f9a99221d479f42458c6606ac3638f3b1ea63f4425494c909ba00dc46e88d108c6184430a8f9505aa51c47ed86690a2a1bac6c282450c52133495e8fa68c931f4cae682c31fca29fc107959a8b17532401c84dd0b1516b625782c68ac718842b144d58136404a221d5dd1be10db604a820906da2992120c2e705de090221fcf7b05263e1219bc09309a90bf621f864910610b4617e85ad26750b1613d803f0106052c168827b011a0dcc1b88443058a0cda343c1950d0d1116280896908891fde7c98fb31f921fac7d2472f8e5e3eca3fad05f1ef51fae12e87ea8fe756fcabb94a28fe33cbc1778f648fdb55a412c47eb840a0aec92047e9a04e084c81747db8fb6048408f90748fb742c408d9138846b18a458a82df04691f66ad785968fab00bc2e247cf862e5b2c1488ba28f9318fc859942b0a110efe1779307040a487a180c2bb0f8d006e167801a80c70b3420883bf060249ca00dc6a90036018c15b91992a89176e047857104b21a942ca818d0bb64b7c27d89b30f91157e2b8855f0bb2086c50b87cf0a0a140c0de94d9139d0b0616094528fa71ebc1e847d1a74e0894ad5829300ba109418647a584b215cc27687050e7e4aaa218c5710f4a10c4b5c84e70fa10bce3d794710bd61b04af08c930b2e181417947d197224d32289c05f12be1974088851307311f2628193708ccb46f4177917e89fb13f433247c783364c823e0c08f04d615942ea86ab13c24ed23ded3af0b4d1ede08d812120f51b6636c847c89fb06042bb84fd09fe1754b3693f713664dd49b84665811e13fc2b8855f08621e943328259146a109c52481bd070a37a227cc12109f11ec6018802f210104c60c78130804f17ac01347ad8f7a1e962ea94ce8f3f1cec949479da61255ec532479b823e5164279882c8f1b0e14b08478b8f6a165a366cc5918761b3462a4777a4f654b43d883f88ed3075c575475fa57a0094a04474ba23604848d645ff8ebe17fc08f906882d321a4284857f02d11b9e1778ae68d870b643d883fd29fe20aa1e8c6a907a10e0e3c5838281c30384090874a80c3554c030463780be140427f865c80c3018424d847484e31e240b740618c7e4dbc030876900320bf413888b50dce12e4a3444238586596a1c1c78d04b10c4e16686a925a90836a0182cd0d5218dc1e282b7004a083410883132b0a0e0c1b88423256a1edcb5e86c282d705ac0b483c301821dda1e6c151170d0d463f28350802b0824504803f079a00545b3960f26811e5e7f58f9929d23eaa398c7311fc51e4e05c878fa80e4d3c5004787807e583c041478380123f5a3bdcbe510d241021a4c34925cd0806100877b2b3a111a37acabf0de91dfea8a8fe08efb2cd49759275166232b23bdcabf1fad119e23394f684032afc100410d88ee52e40864777ac1e4b02100c2010ed756747eb4201957e08041a88df31fb637d40c78914840308047ed441b883652623b2d033034243721a8c35123451d8e0be87588ec300cc98b45a380b2168a3afc1210bff445477a811b2121135605e89eb02f50d468f091ed0bfe3f5c26a90f10ebe535c1a8475fa25e012c8248f112a9e) (q (ReplayFast.packedGroup 6 0x9aa060c7bb1fa23d4c26e846311ae2354450886305420d041db8f6b2b02060c2688b7107f502967e88f3b03921f4c1d0841105263f6c3348f6b166217f40df85d1033633aa037c3c50306538456893f507f60fe420c82f101820d32035d4c913d24dda021c48f0f85006e021801b00d601bc58080a5092e4ab4a99940b0292071c80a901b1d1e408c7fe811f0dde123c62a41c7814a125c23a92ad2a66502c04786c728fe1d1c13e8219038e130417092f30c421d2210cc2ed0d8e023c3a3821904820b1c83087c310a6123c44d8e2329d2442c16784ba858f1b1c7658dc31daa3a7476684dd0dde1efc6b18d8b061e1aa43d2424184821bbc8a3427d8292445476281f90bfe445c2478de6838f3b4489b81c720e5090610c8ed104b61bf4a6e42199d86440483381c7891e071a052d40b22520864764848f014901be035827d04824054037901720360b1c580947f1ffa407427996191d1e0524244811f189e54e41ab42c7894a3a3c5808ffd2ace4074a2c88e5109e14b4810825b09a90a0655e8a4b0e764a4c23b424180de1b1c163947f2c320904765911522460bb42428bc30f860c3c52b91008483090414043ef806e137405c929508c50cbe83980b9227a1e3c89342c788fe1294ab382811d9644543e19101013644da140cb0103463b44140906920d6111c8374281838e446a13ed40b00d50906240848f1d8d01be80c9129224201bc12082191d921224052424180a244a41ad8ec9091244bc16d93ad20da052408f8c5507de2b72037d12908fe01bc0528219ac9a44ba052d11320323b240e38b0120d901be897940f095501ae7c093f300d63e0c2408f7e80d701ac2628f8080d73cc47c18f81092e3dfc7c4806b1efa559c2238f8480d73e0424b8f7f094a39d403582410c42587413e82d50f5e0a0432b406b9f02129473a8033092e35e47bf8f831ef201ac7c296dd11ba2384472889b11a223fc427806f1e92131c7c085c90bde3e34b3a8a63065e089a037c4dd0a5a118c30882192b9a1fd2035cf810ae2175c052884515ba56c47a4401b808601ac23f806f058e2afc2de85b5157e11fc9ea818d25e64bbc36385170c1e41844298859113624bc2478e411c86456448a85db29d247748ea91850ade006c31884788c1f123c8ce4517831a4bcc9778abf0d8e372c6e48ef31db224542ed82ed1e2a145c78645bd957e35922dace93091e4112037c06b08fe010c163806e8acf14a474084851f8914a624784811cf912c673b84891f25062e2408fca813f12047c9406f9fa201bc2478e7e80d7010c04f806b27c20614258818b209112c60c684b10092159c97792f30a5246748478add108a48a405382e70df10cae377832a8acf12c40c694d5084614a63e19079038e4562258c18d1b9637242588f0d1e224bbc97989151de63b6478a82ed0a2f1bbc3df869d0b7a3b9a258d59d1e2101ae9f0806a88ef1ffc2e04447a6a2492a21fcfb90f863e621b2cfb70f863e5a035c04300d61dac7eb81891be637d448a843e80d73cec021809f1cfe01247e88f53023e00bc1b2806b108a48a405382ef1f4e047c017806b108e234426e84632d023f5a21fc4471fb50d9679d80491f6a159c035409f813e1294163409f957e01be7eb958f0401010e021806f06ca027cb0c843f226a123c767443f89221234765409f86ca10fc04f8b01203e3b3c024913520e211dc56e87992231027e21f8365160211dc04f901520363ff4747803309ba047c564884711a2118c30a94d72025027e258809f102912c688a8ec520d201240178add09ba211c42288d12452446c23180a70c2a0b9c17790fd1616441a23bc317100510feb0c83659f0e3e0c2468f871e620d9473a843f013e3df221fcf311f0e3e0c1b28e7500663e2423b8f49087e206c7bc443f8092495412f8845240e48a40cc80a7142a0bbc3b4843e88ef012426e8add108e2114468922908c6029c30a82411ef10d967988f831f0e1b1c1b28f7d0dda0bb4a7a8f7f00b252cc24c8477297212c401e8f8909ea0c3c6af44f5812a0a4c1b044b18c623cc47be82ed0dda1b1c7a484dd006e15b47bc8f8908ce357a1b2d5871f0e3cc47bf94c911ca216c92b819906ca28540eb95671f090d967bf83651f11091679187c320a508ce24684911d01074e2478e84838f012427a9060834f3d3c73d804915ba00bc26e8847108a23449148fbd08c6029c30a82e705de14a47c8415d861e2f12037d3e1008501b642282ef12a9010e0218f81160244b4894901920da01b4889806f034e3b22037d12d222600ec03794d721fd01be3f59419221101b6836806f0292535c894912d00de3b2408f8493009243fc01a825f00da211491480a705ce0bbc884828500264af4259815119ea314a037d40f225d010e02181851e763f447ea806f1f6a080473f8493013f098401985c480df3f547e8818900de027c73f849309663f5c16a96610cd214545f4409f8a2e09ec33b406f9f2a01bc79d404382ba2afc0e380432342429c82391d71e1e4184024885501ca036456e4043838e063455f81d300864bcc04f80970a3e0ae41198e93208a3ffc81986ed0b6908ce15c823300921c64053908f233a215408f802f01ca124c03541d3838e2afc34881d31d2641147ff9025092600bca6f8211908e2344a3741d3957e036455f81c70d22) (ReplayFast.packedGroup 6 0x5a6ca5992ad08ea18c431d8f9d1fee1bbc0c58fe905675b8c9aa856e831716347d780951c06175c135850326e24d640c18f72829b3ef406e84a5029751fc7e5818b088e3fa204fcf93013e111c7cc40dd8d8e037479e8f371e663d043768f4302965a6ca598499297218c424680390ada1374796858d007a13d479a414b9e8209743768f3d1e72121c31e8f350c2a15541498f3e81bb1b1c0a58fdf1f6e3e5c376825d0fd63ea404a8fe10d5203747e2969b29661264149946329723f742bb84f52dc63db401e885308b63d5206ec0510c0203720a5c6c702960acc15f803d029a0ad44f68fc92d3652cc02c84992972148427a8f7106023eb215ac6c702960acc15f814d007a1bb4162969b2966016424c94b90c62148427a82b50fd64d647b242c58d8e052c15982bf029a1bb43fb81c903fe0a4c2bb8fc7037e067c5c4414d807a00840a68fb2857f072436382bf1eb23eec7e4811d09ba0bb4b4d94b3093202fc7b880930aee518c6f49569070a5a5c61e84cf28fe142215fc6c7057e1bb417682c504ba0b1ca598631091a185433d88bb12350b1e7a881ab0e5d0b160e48f931e961234a598499023a02fc7b180930aee518c6f495692d2e30ea15fcf4f1f223ecc08e803509ba123430a969b08c613bc46a88f70a721724a0042b382961b1c7e594b300b21264a5c863105663fbc29081510d8e3ef437682ed056a09742468f9b1a22357433a85e319c50ad69ac8f6285673fbc7de86ed1f3a123401c856d04fb13747ad414b890209f40b389ed1f76492c22388531fce226c2b8814a84fb3fbc101d6b31f79059e9c296b300d63ee41498fa2829707fca748fac80df005400d806f2a663ccc79e81c91e82561c79c848702963cb401c86152ace3cfc3fc88dd11c2234447f846323ce136c79785770ec5052e01a8f3d1e821b1c243861509ba118c46788d511b6218c3fc8469068215c42eb84ef1e5e24ec23b932c80df005400d806f2a66080c0a58fdf02ce3ea44608fe084071b1c1018df10e7a3f2a106c5d71495080e01e969b2966016424c94cb070e51fc8818b14829b5a6ca598499297251fc1b0414bad06559c33a8fef05ee3fa2060d3851f3101be00a9533002a1b1c03780c12ace561c7e487bb2ba2571c49d8b312dae3f3c375830a80df006c00a806f1fbe052c7d4814d02cf0bbc31995671fba067ca1f8859127624bc4bd8fe48297052c0a6d5871f89052e7ef86c708ca3f84ab387d32b9a0f443248fdd1fca52bc3da814c8183561c7e5406f8d8e119403795672ba2571c49d94af0d4a5b5c26280c102ce1cfcac0814b1eb25ac47b8414b80721204a64861511ba23449c2846309ba3d5a060d57113d901be2408f9b1fde3d6c2c58f9c802b006c79d8fd100de3ed400a8e7f016f012400ec1c720c1005600e8f3b1f6a0bb400a82031f86492c42980b706be2b347eb40b791a2226c0398fd104063f0c2408f3b00a200fc1418f53023a137405f803708c63dac7eb86110c1a15847d382a100160edc05b86d6803b3ed47e88f3b1f2a007473f80a580924184090803104b64b1200ecf951f6a00547e88f3b003a03049c0885310ae3f5c44d8a3b29d23e9c0528fc3093e016414983871fa6045c41c83131fb502960608fd72702214c44d94e91f4e215446f88d100721204b6e8fd30ae206543dd84110566167200ecf951e763ed417681c9002a37cc7e88df50d8e3d4c08e80a51f4e0c3c15d8ba71692102499082e51f86067c0cd87bb093e3f4c7b5932d2cda4e2cb3886b902960dc400e40a59ea63cec7da82ed0d8e02fc7b5820d1fad01be00d8015014a389c7e88e7f02423cec7ca803100de0304120c48f0a9d01be79d8fd11cfe07241208fa7029201ba120c04904330bbc103c0a7038f2e5442a406f9fa204840e382bf1fa23cec6fa81c91fa6067c2e68b4316ae06fc2fe87b300dd071e1498fd6814b006c05280150d363f5a05fc19b06820ad405440a58036005479d8df51f2a02fc7eb80c1014a3e9c095c12b264105760118fda82570ae412140c18332066c34f40bf9f2a37cc7e88df51ea600d47eb80a51f4e0bbc10287bb05b2571cae895e1097a184419a80c109023f0c56084ef099e140c1e085971fa63dac2e48878814b1f4c7ed82930865005679d8df31fa237d43638fd5014a123409580bf1f6a1bb417694f51f8600547eb815d00b200fc4a98a0916160b2405d841d0d2e0db43c340159fa237cc79d8df51ea65ac47b58fd702ba254c50483cb002904ae7ea8fd1091a3cec0e48e7f096600cc090854f16a206640cd869f029102fe0528f3b04323f5c16a8059007e09ec6f98df50d8e400c120812b027202fc10394a30c52071a103c521142a57b410394c2817f0b543d7947129f60cec19f86230c3a0be405f8394848301648018fd103921b1c7a996b11ed64e2c16242199faa3f442468f3b1f86532402888e510b63f5c03580a72afe3e9a038c07110a902967ea8f3b1fa23e542468615007202947da86ed04ba1fac7eb8fa705263f4c0cf96e30b9a214c42c885711a220ec47f84632a1e1a02052cfd71f2a00e47ea86151fa2123479d8df505b202947d382ef040a090c06041c79fa23f6c2e88669032a1eec6f98f3b1bea07247b5819b038e3f6c3638fd30bfa06fca968cec838f15c4525859d08fa0fd4336962d1436)))) (q (q (ReplayFast.packedGroup 6 0xb1204fc49908ea0164a59969b03921b1c2eb8503013e008405482ed0182293a03bc06f00ae06acab380771f663f247e386ed2dc6173442c88f917fa17bc7e780db885e1d5c3df881080ef036cb59807681b7059c7dd406fab0e01ba060c5250a6214bc52389b927f6296a055c62900560d8426b809e81531b1c010811905da291204fc5d70ae218a438782591bd218241b9837f04964dc4a0f80db2d2d01be02b806f1fdd01de2238fe680df080c7e54057807e1b1c13d958b2a6601bc16a9567067e0cec14b893b16525904173805702fe11fc03b809f1e723cfcacd8f4680ef3f147ee959b1fc9015e16a827b06760cfc20b831700ee380400280572b9a0c5204fccb9013e3f1c30b8fce813f0144a6488e510b602ac0cf8fed0dd61d5c33e406f9e8654cc7f0958b2ace06acac5806f013e02a47e48fe71f5a01440cf92cf05de122a054cfcb00a240dc472885b1f5e19d417780aa813f562c7f78fcb00a240dc4708f5b1fd223dc08e84dd0b9a5042037c31700ee09ec01f8095057a08243ce8a65067e0cec38583a30536105c832400b802a006c037800b013e3cf47998e6f01524fccab38f3907ce3cfa054ce6f1e6e3d0437687ce813f002c04f8e8106ca159c11993f31fbd027e00580a90242027c9f99567018200c42b3812a813f002c04f80a902420a4406e80312ace123c095d66b087d037636389ed1f220afc13082ed05260c3c5c940a99cf602a49f995671cfa3a0c2b38446815339ec73b82911d0a09743768ba2813f002c7a18e871f3a131423f87c31f79002e0e486c7013e02a479e8f331cde04840058f3901ba125ca3f92ad1e7e3d1c3df848f02563bfc79781bf033a28343a38ce6825739bc79e848f1baa374c796814906ae31644e296d70f490376054809f1e7a3ccc7378121006207247a0825f01ba18540958f2d05c23cfc7998e6f1e82097c79e86c71e8e1bac3ab87bf05664a3459a8d2c8257124c26f40dd9cde3cf4249825f0062000430a884711a2118c26d9604801712240058f3f09e6516447088f711fe129c8f384db2b023cba005c04f0062175c1498f350dfe0814423800b2b625aa463340a9813e07240548e811bee37e47cb804901ba04ac7ef84970a3651fc26092ad1f523f742e48fe505de0814aa7819f0d3246bc4298f6d05720a82095ce810062097c09581fb1fb904ae024829328fe3ea423f82ef0c3503767408f971bf23f1406e8fdd2a9e067c42a80e50ace5a8c7aa821102563ea2108d54f10ae23fc0cf87d31fca173ca0640dd8bae51fc23f9521108a5a8cad88f548153027c0e480dd01520484108849728fe4ab423a82190062087c77f848f2cd6153c162c19b1edd087e0e48149091e048402486c725fa271442287472452428436642199bc6146c10c42118152048404f821f057e00c4247966b0a9e08440cc819b142a3dba108c031024259ac97e8fe704223d5a15fc7611f31087e0908049052651fc23f821900624bf42a78847108a06640cd88d12452029c17787f11f5a285430a8f4d09ba118a10cc04904323e3a054c09f01ba07246de8dbf1cee087c741819f0b9a0afc24b851b255a39e474582ef040a4c8405483490572214c73982a191363bfcae887bb03060a841db80ca857f3a141198e851cee087c741819f03920afc1628e71058e0b862f795b0858f3a1474186c71d161bac3ab87bf0566516c59a87e11b710b1630a803926e6137473984630aee233c0ff9229260e39e215fce77043e3a0c0cf8dbf023a39c4460812b1cf1087e2eb82931cf20bbcad88e71017e03a6b548e7281bb037407480c10062159c09081c90d8e59ac97e854f1f8e21140cc819b2452236c5d08f6f245e4ddc2368a151f561b3c0a487d30586083c63f40e98242175ca3f847f01d200c497e854f108a066ca9096a91ed1037673e80dd043e3a0c2b39384843f1b1c2eb829328fe39e423f937710aa237ca0284ef2ba2571c34786a7043e13ea06ece7d1af20374742903711c2239447f885b057e3a0c0cf8a63287e3a2c17787d31cf10afe149806b1cf1027e7a18fe1013e0ad674387611fd10ace4e9874718fd07ee1199494818312c40608f92813f027c0fd827d892e51fa0fdcfe11d0e123c7ce803102424bf42a7884711a219d47cd827d08c5027ea3f847f013e3f82074cd791cee5ba47c9409f813e3e7206ec0dd1cfa124c7e440dd8912121c742409f9f963a1c0189521108a4bf2037c015003601bc06e84a5013e374c6ea8f371e6603a40a694b3255a18c431d8f4703161bbc2c68f34829b3cf4a3f8f3f0d8e3ce424092ad1e8e10bc37787bf1ace59046c440e99e86027e06e84a5029a51fc074809f2d3652cc956847520fa18c431d81fb03160accb71885310b2226c49794e90ade3ec2159cfed1f561bbc2c6418b812a062a0fdcfa105663e6204fc0dd029a03a417684a50d8e027c7e2922f10a6226c4608730813f51fc95684c10b92027c37782be813f027c17682b51f8e3f3c0cf842f06924e5c7b483a103f50afe7e78fed0902111a15ac2ed0d8e48bc42988551136237cb6e88c10f2d03a6252947f04563edc6f680211f72067c2e680e92d3652cc95684ef0c7607e43df85b1120a216c05482ef1f46062e35481ff0da24aaa074d47f1f723edc7d980e92709053606e8fbd031605347f0418b894a) (ReplayFast.packedGroup 6 0x3fc05f8121029a03a43b084dd1a2601c487085d7081902fe0cb81c9029202fc0b38e9b03364e047578853113619e422b416785da065c363811d02ce3b041718679061e3adc15d8c3282cf07240cd8173183208e460d40bf8392052475c8ea3033605cc08e80bf18323bec17781bf05263b9207fc0ff1dae3a7c75a82ed017d0536018804904b64b1a074d05d091e03a207fc0b720ee01dc038402d829a2c040c081c90d8e05240a5802d26c60274008814301fe2d243e2851e805b052c0c08285285a00440168b39028606641db8167077e0904773416784823b620a6cb01034600720a5c15705623a9a095c121023a3a7a08cc0432a66010c01d808f0d8e0d6c08c812b029653ac15c956d22be462499084090332067c8e495fb23c2127c1e4826b296218ec35a414baada457c8c482770f8e43c2095d56d2345046601d94188087535c02140ed806612445b540e98392066cb588ea3006617fc2a740db80662a22052d09700e35ac487140698b9a077a021c1c90d8e502c0219619052201a44f690391d2e413412d8121091e000412288471136114416793ad02922d12034c1c92c320a440478069206a3a5481386ed04ba1fa482786a905260b3c12c93ad0aee052427c81bf20963082034d619052201a4038825d160207240a48b4502420474746407180d20724b0c82911d22048412f861500e2052461881a302a101c6249825f275a0ae400088472076222c16789c1205501a60d190288087502cb0c806d00e227b40218f192356012412d803120c247cc429885511360394a748069231a046c16793ad2159010e36380db014a010c17680ed01d23baa076c2bb2642067c0cd8f1d01b23afa074c2cf275a3ab405f942d1d7d010e0218f2281b73be43b080152366199414991ba80e301b403880e901da04643f580db011e3ba416793ad1d5204ac7818f0529e904ae354829328c63c5c2bb96e324423af208cc0e91dea0f74248825f292a481c8d4819b0bae5aa486f40ed9db64534b65803309221712074d169235a3c6c06dc4910f8501c60d1807081b3175cb5440779dae00543b082ef229e0a4c8a4407185220544038807704ba556203bc07102a20a4430a80771df6097c00a8cff05de58f203bc61503920ae49d681491df61d2c12f8c3080e3454476f81212d964184249807080db0a4434884b301b22e6202bc11d07dd007685496b121e1005602482068017006c00a800b00ae01dc00e8f3d1cde01b406d8f4127e6559c79c803321123cfa06dce6f1e6e072479e812109260984000884d11f203a479f80db12763d1a074ce6f1e7a124c79b82610002211446d95c11e721b1c2b885d705263cd418782eb16922e4c1d2896680db01dcb49807705aa007479e86c71e8201b479f812b1e8e083c40c406d803a3d0402b8e6f1e7a01dc24782d50242175c0368f470a2a17443758a3880db175c0198dd51ba61ebca3694710d82292c26d86110cda05c42318f2d11aa2364431884f26d9007603b805700da00747408fb705da418442c88a901d2001433740e98dda0984196842f12763f9200ec05700da559c07493f3003a35e42b3811881d3015c036956701d204843b08fb92b7a3f9a074ce851cf63a0cb71885911f2036c49d8e8a81b7173437680da80db01dcb4980e900ee0b5402b86c70256083c0368fe51fbe56547ee406d85aa03b402488c10ec24c7c0368faa82570b542f787af0fa651c436086230d4e106c5838773075e5a2a076ce831d0a1b1c10785150c2e3a2a074c07705aa015c2b885d7052651fc4d9847f01da03a4b4984ae81db3a047d4804905de029c42a80e52d46090c7aa40e9862e15c44d9807f05260b540748049024200cc98f854f108a06640cd92290b82029c28285030fe249a49a28b6481d315c44d982431ce25ac4074407780ee3d0a06ec5d12b5901de02b80dd01da01dc15a8fe080ef51fc23f84971d0e3f84090814b009201dc9149061034e3eea076cfe101da015c095804900ee48a4aa78fe881db037413e812b0242123c076814b806619d42a740ed80ae037409580490bae15c4363807724522bac05381991bb60b9c1778a1f0b8214142818faf0bae15c44d982bd28fa0ef43c484210f5609bc91680ed151a0742095c0571d0d046608c93851f72071c92541199cf6111c741401d9af239f400e8fb281bb3f8402b80dd023239f43b08fc68233159c9c28fe881bb015c2b380c19af201dca908fca80ef211498f8e8680df3f3c8448fec80af015c03784a500ee3cdc06e80c10299037603b8f4281835a6c02c958280ef01bc03b80ab8c4219ba03bc06f015652cc31d803f0e8a5a6c252805703921b1c03b82ed28fe21a44d789530e2615cc18786b504b2024c6e080c081573f8403784a5029601da04fc5ef29cd01de02b8fbc80df015c01f81c90d8e01bc79e8dd51e6e3d047a1848d00ee5a6ca598059093218a423384f51e6a0bac52280aa80ef3d0479e848d1e7201dc79f87f911c6238449788ff0ce6479c79a83a11e5d01de2eb82931e6a19cc49380730f765aa45258f2f032a0d04796406f80ae00fc0e486c700de37e47db8fdf0dda01dc7ef8fc5035653d203bd69b2966016424c863101564d640498f6c80df015c01f81c90d8e01bc03b969b296618a4233809f06c2024c0108dc105da030650380a9833e)) (q (ReplayFast.packedGroup 6 0x51fc7838f291e3e18fc0d9842f033e50ac62496cf184d03e600a848d091e08447914015803a0844b5880f9002a3b043b0823b21ee21142eb952103e243a200ac0f9003a036c28882110292137401b811d011e01c40c0857727122d4c14482590e1a1aac00a85d729ae07c49b8812b09a6071200ac577051206040388511014205b4a6b812b0ec20052095ceed1e0e102476f40f9ad62084403880f91d821d8411d90f7108a15c491482892892436a07cc0db0a2208440a4811d00e206042bb828929ae04ac07c4015a31e0ba400a412b862e5354148943d16890076108807102563c4400e8287009208eca9d91888423036cb5882112ace036cb5896248423137401b83b926f605c410890f681b7036c0edd5671fad05a62eb937e81b70ad40508fd701b606fc0b481db1eae067c7ac86f31ea212647ac848d16fd076e01b84dd043a08440ed817309de13ccb4d8f68843b5ac47b741db8b9a21e47b940db81b605a69f18fe92dd63f2a06dc0db02d23d5cb75909e82d33f5c28880a100f3060c03c40db9fae3fa426e80370a220284108817100f23fbc3798fca80f31264b4d947b10d24d9c0b44071805a01e48df824b160201c2052c5d7136501c612a824f049601e42888239029202948d185d7098207c423f81db00e23a8c06d905c83b715c42eb89b3004209ac355822b0a220604a6b8abd041a4dc439d839309a6134431681f903b60f7c2e88c47186e31ac10e9150814b0954127824b00f20084052806d84d6060428881490ae2535c03685d7157a08349fb87b30e761db494985190b7e1b64257425580f2093c12a416d892e1f24859947b02da107c0b442559df61d848da424fac32092e7de8079a81601e210dc02d1e261d848f1407980f207660168ff4838b4b5c2a74079a81601e2095cf110ec2478203ccfd72ace01e415a40a98a5202a409541bd892e06cc1f0412b849603ee090938c81bb024c2bb817d142a57b49b281c5079256241c4894501e60f6c22f40799fae01e403f80a12a66559c06e81bf015203ec7cd83cc81f709ec34340dd812615dc0be8a152bda1d649b281c507920e244a240c18436285c08881bd01f60b4425e855e80f33f5c06084c52ace561c23f807903b23d5c9c28f5080f30304ab385112a66561c7f784c70b92131423f893b012615dc12c86ab00f2045cb4b94c10102192c09580dd1eae3d447af8051049d037601b84dd08c6235447b80dd0a723fb42798fce80f33fbc288826f04f60734801825519722a347ad811d00f109be7ad84dd006e04747cd846311aa23dc06e8ff6818303047ad81d9ad623dca060c511029201fc06082b48367125c2ac40c18306024c2bb82590d5609142eb8abd28fe26cc106847f26e2030428184d1092e519446383c307be0f5c94482a503660ce41378f9b18d6307c0ec8c4a849f1d5c10cc4f3043109062eb80930481092e74193851cf9091608e81211ce108e62888238848315942bb8093128a59fa11dc049263d08e608e81c71d45087e28887db023a3ac210cc46b11c223dc29d40bf8b92131a016c511014202fca6b802c84230474716420f8cda096204ac0950d52518a103c511227a03845699126817f028405f42038dde1b9a0fdc0910a2500e601c856c83c700e440641df80ca1f3a0e9c4490d850746070874c839f4e243e041cd807e1df20e3c0650bfd04662e78118835717cc2d241a7849e09e20bfc4b92b8905e61b9837a82cf15fca3a401f803e08ea0a9c46f001105362608008828b131c0044143898a0022095c61119710466377880e81ff144411981d281d33a2c27986ef028902fe288800a816f2af42718152812f066450a81d680ef55e410040678036002c02181c9005a019c05f80e9030215dc03b940b01fe50b404b80b720c20534429811b023102de05f940b01fe50b404b8ee9081202dc781819f092e51fc78b40978302424477a917b00920bbc04b40ff8aee060405f81c900ee3b6c05f940b229a418442a80e505da0724363814920f61edcb51847f285a0c3c956916d0dde3102074c067160202fc04780e9032e502c07f8ea92122418485788530cf2046644d94e9210d03fe08c80ff05da1b1c6e68dcf1d7a066c05c81732702509c4298f17113615c42eb8abd29d209642cd8ee90d624dc43d984cf08ed046677a90df017205cc689870109b62af48d440ff82360532074d0d520f63b6c05c8d1302e61c0426d9165032e2af205fc0e921d62c040c08f0b22b2052c0a6919d050a50b40089185017e2ce2074cf0b03364d4c4298b0110e248148514067808654cc03340bf833202da033c03b2ada4762016c01b0016072408c802d017e06042bb806700ef4eb40f681790bae0f7c5254067805a502c0e4814900ee019c090814d285a1d8400a82ef230203648be4097816e029c0cc87bd10a5019e016940b0392052403b81810d8e03fca16830f012e3a8405b8eaf03325184033409785da060408e8c1b01d206640e695fb167230e400883d3012d03a6a1682ed270202dc42b8eed14765aa41718c410b9203a461940ff83021b1c751811d285a3b94177830f183602dc0cf81cf02ce3bda05bc18126420efc15c83b729d600440a1407781fe02dc03b915081ff04ac3638ed7285a0c3c07f41678bae30fa07fc2ed169103a619281e2817f0464580802d2816) (q (ReplayFast.packedGroup 6 0x24cab38078812700840a080970152019401080150a22028407c819303da024c0de913d002a089c24786f7224d024e00a8093228103e604b80a900ca024c00a85110142052407c80ff037e04ac24b81b3024a0d5c57a412b8066005410341258a2201940a4848f092e038461240ff8066008400a8511014206040b6820681f300548a040a981260084047801501521a8c11f8dc31b8a3b3c12c86d1096e4aac31c817e815300845808093002a008404b80a909023b44a999477224902a60108b01012e00547688021002a4deca9983b928ee089c89d907102e21e4c8924097802a44ba049c021160200840a080150a2200840498493012e02a403281490ca2535c148815119ea03e413081d1186103e605081bf00ca052488b81c703ae30a2054c6270066446c13094d12219025ea0580208127194401080150a2201e4049848d01523b342578ec7255a5b7476a88e111ca1d5c47b885b0a6e137474e809724ad02a601080790772064c0b8937b002a089c11f832f0127050476880718772064ca3b4021805a00547c580151f02559c05480210d46005403882271f02144404981f10bde086a054c0151f02559c00a8f8700e202a473a848f00663e140eb80f929b63df207cc52b004102a600a8071044e01e4054816927c6024a06dc75719c902a603c80151f0e559c00a848d004201c403c8f8503ae0054ac381451efe172490b4093802a3e1411b8f7e80f30054004912e80e315dc04982590d4600867c4801580f20054010956701f100860108b0100e200540ec40718042036c01680151fb2561c10e4015802a051403880150bae0022038c07100f32c04010407181fe01e403880a881ff005400493f3002a05140508071037e01e400a86a32862008428880ff0a561eec121819511821af416f81432b460494421968f0b0605fc321862b06c6513c1fb945b079d03fe00a85ef001103ee3518239042e1a82062c0090d4654cc49d9587018a05143d18593073e08e4115406989b6344a010c021032e01a2010c071004200b407d8f5c80d300b4010801500d201c410883b9043e14440a480a1025603fa108c02d21565ac487940698a22005401080f900d204ae2b88211025501a6038802100d108463d785ef0b3608449d1424b8e725b62010c0150282008211fc6a3011e09641dc8587028908ee06c86bc84732c4434493ce80430054004956700f2005403880208457494442184f706664e3a10dc4972c91031635191330d421af2010c0090d4614ac3dd88c129f21af416f8143028a24ec02380c50d261a1437086e302fe0a940108a5f0dd1031649d80a1037e596456295a3024a03142c382590dd20082062c8430189049627b8124818b568c12c857302fe190c23891530c5600ac3a080c5070227f42784079802a0024ab3807881b303645884079802a002428880a100f20254a9986a329f20b7c00487bb0d7a568c588868912761f7a108c59b0e4a167a06cc7df02fe0dfc56f40958d4653e416f80090f761af446093e32d361264a59865f28024ab4321862b0e0e4f5c2848591271d01e6295801480e301e4580802d00e2084410f801500f2086c06c802d00e2084403c8015043e502c04a822b091e00b40c092f30f620e8411f422b805a3c84b758f08812b00b403882110a2201e400a8149043e086ca05818125e615dc04a96a90bde08ec24b947b04960284187802d1dfa3c841158239033e1dd4611423b805a08ec125c7b1091e08fe024802d2cd62abc8db953b232108ee7588ee11dfa3cac79284dd0de21d5c24681e28437060401685111e26086ca6680332ada153c00896a084234dec03c41d58aee024c12c866d03a901e60388079002a03e406c81d9805a3a243b08fea80f301c400a80f901b201c407c8511014201e410e40f9805a3f62038c663002901a601680691eb901b624c920e802b076458080f903b2065c00a851100e215c4036407180e214440ec8197077205240168015043e028407fc1bf01fe2d0a038c51101f2005410880f9013e07640cb8071062e028411d89fd0eea57ec59c83d30022497211dc071005a00540ec80f9032e0ee410f942d013e14440a48239862e0284187802d045630e421791ff0ec23caa115c02d05d23bbc3b09190843b00b47f596eb1f99076600a81d88423027c0c185770257175c14040fb805a5ac47ba4069805a03ec08e8f7500d23faa07fc19b033e43e207dc1731ee901b62eb820d0f6601b423b40f9805a00548f540dd8de23ca206dc1930771028e024812a802b028c06e80a101b6005405280f92ace02a207cc01501b6065428880f91d0e19d407f80fa81f3559c0de40dd81b6005403883170a2202840ca80a501ba14447b98fcb2dd649647f4885902d2083407c88f91fde1e447fb842f0ba21bc43bf881281bb00f4a59969b00b24f8c24c864501ba48da0e2c50703ce5a9206ec19506be51fc07740a58aee4cfc06e80a5048104ae12d953b29a503e62b885d9047d036e7eb80a396020052036cabd0f3e083200ec5d70ae22a2ca714015803a0054036848f1d5d01b607c80db003a00540478071062e3abc0248761047642d442285710bae48a4a908289213e422c0f882e900da12fc05140f9802a42a200ed61901b5005628882110292137408e80710142007400a847f091e120495680f90982) (ReplayFast.packedGroup 6 0x1eb47e9418d831a0182021c9e10c162784a4d87d88037010c00d418da9ae032a0c0c93b1fed032e00a80a1172e002c0c0406b8e2e1c1430e878080c30054065818d00c23e747cb9489052627b47c7819100d639da0c8c0152d323e5a035c0151f2e00b47cf8491290601ac7c940618196063400a80a1032245a4718802d0bba53cc55085711dbe41fc2f2910509fa455c24280608323023cb5a834703b10636065915f1f2a00548ac85d50819032e00a81d71f2a457c8ad9159032217b40c68abf1db22c0483c80cb2d52434a065c0b90e361eec17183b70b36032cad74191a2b600b48b08f9521fe07848a596e310a621c40f1819120f1078e87f93692106434a0f0c01522b238ac7ca82db05e6008c8b141d9802a0284033916a83af00540508b9700ce00b48b541cf89f606f42df41cb8e2615ec0de85c30b7d06f62bd878504b1068638b86b508c105a631981688327105c212882e830300b47f1416d9f6a0bb4830938125ce3aec10081d682d30bbc9ab937682b700b47ec8fb520c2492c73f8159a6fa3f0a0a0c15b02b20b9c911412dabe6580c123812c827b065420a87bb12c104ae3dd868a824b173c1284007831206bc2b8822507da273496f831106f202442b8820f2ae9000e130800700064902003c2eb0dda09841949241114e001c0e5403184b600c4072888d0442482a07fd045012b01d4a058fd080eb012c7e8809b1fa246748ed915900ea461404a964d1e150256a74889d111a0aec12d803104264e64377861123ba0b8ca3840758f8a3f42016c01500ea039c9f0802d160203fc0958075005a049404a8b01002a3e0c7408fdd1fbe00cc1198afc812b005403a80e72b0e0252092c01500ea00b40928b011f6d04ae00a807501ce4fcc04a40ff81fe01d400a8fe12c9600b204ac095024a01d400a8fc51f6e3f8403a8015025623047d4412b802a01d46fc802d04860b7c2048f96824b01d40168015160214ac7f040ff80ea0054073c00923b1029e1dd8cbc812b2c04016407580ea2e5c40b802d802a029c01680ff00121794016809501fe039c1aa80090d46005421b947f1eda3e0c23f931281ff03fc00a80a7814e3d540a0802c81ff00b400493e1014e025400a80a1005a1a8c330904b037e01940a4845d002a4f247c14095812a03fc016410f84964f4207fc01500ea3aa411f8f54812b0254092802c812b025401680c5aace002204ac0ff014e00b43518015012a11747404095814200b43518661037e005411f8f831f8a031404a40ff814e00b400a80a10d461984825925710a621c407f823f1d9616e475e40ff9fba3e0c9b48f6c81cf00242ee8144814f00b403ac0090bd20512030d56b2d4500b6016956700c100b6030802d00ea029c85a8015215e00cc85c849101ce5254a8f907281cf098412f909720fe0b4c7ad40a780ea018401693e1014e00cc00a913723e203fc8f940a780ca131424a965880eb018400a8075257242ba03ac061005a4f8401984c5002a11fc25091372d5a47c2030c02d2152018405391e51fae124400a807523b1029e8548fd7002a4764aa98065294201d67268e5100ea00548ec8e512626073c8784075814e44ba030c02d23c201848f28fd7092200cca0591a304c201d490382e903424624038d42d21e101867eb802d215200548ec940b234601848e4936f001a0124a6b941922be095c8c44061805a12148f0940b234600cc03090f10342481c12d94d722bd018601690a900c200548ec85ed1c9a39440384061a3c200548ec8e4d00660194897954f2d5a214ca508491090a21c48f293691fae43c407380612345039e032801501ce475c7248e47225a553cb56810f10a60d0c43885eb26d201c487740e7862e00541a8812b171e00349b7896b01ce44a2095d121239a043e08d819f2a9e4c6441c40ff89225ab2073c47f2d5901c633093b50d5a1aac4f0402d80e200b400a8f1b1e22032695c9658814f17840c685f9086d01c60389619002a5a647f040a38cc2060c2fc4071805a01b47eb91a323920144a6b915f00e215c41448409231101c68af8201225e468c854801523b200ec8f0819f261e214c42b8a3b10e24da487885772832043c8c491ed0b4e0784064883880db502c7eb402d805a01b400a94831e3501b60368499002a51547f0406d80da51da016c0711e2201649f1802d093a197c0518fd7007648da051c5a30a0213bc24e94b10cbe24b49be8059027a119407393e31fae42a48f0803b130e11149ec8085225e154417e91ed0b9e21e4b12407180f2520c03c8071002a3c6a038c01529063f84036807080f3535c7eb402d802a4762010c4f328b212244164015804200b407f8079215600540c28fd880f300b407f812b1e263f6428894cd023e012403c801525de06348d292f322c22b740518845231648a435482cf2ab6029c0098ffa825700b403c86f5002904969f0800881ff01e4010800881f3190c0bf40a98eae078a03cc0210a2201e400a8abf1aca0634a6a915f157e3c44a0587c5234655048c4406d80760ee403681f32801025e68f92751b3d024e38390b680f33f5c010d3e1002b00b400a80792262559c0108b0100f20054016913f0042144483a8037228a024c7698049091e1f6ca05911d15ba153c42281d7245215dca248397221d024e00a802d00f24514b26802080f3))))) (q (q (q (ReplayFast.packedGroup 6 0x479c7e982931f4e19cca7481e51faa3e542b18fda811337cc02a808d1f6a37d4029857703060e847d3867329d23f547ca82830c4200fc16f808906b2564c0b540b58072050402a94a51bea023406580750172014c03494b128be018c94984cf1f4e1d0c08685772d52294405a87352bed04360a08055294a3f640468fb51ea602440298f6b0682219445094e91f2a00fc566810c8073050402a81c9294a0234065807501723d4c08e8df31bea0244029806908fe00e47ca8239046a3dac050872907dd08d624f806b05be00fc2bb81832d521984353823508fa133c2028a5102d508d6314823516ce00aa11cc14100aa529401c8f950f760924254403988fe050402a94a501963f640468fb501723d4c03a805300d200e424f8fc300e22274a7480791f4d01c60a08055294a047403484db00a6218447383411ed615dcb5485c90a7213bc2798fd3036e3794afb841d00e100e623f8f53006e136c7ea84a90dda00e430a825d0c62118c23e88d7080a2244208808b1f4d02e60a08055017208e402a8053012200f41368069011a2c0427584e31bea3ed47ec94a525ba08ac7e9823f04863e541668fa729d20814095889d1fb6223491d8fd5066a4a3a11fc2df048508e602a82b9295237d412194a48197032c0a0c141281639fa0a0c1410096068c73f423780d6573c338862305f108ceaee8e388457024413540ff80be24aa009c01301fd08860098634843f004c796421d80263cc210dc013201d085e0098e98834b004c0d242158026410a109c013207508460099020841f004c802420980263cba103c0131e71080e0098e8e83e7004c7a241f180263d020f6c0131cdd078e0098f4683c3004c79b41d980263cf20ebc0131ba9073e0099010833f004c79a419b80263d0a0c8c0131e7d0636009905082eb004c82b416d80263cca0b4c013209d056e009905882b3004c829414180263a4a09ec0131ba501a602a80b900d103c602a808d04023e0203cc05511825292034c05501e2529438f80f100aa02347da80f100aa37cc6fa94a500d23e5403c813d278a16a425c857302e904f603c80f100aa52947ed80230f764d3203cc055294a560402a80f1011a08047c094a500d23e5403a81411fb60a6409e8f6b00aa023403a82011f023d4c03c8341023a218444281e482830a64a368fd32b023dac0ce9373027a3d4a034c05501e252947ec82eb011a08047c082bb29d2496c45281411fa651b4034414181e20aec10294e9113a223491d8fd5113e1e8402a94a51bea02341008f811be604ac7ed87af11de05047b59369032a3d4a0a0c0552b025292096cfdb02571bbc209406980d20cac7ed40f180aa03b6b2694a48197015405cc009294902867c080799ed605cc7a94071812215c412c93b70b8e176436e81bd0fb901a67da842f1fb5019e00981a3209101560098055209101860098f3a80ab004c0d18f3a80a349dc23140498c6e1d4a021caef0e8e366a01ac317009500b60e78258802b502c76240138026068c0218215002a028401a802d00ce47d2009c0cb002500d65cb80138086004c7eb8049005a3f6401a8fb5002a3f440ad8853113653a40284049805a3f6401a8fb51fa601240b68853113653a438f40499fa600b47ec80351f6a15dc0248f812dc6214c44d94e903fe3e9a024c0151fa217b4b544035809200d47c0959d02b901461498fa6809300547e88df51be6009a01ac0691fb6008c00a8fd10baa01847d386a900e201547b5819b00923f0c02887bb0256292c7a98171006a02e40a0406180aa3dac0cd80491f8601440168fd9002a3f44177943f10a601847e985d5025618947a9407180aa3dac0cd80491f8601440168fd905720b0ca9a8fa680d301547b5819b00923f0c02880151fa200b47ec8df30fa60bcc7d382b92a6901860168fd9002a3f446fa8df305b2009c7ed812504863d4a02ac1c9002a3f446fa8df30f76009cb5481832b0217541d484e525ba1982024c0151fa237d40168fd91be61eec0138fdb00923dac02a8f53025610c42e485991fa61a6473f4055805a3f6400a8fd1024a3f4c9be934d00d239fa024cdf51be600547e880271fb65aa42ea80228027068c016804323d6004c8c4804910a6226ca74842280930124788802d23d6004c93691888093004c01d8abf225e01248f0819f050a462401691eb0086085413b9320809300548ec803b00264624021937d23920a1420491a280270b2c03893ad215200548ec8e4d005a47ac728804301724974006801300763c44024912f0bda0b048d187c308fe528493f91e10e360edc30c86b1056d012678880b9002a47640b993130e0211fca50927f23c1010e030818d00f2012404d802d1fb200547e88b0b1412107410482c91bea37cc3dd9485025a01540358f6b1ea6278402180f1269a17242f58f811fa609447ed4049813600547e88df51be600b40508fa700923ed418787bb05be01ac07881590baa03b402180050d4e59ea0accf81005a3f6417780151fa202847e9819f2dc62df442c81bf125e15dc0c182032c863f6a078c5ed0c3103b600a8fd1005a3f6407686ed1cfe05a40ac404981363e9c00a8fd11bea00b46f982d505e63f6c07880491fa903c64a680f10045012604d8df305aa00547e882f31fb600b47ec82ef0dd605a47e185431cfe012492694bb2ac2) (ReplayFast.packedGroup 6 0x1e003800b0bca001c03340358ae201d41ff854d08ee165a00ec571005a072c0d0850b003a0e043ee4007800e04b40488225037a01e2003c5e7098e03f4003807b006a001a07ec00700fe0c5c1bc8122800f03f40034123825a06bcb77830d2b5503f62f381af025a03f450f87cb0ae204f44a7809128e656ac17a81b90882142c9f3871728da101a003c1af144204f4003818f0f66112c9ed959d2a1231449f383fd07ee0b744e540fd827a06bc2f3894f09fe03f49f3844081fb053409e84ff0a2205ac00385e70fca4b8c0d781c90b4203f40918691052212b4a108d1719aa343c68685d31212241c4a1887b249e0d9c1b581a4824705340b58899009503f60a6813d09fe14440b58007035e179c3f292e3039216842a687670aa21a44148942119aa30ac6878d0d01fa174c484890710d621ec09181a51a120d9c317831882db5b2c357416b8bce131a003c5fb000e05ac01ac03500fd05ae0b5813d28e64f9c0d785e7129e1102003c13d02d605b4003814d025a1f42003c12d000e4a4a0b6c16b027a51cc9f381af0bce253c384844082d704f40d785e7129e04b49d3805f00b605ac285946d0e261c5c02581a70d6a08aa0b5c14d28da012a0a6c31700fe4ee209ec1af0bce4eda096ca870bca0024025411d8b0645cc3624113a3fa068c7f6410d80e2085a076c1a3042d036e76081a31ce503663198d9c80e3068c0f640159d92131c06d8ec901b23b340388ed30406024400a94830bea12847638ed50e8e3b3cacd80438c9a1334ad4401581b23b340388ed31d9200543df810c802b3b2c06c8ecd1d9217240768ecf27e63b1c27982030e6e01c476985ef1daa010c37780151ce903b67658ec900e23b4c06c8ecd040603b476393dd12be0b9c0cc85af120224bc36a86eb021b24ec76a40ed89e6318c43a40db898a3b2206cd5671d9101c6768807112763b22038c0db01da080c1b4817f0c063b540a98ec50d4602446e28dc3254a149c2ba8ad5024e3b3c06c87331d860a44378828f04ba055403840ed8d460f1a06dc6a30456080a03cc7dd037601e2065c0910e8d0306acc80fb24a102e624a958c805f00bc10040a58346063204bcfe91d0e3fdc7fa8fcb025e3f82047c42502a901a63518369016205fc1cf806881174f1c3f18079884a02ca03bc47d0b6e131a038cd311a5a1f9c6974069a8461af2026c05f009901862ad805b03820c34059404d809a11f202cc08f0122002a017c08d00a9005e2488002801f045c265400b80c2003c0f98b970015003e030801700d2003cb2c401780b207840078207005e025c0c884f30a22018403481f1002e24ec9f081e3039a08743ab86f1085e36646b889fd0a1901660078207005e025c0c884f30a22018403481f1002e24ec13d81e3039a1d5c02c8d9915e63474335819b1b221a8c287405983ce14340899002805f01840ec84a30bd205340cd400f812e064404581e300c2005c00781ed2b1601dc10e85cf2d3613bc02c821f033621e43dc8208801f01a40f8807103b2124c02c821f023e022c0f18757012e06442e5802f002e04f40eb84dd0a7a23cc468846303361844351820b24564aac0078078812f559c0304075aa265524916405980d207c409e81d700c20164a41824103b201d49f0821d28fe03040f187570ba2025c1ff95132459025e03085d7160a0d1c0cd407583b201a40f881e10116078c0cd86f10eae0d1c3b78b2c80b3018403481f1002e064403a81ed2d22126402c821d014a4ab44d18209037e078c0ce838d03b2038c24680da80eb018403a948303b101d603a808b002e011403c408b9276018203cc51103c201a40f8826100ca064400b806103c61bc42e58757012e17c410e8121134e2d6c5d1877b250901a600b8069001607cc32c819a80d34ae40304017833601a400b800b0a5607ca00bc06900f201842f49699141e07b400b820702da2eb40f8406980d2022a05ac6ed15d1022e030808b03e24ae40cd808b03e2005c05a800b03e502d63518061040e0764240821d0cc20824ab38191037e17340ce84f329164dcc0f6821f094a00f40ca81c519c1022e10e81e102da018430a825d016a076400581f303361a8c33082090116559c0c8408b802e081c0b691e711f6222c460808b033d02d65cb806080d34f84030401780c201c400581f300d2125c95695010c7e51fc00b817f263a066a034c06903da01840f880b503c224ec0ef86f103c502d6038800b00f307cc03ac52b033501c6a41806080d3561c03040398282015407680cb0072050402a8053011a01a403c807126fa06dc2be8de5016a588c05c94a500ea4bdc086853f2d5215f42a985df080209c2086c57d036e1c4c2678ddd264e171a03ac57d036e014c1e1923f02de134c03a40b98aae15146ee40b580aa15f40db8579294901c67e980cb1fb201c47ca814100aa02347da8079007252942bb81830742590c0968fa680f301c4065803902820154046806909ce02d47ec8fb51f2a3dac7a98fd300f24da47d38877114253a205ac14100aa00e4a5280690122175411585710b2a1a944d980899be6278203ad37d0a7d01c60a080551bea0cc401c80690122529427084e500d60be201cc1412c32050402a808d019601d405c81c91ea63ed47ec811d294a00e405a8fc3090201c44948885113a23f40448f6b0142)) (q (ReplayFast.packedGroup 6 0x3dd47c58fcd1a363f8a036d265067a02cc02d8ccc804f502c013405786ea4cba013cfd70016068c01380070012008c7ed84532d12022c3e680590fc61e1430f402780b2002c02a831703463dac6fa800900fe023400a8f8100ae3f6c013822b0f5e51b42ca86a5272a19b44f081711ea6052c04a9687091e18441f7402780da0c5c0d180571fb637d403f802680db002c0d18f8100aa3dac7e9819d0012033202bc02300b21f9400481a300ae01b427f85710baa00b2036c00b00da066400481a31f0201547b580cd9bea02549b9873d1ea501b600580090346257c02bc0cd0015015602b806d00aa502c0ae8fd6815b0a2c18380ad100a1ff46b840ad860e35cc4058db680db02b402b806c815b047c06f80d500aa015c3d780ad05b21cf422481830eee0ff40e9853528f20c62093c95f0015047e0058057096a1e0a06fc00b0352114c0bb85f303f90356a0580d500ae3f5a06ac31700fe0bcc22c86b90cc102b6005823301aa100c72a4057972e015a03ac00b02f2531417f80b32a8e192c38886ab2af9015e49d831700fe015c03a800b05fe04ac0bc822d023e08c41c5407580165314b624057a7c2002c02c80750256015c046814912ce053c1d6833d067e198450a95ed015a0abc1ef80df08bd01d60058127023e01543f0812b00ae04b409995b92816131426393f308fe54c403a413d809e13cc10c8c650fde31a203ac00b011a0054019813d00ea3e2c89387bf09e62fea03ac1211f9601d47fa413da27a47448fd812116c21bfc5ad88450d92593a099c05728163f82096c05728163fda095c00b00b606c405741278016049c4af808d095e1312093c00b0362002c262866100aa015c0bc808d095e039c935923881cf002c33096591bd2576a02bc00b023e05e40468153098a039c02b8b970cc25744ac0933f0d4a37a40fa96592bd211f202bc00b0b02015a03ac4f300e9048e329866718f5047e00582fb036a02ca073c00b257201549f98737098a054c0468015023e4ffc05781b101ce0ddc3a7814f05ae574434996671bf237c46f08dfd1c123834279812100e9039e005811f015e06c40bc80e7062e01fa08fc4c50016006416c95d10d260cec2bb80ad07a9039e1c582750265004e0738012821b2dcc90140fdaa66005205acf791f163e1c05a8f7e81932d6c5a783271689029e7be82611f0d0296090811f1e91019e090854080ab002c9a58ab902c6002c0c1829e80370e7c35e400b8016006a01bc4990029002e580800a8037006c033821127c2015200dc067041e072407e8055006e032409380150292046c09180a7021a002c0d1801b014a502c109908916b608543778497255a056a091c127002a046c06481c9029203f4091812b037e412c10d81731832065c005412b8cc21a8c0b44123824e005406481c9029203f402a800b024604ac04f800b0346046c5ad815b0016068c01b80550de205640c69089042a125c0d983568257502c0d182128247002c0d18122824f032407e810d00ce002c9bd8123831a589c0e7410d80ce05a2064c10d00aa0324a418054821b5a6402a40fdaace0152076c12103c903a62e5879a81bb31cc32d8c7681b70344207815481971c5c38284ec814f002c0d18174812356ec134926480f717bc6c740758f7e31a2038c7032d55005600a80751d0d01ae1c183ce80af1a9c06e40158246005401c893b00ae01ac16a810c80d701d474580fd00ea39dc0388123002a00e402b84c70bae03b4065806b00ea113428a8e891d023a0c3df931b1d0901ae0918015172e00e202bc07b00ea048c00a80390122036474280571d1636f46df805901d2043405387bb29f201ac11b81270d4e14cc28a8e8102921d5c1228c7c80af03f403a8e7700ea048c00a80390bde132423f8dbd0f5e048c00a80390bde324c093859b02e201d400580dd013e19bc03581950d4e036c30885331ce2015c7404123a7c20502086c0fd00ea39da07ec141021a03f4ae380d8821b01d40f686a501fa03640bc810d27e6193c95c84c70bae1cdc49d80cb27c20054262847f0b921aa403a8dbf044239e47408e7d1d163a0c3df84f31b36365c2d588fb11fa226c4738d930572090c738824509ba14e2086c00901da043207ec14100ea01c40768e8901fa01ec03a8e850fd6230473c40fd81fa01c40a084c70bae24ec07696c10bd201d4ae88b311d0a3a0c74586171d0103f6038814101da01d411040ed82a60242053c0a7098d03a60748f270dda3caa053c5d7014d03a637786f11e49029e04880d9014e3c9c795807b059a0b7c77887eb1dc5029e048807b00ea0b3416f8e8900ea3a0c73c812b1ced02465cb80c527c202440388369002a1a8ca1880d900ea3a046de8e830b9a17bc9569599096e0d3c39184af2bd22b1406d80a7033a335c1f28c5f18ae34646178ad50a461ccc690409180e203643b7836901221a8c03a8143028a12bcaf4828f0f7219741cf85750fbe27f40688e8a81b34fcc95c80d881bb024412c40d980f601d40388e811cfa36f4293956712763a24065873701d23a0a054c7bf01b101ee73d807580ea502c0d18efa80eb068ca6b8edf03463c4403a93e11da101d60d18f11098a2c040768b971e2224ec79481c908fe3abc78d814903a21374ab38f1f00ea3c8c24b8f070e6e13cc5aa407581ba02a2033c1a30015) (q (ReplayFast.packedGroup 6 0x1040118127006a012c0048005045a075401481cf009a1e341f282210b6e140c336878b25b900a60258029000a08b435481ff0da24c040dc40358046012c00480290936035c1d08048804706147eb8007004600d2020c1ed008237ca01ac1851be606140c48029000a08b448a8fda805f01641fb4029800a00a45808fc2805300a401c8065000a08b4025806d005e05f497481d4805f002402f81c9043611f4031804c805300a458080051f8500a658080291f022c04273804b001210c40c489e702b900a658080f100d90016002801f825a004e0d1804a801f1bb407f40058096068c007804b00c2001401c9245108a22e442688f9108e226c00480331bea37cc7ec89f129d23f547d382931fa6422400984e709063f6c01a8119180a3daa002c04b003e003c025800900c200e401986071fb227c400280291fa6422400984e70f5100a66f98df500ea012a00fc1a31f29003e0c480eb0096003c03589e6801f03ac0c4800f008a00bc00a800708ca012c01980510026139c2f68137153615ac0e193b30052082c00f85690c8d03ae0c2800f1fae00244db823080a300240178015000e008c0f991ef13e247a2007c02f002a06240c2804b030e004c11b945911ba2394468884f01d6014426d800f01e50146232804b001200bc00a803300a237cc7ca82310c2a06ac7ea40eb809611940c38013030a00bc255800703120d1411a953901d608cc2f981ab29fe146211bc0071fa508d602581870312279c00981850467012c0048231805e00540038fd31fb204bc7ed406b89ce004a030c04b004f068c7c0400b804e0184005404d804e0134005405980b201aa03cc079001508b6119800a811f0164047422b804e156c00540b98172002a08ec0590239036601380d8803b016400e40698016016403441cb80b2072a0dec0590379089e39b800a826304c40054225a726002a110c05904d507ee0fd800a843f009c133406380c6002a10ec059004e0e4210dc6370015071e01381c6843301643a34217851e002a10ac65d0015084e293800a84231c8c005415580b20552094c12900150456013811483ef009c0fb420f804e4bda105c0592549082601389fc840f009c48f420394de002a100c059073d07f602c83988207016408141f986d2002a0fac05928c507ce01381f8820f041c00541f1ab1a002a0f6d4b50015079eadd800a83cb0c0c00541e38c82002a0f0c39d0015077e02c84e883b3517c00540d7804e035c005404b8016009c02541d7abba002a0e9d60d001507460139622839f009cab1800a839b57a400541c59396002a0dfd3dd001506ee9f2800a8373016495541b7a55e002a058c0b1001506d655c800a80bb017400541b3804e3ef20d8c027212d06be0139196835b009c8dd41a9804e46b20d3c0272369069602c82588343009c84a419f804e41a20cdc027212106460139092831b009c84c4179804e0c320bbc0271ecd05d6182800a82df009c22a416d804e0b920b5c027211905a6013829482c7009c146405380a6002a0adc02705210566013915082a7009c83b402b80b200aa059c0b3001502be057800a829b4994005414b835a002a0a1c0271f7105060138fbe827f009c7a74133804e3eca096c0271f6904960138f7c8247009c7db411f804e3eea02fc05f001503fe13093cb2b81029e01380a68087010c00540df804e5b2c0b691ba8123002c02c809080b7002c013838500b6156a06ec00b00ba152a06ac02706e60dfc22a40a580b2002c09f808f0165025e04b8c7918fa195463a409782460372033c0a500ce3e0a04ac7510e9e32e40688e66811b3f7c0d191f28117016416f823680eb002c115866d283501b6259805580160164a2f958d27ba257c1f287ec805b01642eb857100590126024800a806b1efc2e7963a804f002c013803505fe02cc03a94c5011a13142639567127601b4b2c4035a8160254288802700aa24ec7fb808b0efe025c00385d728fe00d4a5b8f88812f002c02a802712763fdc7fa808b1fde1bac04a8511011a3fa404b87bf0b9603fa045c00b004e24ec02a80950a220234ab393f3012d015601395670016009c26284c7012a14440bc8055011a17c404584af0037002c02f895f0cba006c0888b1e8117002c01384c70be2025402a93f30116110c7e38f691efe589c39e8f508117002c04a8511004e4fcc49d84c70be2172402a808d002a013c06a94590116239442780df263e089a06fd45911c223fc27995fd025e3e3206ac027012a131c2f880551bfa3dbc7c280df02e6035206fc00b011a005401384c70be23e1409080551ede37f4262847f2ba21cf430883ef1ead035639e8f56812b009c04a80d5098e037c2f48fdc81bf559c01340d5804e068c04a9567172e47c204ad40b004e015406a80df1fc23f2cb46809481bf002c06a85a1004e05e402a84c7098a037c7e2805f27e6257c00d847d02224f8432e401b80b25b346f4801a81bf2e5c01340d5804e03545cb8fe281ab035401380552572131c7f08f6d1bf224ec2f88fe51f06049439e8f5481ab009c06a8b971fbd0356005808d08ca009c2dd802701aa2e5c7f240d5801602341398014819b32e47f9407580164f9418b807f0c26001c26385fb00e902560058637025101b6036868d2a8d01b6005805500d9022e7c58fe30b9a002c02a808d002a) (ReplayFast.packedGroup 6 0x37c1d88b0127c203845a9401b88e6006a011c05301b6024200dcfd7003603d495c80591fae006c07a85e9019600cc0d98faf00463fbc7fa80970dda024c4268fcb125e539405c405980b23f5c00d80f50bd2032c1038117023657cc7ad405980b23f5a00dcfd7003601669f086fc803706cc2888fd7040e0ae40ed8fe900b23fdc00d807100aa3fbc28a877f044e3f2c37884f31b31006e28880591fee076c7f48e0503923f5c1038033024242247e5805f01463dcc00d80e916b61bc49f98fee814714440ed8fe91fae00cc8448fcb0242123c02c8ff7040e0674b1388391eb62214022835f032a039407780a903b2125c7f7405983b63fa47eb820705721ecc04f8f732c4e3d6c1af819507fa0fec21e80588047076c7f48fd71c0a380c0d992b90bd2028c7f78f7301621bf4065803300463fdc95681eb092a3d6c7e59369244e021a065c0bd098502c60dd80b10261008e103819d085e07747ad95f3022e025c4438838803b08842eb81cb003a1ad43d98023019648b2084c109076a1544075410586ea042c08281fd00da088c10e4115825602c41c5411180723e02087c3ad01d5035e1b9837102f101c601f80d7016a01c207fc053029903d67e884c71fa2175c2f780a501ea3f940918df71fc207e4109876f0b0a0234378830a81eb3f442f78fe50bae3f747f187bf02461bbc10c8c10802b014c01e80af029a01c4205801481e3017c2eb80af037e57fc08e849703b1015601b805480cb01940a340eb80ca053a023c065008d03a6032814881cf01940b440df80ca058a03ac06502b5005603a801480e301c400a406d80da005206dc1390029036613f80148103020400a40d78506005205ec4a3002901f603e8014816b129400a403b8076005201ec03d002900fe01f801480a7014c00a406980d20512020c0b5008102ee3f280da803b175c00e40b783be071200bc0170025000e0018012803302f400c406180c20862054c8490025028605b80048137052c21d40979592004a049c051294d021e02892428047008c002407b80f60012042c0050141020eb25800480f310e40094077800a055a03ac053010901c6029808680db014c041406baa660362031c0051ea501461308012809b017c23e4035875605ba014c071239e13b200dc045066d004e00d803500260144020805f003e079c0df812700ca559c49d93f3098e07cc014847d04a655a49f780e704021c1410a876d0412036a014c11107ca21a428481c103ea4fd48e7401b806a004c020805f003e06fc09393f3098a131c014801b023a5602014c4c727e606fc093805f0b6e1acc0364013808200a402f801f2a02004c028812708fa0f940fc81ad00ca01ac08885090126056c65c801f0082017ca80805100d6049c009847d02221424383893b0ed9004e0148041044a06fc0eb807f0c861b6c03a804d02da06e403a802900820894026816d028a007c058805f002606fc36f864300ca5404028806b03ce049c31586bb0b061d04399806300ee113c1f480f3008e1ee40fd4077905603440f94063803e17ec0f78062809b01d4171804100be007ca808029009a00a400f80411602017ca80806500a200d40e3814902a201940ad80df186101d602081bf0db6007c02f9501005201dc03a84c7013a161c0fa4077821e1afa03ac0410052017c00f9501044a081c0a8806502b606b40ac80df045d014600f94830081013608a81588053010400f948300a2007c026804127e6015402f81bf024e175c9f0811d0052560400dd3f3024e1e3400d4029803e013402093f327c21a8c3dc8028809b0134020801f092e131400f404d8082007ca41804d0162010402f801f03ce06fc093806500fe01ac03a84b90db6131c23e959f022221a4930850913ae01dc022835d24f203d40f48161266a317a03bc06500f2052403b40798be2007a03bc041024e007c02f847d022201ac284870703ce02c403f959f00ae071cafa893b0eda025c08f4075803e131c2f8804d008207d42bb8029803e0104263806b00be079c0938057127608040f9816f005101ae035806d824e16cc0fa406b837e049c02f86db00ed018e06d81f2809b013452b81b2809b010400f80d7092a049c02683e503ea473c52884c68033006405d821480c306f403c4051898e007a020c041003e2c04028956702850146020801f1602018c0a080612572048c02881f3025e04ca031c0411602018403f821303650106020816b00c6066c00f848500ca24ec0f993e12ace067c0e381490322029411385cf0279018e00f804100d607cc03192b90341018e020813f02d601b40c681b100ca018a036c6eb15d206c404d815280d7151c00f4063803e01fc10996588083010400f9567034e068c0a14041808204cc0d181ae80c30194b2c801e80a324ec00f4041ad2a007c02881f30bf601440f980410246010400f893d009e1214092811f25f24d6c423814110e24da40d9866302ed014602887e50082168400f8061024604942e785e9014a018c08f804301520502030c05100ca007c2d680610082007c2fb8063828a06ca030c04102820104139811e80a3014495c801e80a301040914049890a13740744041803e0194b4a9659003e4ae40d181a8806b4f8400f402981c6036a011c1950f660832009c1a503f21aa41154005800a008c0098fc28047)))) (q (q (ReplayFast.packedGroup 6 0x1984156802700221b5a013c00900a6074c00580ff0cc20ab426295ed0aee2314155812b000e175c0f385ef00e200ac061802700da27d400b8308804f59c4b5396630f4e02ea00ac00727e60152005c00b001217bc07f85d7000e001400a8661054e4f0c7fb401f807e012200ac11300a6079c05782152d6e015c1c4810b002a47dc87d96272175005607f807100a6005401e81e5016a0874036400b801217bc0029147001203f40048053015e17bc0e980610bae001c00582010cc2085402b82090e55002e07f82a70016001401d8f888017001492e8f88801300140254007800a17a40254005800a2e5c002893b000a131c00284c5001200142eb8113000e068c07a88c10f76002c029806b01fe01540f380391fe613347e782271ff2083c11e400b8bae4f847c681f301ea0484019806f00be125c0df80f1024e079c1e080572d6e00c402780c8800f001400481a327c23e3407a88c10016007c023803300de001c24b8b290059001e00293e103460024460801f008e3e3407a800b006601bc9758e0d0f7607c40ec80270c761a0c08480ab03c6001c35e404780d603fc06b80e2805b0484026401f800a01c4109876e801700143dd80c5245a020c131802c80130014263805d00b2002400293e10346003c02380f502421f9446085d7003e002c026c9f50026032402d804c80bb01643f2800527c20ebc0184059800a4f840d18009001e011c07a85d102421f943dd80590412043c02e8c7118da1fec637405d8fca175c0528b6116ba1f9c5af4059808e1f9400287bb015a03442eb801f0431011e5cb8004807303ec9de4007800e011a013d6e52cca038a00fc7e5000a01c43dd82130ede01e2005c4c5000900263f2800527c223043dd806b01fe559c26384c50bd200dc033806901aa087a003c00500e219b4a27400583462304004800b000e007c0028fdb1fb2018c7c081111f4e1bbc175811b178a2d6c06b81d100c9001e003800b03460572005c0090f76002c01380070e3a063c9ed847b1afa17cc0d593fb0aea20bc04d87e2804f068c7c0800b1182009c00f80390012001402c807701d201745ad82df064a2d1a013c01f0072009c00580090f765aec2f5807f10660b7c35c8767044201d4ad187e303260c72013c00b0012068c460866f004e01746f9845880bb007c01c800500b201dc07480c916b60c845a480d7048e037a005c44b03463e0421e844b001223043dd807b0bd65aa403f83e91496016c005805d042901fe0d185eb0f76324caf086c126561a9c352808880f7112c0d18039087a1f94004801f000a23043dd807701d22d7c5ad86fb12ae25444a18a2700fe5aa40428b4107d22d1c18d832300f501fe413881f16ba2d849fc883f00f72d141078b4880f302ec0688427084a08643eb81c50d4608ec0fc4067898a02940e680d1029a1dbc07196e50d52035a027c24701cd01361da80ea8083038caa495130782015a01ac19910723fda018c20302dd005e1018034801f559c0098f85002e3dfc242804f00623e24007804d01ea4b3c472884f0156482c7bc400f9f163dfc0098f87008201e40078f7b0c221aa4164967a809b3e2c7c284a1127a08642ae8f8c80633e2400b8f7f009e1214ab38f85006601c40338f7b009a03d4967821311ca00c47c340678d46013c00981b702ea3de4371920b0c6259da026c04d25723e1a026d567002e3dfc01980710ca201440268087108e222c03389c104223de2033c2b9018101360fc9567002e3dfc242803302fe18c423688e50063213c0434017aace004c9f980a71f0e12447c480170d46085c0188495025250dca4081551f1a15249c786f1063e0d4c68a4031aace01347bd93f31f0e3e2400b81f90d4637840388031251e03e40dc40319f1207e42b985750d4612446f0803300261844a4d8f79057608148cd80311122227414e884d11ae0b9c04b8463016e019c26d807a802f01347bd8f8b002e125400993f31f0e1bb47c48de100e21fac7bc808b01d2019c5ad4017809a3dec0098f8b05d64fcc7c386ed2ace3e2424880a7297207c431887eb002e1b4c7bc82b9125224c407288f511561fcc04b867f065a019c3aa8429286e08647c687bb0bd204ea026cde100e23e24026849703e218ec0c5404daace3e147c3849100fe3e2c0268495286e0864a5f8f8c809b01fc7c4805f015e07fc1f2804d0c52024459184c70b0a2a5a048c2cd2a8901fe3938f8880e3131c9f0837d0bae01c4029933f042901c61b7837927c217bc0b78709172e1dc42eb807f06fa0d141a580eb00e2388c72c842f0176164c2c78091019e3862038cb9727c217bc1bc85d70e2a1f7c1b7816f0e121dc403881351c5101c65cb93e10bde0de42eb87150fbe00cc1b7837d01d605bc384877120fa01fc09081350226422471f81d9092e01c4064409181e603dc075803c80e3037407340218042012a02cc039039200140748077169d012606c806c8043008401d8b8e80432e5c0098b0129ae008412d96cb20fe45a49f9893b22ae45dc024956722e100860108b0127c203a40708b448043535c06e807501be0dd41bb836f0042136c9f98197157a0264113800d04564f8410a86610782059cb174021a9ae037406f83ab076601d49f98b0100b224ec9f0956701c2131c05285c90b1e03448fb91d30042044a02cd4d701ba) (ReplayFast.packedGroup 5 0x843d9800700260fac5a7802516a2008c5ae86950191009613280088047002c0028b5b1012451a010c7b30016544c5ae83eb169e00848a1880916b500860038051168a01d41148b590cce2d6a00bc003000200245af820d00422d2c49d800b000e02945b08023002e2d3a011c72d071d0086004820d16be000c000801f014a4bac5b08b5d0fce1de4390879507c6256c5a788b3073610d2001c0010572001c00980090016007c0108b570bae02945b08017169e10bc215842d004a2d7c3bc802307b24bac5a68b5d0e4214743ca895712a2250c45e875b0eba569424980028047007c004802116ae175c0528b61004a2d7c3bc80070026002c0008017169e10b42178b41169604040698b530b06008c0d24025800e004c00580090002007c0108b570bae02945b08017169e10bc5a0800507e2163c5a580f316a6034c85d4023803e00240108b570bae02945b08b5f0ef2001c009800b0002005c5a7842d085610bc0028b4b07ee1cb408082a90a3a031c3638028802f004c00b8031075e0f8c1f58b4516ba2d2c5af805104b62aaa010c0bf0011007e49d80088003001c0058009013a00440008b46802303d4090800e8003001c009800106462d6a000c0050036002404e80070026002c37e80f5091e00044258a3b00223dcc0da809f29c200d47f44011800e00145a0801300e205cc7ad80a11fd2067441c8180800f001c005c00527c2012a003c0050016008408880fd000e041c02981e7015e03fc038800500161314ab384c7127602f401b807d0102089cb5b808f166a07dc3309569002208ac355801f004a009caeb80230b1e4a2404a402792762cd409a80050042598c2bb80710306009c0b38b74804f001494480cc803f1b2c081802b2cc60e9c0b2815f01861e9c1fb4011849a1b2cb4b400780a6079c05780ff000a002c01084c7000e175c2f78055044e0044107804300da007c01f816c8023131c07f85d70bde023c003805500a602bc002800b00360084008866116221b8410a80572bb2082407181fd026a00fc086816d17650046263800700aa175c11385ef00a602bc07f800500160084ab4801f02da004401f81050429007e002801b176e2d1c5da8bb100822ee432d85230119004625c84c701fe175c2f7808f000e014c0f38071000a002c010816d0306007cb2b8031022a04d4736400b8022002c26340118022044200ac14d042a0a9c110401180764d8c92e805301fe02bc15382a3044207f410a400b801217bc2eb80530022085410480af00ae005400584c500a602bc0858389000e175c11381e70bde01c405a80e3017608042c2858f0d6213643d3401181fe)) (q (ReplayFast.packedGroup 3 0x60088001000e002c004810701d60ec41d3837101d2043c03883f307fa00540508e4f00320854b5b800d016649e41568002802b001c009800500362b8c5d540118002001c0058009020e03ac1d3837106ee043c0748b01000a00440b68671008a005400b8abd003203da00bc07109d629cc0d286610b1200ba00ac0070016002408380eb07620dc41b9837701d200140bc81cf04560784059801d2d6e1984302817a80230004003800b0012041c07583a706e2043c07480710142393c00a96b7003200340599279054e459c001c589034900060008007001600140708001000e00240058b010021000600b80030002) (q (ReplayFast.packedGroup 1 0x6540c181970006002c0b88005001a03b40048882801b00040cb801f000a3fda005c013000d00260398f5b06823dca001c00b000e00040048197001d) (ReplayFast.packedGroup 0 0x140258b970002065c07a80070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33793 : (runProg 6 (evenMask 217) (s33793,get4 s33793 0) p33793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h94 h98 h103 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u38 (R u37 (R u34 Z1906 34) 37) 38)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u6 := (R u38 (R u37 (R u34 Z1912 34) 37) 38)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33793 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3278,Z7046,(R u1 Z3 1)⟩,⟨(R Z829 u72 72),Z4186,(R Z7849 u54 54),(R Z829 u72 72)⟩,⟨(R u27 Z1554 27),(R (R Z4887 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),(R Z6088 u6 6),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z187,Z3469,Z7213,Z187⟩,⟨Z1030,Z4468,Z1030,Z1030⟩,⟨(R u34 Z1820 34),Z5065,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2673,(R Z6724 u6 6),Z2673,Z2673⟩⟩,⟨⟨(R u27 Z531 27),Z3755,Z7404,(R u27 Z531 27)⟩,⟨Z1186,(R Z4658 u120 120),Z1186,Z1186⟩,⟨Z2205,Z5322,Z2205,Z2205⟩,⟨(R u121 Z2930 121),(R Z6848 u40 40),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z3996 u8 8) u72 72),(R Z7575 u54 54),(R u110 Z706 110)⟩,⟨(R u91 Z1388 91),(R (R Z4775 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2322 101),(R Z5775 u120 120),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3136 121),(R (R Z6938 u6 6) u40 40),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3302,(R Z7079 u54 54),(R u65 Z29 65)⟩,⟨Z906,Z4250,Z906,Z906⟩,⟨(R u91 Z1592 91),Z4921,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2580,(R Z6320 u40 40),Z2580,Z2580⟩⟩,⟨⟨Z300,Z3524,Z7263,Z300⟩,⟨(R (R Z1068 u5 5) u53 53),Z4530,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1861,Z5129,Z1861,Z1861⟩,⟨(R Z2699 u120 120),Z6751,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z583,Z3799,(R Z7453 u40 40),Z583⟩,⟨Z1210,(R Z4696 u120 120),Z1210,Z1210⟩,⟨Z2232,Z5400,Z2232,Z2232⟩,⟨(R u57 Z2947 57),Z6876,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z739,(R (R Z4028 u8 8) u72 72),(R Z7663 u40 40),Z739⟩,⟨(R u27 Z1404 27),(R (R Z4793 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2382,(R Z5848 u120 120),Z2382,Z2382⟩,⟨(R u94 Z3188 94),(R Z6958 u6 6),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3339,Z7141,(R u65 Z66 65)⟩,⟨(R u27 Z945 27),Z4362,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1642,(R Z4975 u120 120),Z1642,Z1642⟩,⟨Z2630,(R Z6602 u40 40),Z2630,Z2630⟩⟩,⟨⟨(R u65 Z443 65),Z3593,Z7295,(R u65 Z443 65)⟩,⟨Z1124,(R Z4574 u120 120),Z1124,Z1124⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),Z5177,(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z6776 u54 54),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z609,Z3859,(R Z7483 u54 54),Z609⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4733 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2251,Z5470,Z2251,Z2251⟩,⟨(R u121 Z2981 121),(R Z6897 u6 6),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z773,Z4078,(R Z7686 u54 54),Z773⟩,⟨(R u94 Z1475 94),(R (R Z4815 u8 8) u72 72),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2430 u103 103),Z5963,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3220,(R Z6981 u6 6),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3415,Z7184,(R u65 Z129 65)⟩,⟨Z1008,Z4428,Z1008,Z1008⟩,⟨(R u34 Z1726 34),Z5029,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2655,Z6688,Z2655,Z2655⟩⟩,⟨⟨Z496,Z3647,Z7338,Z496⟩,⟨Z1140,Z4616,Z1140,Z1140⟩,⟨(R u110 Z2144 110),Z5269,(R u110 Z2144 110),(R u110 Z2144 110)⟩,⟨(R (R Z2853 u103 103) u120 120),Z6804,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z647,Z3882,(R Z7544 u40 40),Z647⟩,⟨(R u94 Z1351 94),(R (R Z4750 u8 8) u72 72),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2267,Z5548,Z2267,Z2267⟩,⟨Z3077,(R Z6917 u6 6),Z3077,Z3077⟩⟩,⟨⟨(R Z801 u8 8),Z4122,(R (R Z7809 u40 40) u54 54),(R Z801 u8 8)⟩,⟨(R u94 Z1536 94),(R (R Z4861 u8 8) u72 72),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2468,(R Z6044 u6 6),Z2468,Z2468⟩,⟨Z3262,(R (R Z7019 u6 6) u54 54),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3282,Z7053,(R u1 Z15 1)⟩,⟨(R u65 Z862 65),Z4202,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u27 Z1564 27),(R (R Z4892 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2525 121),(R Z6096 u6 6),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z191,Z3488,Z7223,Z191⟩,⟨Z1034,Z4482,Z1034,Z1034⟩,⟨Z1827,Z5072,Z1827,Z1827⟩,⟨Z2681,(R Z6729 u6 6),Z2681,Z2681⟩⟩,⟨⟨(R u91 Z548 91),Z3760,(R Z7415 u40 40),(R u91 Z548 91)⟩,⟨Z1194,Z4668,Z1194,Z1194⟩,⟨Z2219,Z5342,Z2219,Z2219⟩,⟨(R u121 Z2934 121),Z6854,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u110 Z710 110),(R (R Z4004 u8 8) u72 72),(R (R Z7609 u40 40) u54 54),(R u110 Z710 110)⟩,⟨(R u91 Z1392 91),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 Z2361 110),(R Z5785 u120 120),(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨(R u121 Z3144 121),(R (R Z6943 u6 6) u54 54),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3311 u120 120),(R Z7092 u54 54),(R u65 Z33 65)⟩,⟨Z922,Z4292,Z922,Z922⟩,⟨Z1606,Z4931,Z1606,Z1606⟩,⟨(R Z2590 u98 98),Z6346,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3550,(R (R Z7269 u40 40) u54 54),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1077,(R Z4540 u120 120),Z1077,Z1077⟩,⟨(R Z1865 u98 98),Z5136,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u101 Z2736 101),Z6757,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z591,Z3821,(R Z7461 u40 40),Z591⟩,⟨(R Z1224 u8 8),Z4706,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2236,(R Z5408 u120 120),Z2236,Z2236⟩,⟨(R u57 Z2951 57),(R Z6882 u54 54),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z752,(R (R (R Z4036 u8 8) u72 72) u120 120),Z7668,Z752⟩,⟨(R u91 Z1424 91),(R (R Z4801 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,Z5852,Z2401,Z2401⟩,⟨Z3195,(R Z6964 u6 6),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3353,(R (R Z7149 u40 40) u54 54),(R u1 Z89 1)⟩,⟨(R u91 Z970 91),Z4388,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u94 Z1647 94),Z5003,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2642,(R Z6616 u40 40),Z2642,Z2642⟩⟩,⟨⟨Z460,Z3616,Z7302,Z460⟩,⟨Z1128,Z4586,Z1128,Z1128⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R Z5187 u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨Z2811,(R Z6785 u40 40),Z2811,Z2811⟩⟩,⟨⟨Z613,Z3863,Z7489,Z613⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4737 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2255,Z5479,Z2255,Z2255⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6902 u6 6),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z777,Z4090,(R (R Z7773 u40 40) u54 54),Z777⟩,⟨(R u94 Z1483 94),(R (R Z4824 u8 8) u72 72),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2435,(R Z5998 u40 40),Z2435,Z2435⟩,⟨Z3239,(R Z7005 u6 6),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3433,Z7190,(R Z162 u8 8)⟩,⟨Z1013,Z4442,Z1013,Z1013⟩,⟨(R (R Z1786 u33 33) u39 39),Z5035,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2659,(R Z6702 u54 54),Z2659,Z2659⟩⟩,⟨⟨Z500,Z3707,(R Z7367 u54 54),Z500⟩,⟨Z1151,Z4626,Z1151,Z1151⟩,⟨Z2159,Z5286,Z2159,Z2159⟩,⟨(R Z2858 u103 103),Z6811,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z666,Z3891,(R Z7549 u54 54),Z666⟩,⟨(R u27 Z1364 27),(R (R Z4754 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2271,(R Z5734 u120 120),Z2271,Z2271⟩,⟨Z3096,(R Z6923 u6 6),Z3096,Z3096⟩⟩,⟨⟨Z807,Z4150,(R Z7814 u40 40),Z807⟩,⟨(R u94 Z1540 94),(R (R Z4865 u8 8) u72 72),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u110 Z2472 110),(R Z6052 u6 6),(R u110 Z2472 110),(R u110 Z2472 110)⟩,⟨Z3266,(R (R Z7028 u6 6) u54 54),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3289,(R Z7065 u54 54),(R u65 Z21 65)⟩,⟨(R u65 Z875 65),Z4222,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u27 Z1571 27),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2541,Z6142,Z2541,Z2541⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3495,Z7231,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1038,Z4502,Z1038,Z1038⟩,⟨(R u34 Z1834 34),Z5080,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2688,Z6736,Z2688,Z2688⟩⟩,⟨⟨(R u91 Z557 91),Z3780,Z7425,(R u91 Z557 91)⟩,⟨Z1198,(R Z4678 u120 120),Z1198,Z1198⟩,⟨Z2223,Z5376,Z2223,Z2223⟩,⟨(R u121 Z2939 121),(R (R Z6860 u40 40) u54 54),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4012 u8 8) u72 72),Z7625,(R u94 Z714 94)⟩,⟨(R u27 Z1396 27),(R (R Z4784 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 Z2368 110),Z5825,(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨Z3158,(R Z6947 u6 6),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3315 u120 120),Z7103,(R u1 Z38 1)⟩,⟨Z930,Z4304,Z930,Z930⟩,⟨(R Z1627 u30 30),Z4946,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2594,(R Z6390 u54 54),Z2594,Z2594⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3568,Z7276,(R (R Z349 u72 72) u103 103)⟩,⟨Z1089,Z4548,Z1089,Z1089⟩,⟨Z1869,Z5154,Z1869,Z1869⟩,⟨(R u101 Z2745 101),Z6762,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z598,Z3825,(R Z7466 u40 40),Z598⟩,⟨Z1228,(R Z4714 u120 120),Z1228,Z1228⟩,⟨Z2241,(R Z5414 u120 120),Z2241,Z2241⟩,⟨(R u121 Z2973 121),(R Z6886 u6 6),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z761,(R (R Z4044 u8 8) u72 72),Z7672,Z761⟩,⟨(R u91 Z1428 91),(R (R Z4805 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2407 u39 39),Z5861,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R u94 Z3199 94),(R Z6970 u6 6),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3382,(R Z7164 u54 54),(R u1 Z101 1)⟩,⟨(R u91 Z979 91),Z4400,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1651,Z5014,Z1651,Z1651⟩,⟨Z2647,(R (R Z6620 u40 40) u54 54),Z2647,Z2647⟩⟩,⟨⟨Z475,Z3633,Z7306,Z475⟩,⟨(R u94 Z1132 94),Z4598,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u121 Z2096 121),Z5192,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2827 u39 39) u53 53),(R Z6790 u54 54),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z617,Z3873,(R Z7509 u54 54),Z617⟩,⟨Z1327,(R (R Z4741 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2259,(R Z5499 u120 120),Z2259,Z2259⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6908 u6 6),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z783,Z4104,(R Z7788 u54 54),Z783⟩,⟨(R u94 Z1527 94),(R (R Z4846 u8 8) u72 72),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2454,(R Z6018 u54 54),Z2454,Z2454⟩,⟨Z3246,(R (R Z7009 u6 6) u40 40),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3443,Z7198,(R Z166 u8 8)⟩,⟨Z1018,Z4452,Z1018,Z1018⟩,⟨Z1801,Z5040,Z1801,Z1801⟩,⟨Z2663,(R Z6714 u6 6),Z2663,Z2663⟩⟩,⟨⟨Z507,Z3722,(R (R Z7374 u40 40) u54 54),Z507⟩,⟨Z1175,(R Z4636 u120 120),Z1175,Z1175⟩,⟨Z2171,(R Z5308 u120 120),Z2171,Z2171⟩,⟨Z2877,Z6817,Z2877,Z2877⟩⟩,⟨⟨Z671,(R (R Z3980 u8 8) u72 72),(R Z7558 u54 54),Z671⟩,⟨(R u91 Z1379 91),(R (R Z4761 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R Z5747 u120 120),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3101,(R Z6928 u6 6),Z3101,Z3101⟩⟩,⟨⟨Z815,Z4166,(R Z7824 u54 54),Z815⟩,⟨(R u94 Z1544 94),(R (R Z4874 u8 8) u72 72),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u110 Z2476 110),(R Z6068 u6 6),(R u110 Z2476 110),(R u110 Z2476 110)⟩,⟨Z3270,(R Z7032 u6 6),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3294,(R Z7074 u40 40),(R u65 Z25 65)⟩,⟨Z896,(R Z4240 u120 120),Z896,Z896⟩,⟨(R u91 Z1585 91),Z4904,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2568,Z6206,Z2568,Z2568⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3517,Z7236,(R (R Z295 u72 72) u102 102)⟩,⟨Z1042,Z4520,Z1042,Z1042⟩,⟨Z1851,Z5086,Z1851,Z1851⟩,⟨(R Z2695 u120 120),(R Z6745 u54 54),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z574,Z3787,Z7430,Z574⟩,⟨Z1202,Z4688,Z1202,Z1202⟩,⟨Z2228,Z5390,Z2228,Z2228⟩,⟨(R u121 Z2943 121),Z6865,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z724,(R (R Z4020 u8 8) u72 72),Z7658,Z724⟩,⟨(R u27 Z1400 27),(R (R Z4789 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u110 (R Z2377 u102 102) 110),(R Z5832 u120 120),(R u110 (R Z2377 u102 102) 110),(R u110 (R Z2377 u102 102) 110)⟩,⟨(R (R (R Z3183 u30 30) u46 46) u54 54),(R Z6954 u6 6),(R (R (R Z3183 u30 30) u46 46) u54 54),(R (R (R Z3183 u30 30) u46 46) u54 54)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3321,Z7114,(R u34 (R u1 Z45 1) 34)⟩,⟨Z934,Z4320,Z934,Z934⟩,⟨(R u94 Z1634 94),Z4968,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2621,(R Z6572 u40 40),Z2621,Z2621⟩⟩,⟨⟨(R u1 Z411 1),Z3574,(R Z7287 u54 54),(R u1 Z411 1)⟩,⟨Z1095,Z4562,Z1095,Z1095⟩,⟨(R u101 Z1901 101),Z5165,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2786,Z6767,Z2786,Z2786⟩⟩,⟨⟨Z605,Z3833,Z7472,Z605⟩,⟨(R Z1249 u120 120),Z4722,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2245,Z5446,Z2245,Z2245⟩,⟨(R u121 Z2977 121),(R Z6892 u6 6),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z768,Z4066,Z7681,Z768⟩,⟨Z1461,(R (R Z4810 u8 8) u72 72),Z1461,Z1461⟩,⟨Z2418,(R Z5870 u120 120),Z2418,Z2418⟩,⟨(R u110 (R u94 Z3203 94) 110),(R Z6977 u6 6),(R u110 (R u94 Z3203 94) 110),(R u110 (R u94 Z3203 94) 110)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3388,(R Z7171 u54 54),(R u65 Z118 65)⟩,⟨Z999,(R Z4408 u120 120),Z999,Z999⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5020,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2651,Z6650,Z2651,Z2651⟩⟩,⟨⟨Z483,Z3641,(R Z7317 u54 54),Z483⟩,⟨(R u94 Z1136 94),(R Z4606 u120 120),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2112,Z5213,Z2112,Z2112⟩,⟨Z2843,(R Z6798 u40 40),Z2843,Z2843⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3877,(R Z7539 u40 40),(R (R Z640 u5 5) u45 45)⟩,⟨(R u94 Z1344 94),(R (R Z4745 u8 8) u72 72),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2263,Z5507,Z2263,Z2263⟩,⟨Z3073,(R Z6913 u6 6),Z3073,Z3073⟩⟩,⟨⟨Z793,Z4114,(R (R Z7800 u40 40) u54 54),Z793⟩,⟨(R u94 Z1531 94),(R (R Z4856 u8 8) u72 72),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u110 Z2464 110),(R Z6036 u6 6),(R u110 Z2464 110),(R u110 Z2464 110)⟩,⟨Z3257,(R (R Z7014 u6 6) u40 40),Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z177,Z3449,(R Z7207 u40 40),Z177⟩,⟨Z1026,Z4460,Z1026,Z1026⟩,⟨(R Z1814 u103 103),(R Z5047 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2667,(R Z6718 u6 6),Z2667,Z2667⟩⟩,⟨⟨Z511,Z3750,Z7390,Z511⟩,⟨Z1181,Z4646,Z1181,Z1181⟩,⟨Z2194,Z5317,Z2194,Z2194⟩,⟨(R (R Z2885 u40 40) u54 54),Z6825,(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨Z702,(R (R Z3988 u8 8) u72 72),(R Z7570 u40 40),Z702⟩,⟨(R u91 Z1383 91),(R (R Z4768 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2313 101),Z5761,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3106 57),(R Z6932 u6 6),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4178,(R Z7843 u54 54),(R Z825 u72 72)⟩,⟨(R u94 Z1550 94),(R (R Z4881 u8 8) u72 72),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2480,(R Z6076 u6 6),Z2480,Z2480⟩,⟨Z3274,(R Z7036 u6 6),Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3279,Z7049,(R u1 Z6 1)⟩,⟨Z830,Z4190,(R Z7850 u54 54),Z830⟩,⟨(R u27 Z1558 27),(R (R Z4888 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2516 121),(R (R Z6090 u6 6) u54 54),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z188 u72 72),Z3470,Z7215,(R Z188 u72 72)⟩,⟨Z1031,Z4470,Z1031,Z1031⟩,⟨(R u34 Z1821 34),Z5066,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2675,(R Z6726 u6 6),Z2675,Z2675⟩⟩,⟨⟨(R u91 Z541 91),Z3756,Z7407,(R u91 Z541 91)⟩,⟨Z1188,(R Z4660 u120 120),Z1188,Z1188⟩,⟨Z2207,Z5325,Z2207,Z2207⟩,⟨(R u121 Z2931 121),Z6849,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u110 (R u94 Z707 94) 110),(R (R Z3998 u8 8) u72 72),Z7577,(R u110 (R u94 Z707 94) 110)⟩,⟨(R u91 Z1389 91),(R (R Z4776 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 Z2356 110),Z5776,(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨(R u121 Z3138 121),(R Z6939 u6 6),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3303,Z7081,(R u65 Z30 65)⟩,⟨Z910,Z4256,Z910,Z910⟩,⟨(R u91 Z1596 91),Z4923,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2585,Z6322,Z2585,Z2585⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3525,(R Z7265 u40 40),(R (R Z321 u5 5) u8 8)⟩,⟨Z1069,Z4532,Z1069,Z1069⟩,⟨Z1862,Z5133,Z1862,Z1862⟩,⟨(R u101 Z2729 101),Z6752,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z588,Z3800,Z7454,Z588⟩,⟨Z1214,Z4698,Z1214,Z1214⟩,⟨Z2233,Z5403,Z2233,Z2233⟩,⟨(R u57 Z2948 57),(R Z6878 u54 54),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z747,(R (R Z4030 u8 8) u72 72),(R (R Z7664 u40 40) u54 54),Z747⟩,⟨(R u91 Z1421 91),(R (R (R Z4795 u8 8) u72 72) u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2388,(R Z5849 u120 120),Z2388,Z2388⟩,⟨(R u110 Z3192 110),(R Z6959 u6 6),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3341,(R Z7142 u54 54),(R u65 Z67 65)⟩,⟨(R u27 Z954 27),Z4364,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u94 Z1643 94),Z4980,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2632,(R Z6604 u40 40),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z450 65),Z3596,Z7298,(R u65 Z450 65)⟩,⟨Z1125,(R Z4576 u120 120),Z1125,Z1125⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R Z5183 u120 120),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R Z2804 u102 102),Z6779,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z610,Z3860,Z7485,Z610⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4734 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2252,Z5471,Z2252,Z2252⟩,⟨(R u121 Z2982 121),(R (R Z6898 u6 6) u54 54),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z774,Z4080,(R Z7769 u40 40),Z774⟩,⟨(R u94 Z1476 94),(R (R Z4816 u8 8) u72 72),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2432 u103 103),Z5970,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3233,(R (R Z7001 u6 6) u40 40),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3417,(R Z7185 u54 54),(R u65 Z130 65)⟩,⟨Z1010,Z4430,Z1010,Z1010⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5031,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2656,(R Z6690 u54 54),Z2656,Z2656⟩⟩,⟨⟨Z497,Z3649,(R Z7340 u54 54),Z497⟩,⟨(R u94 Z1141 94),Z4618,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u110 Z2150 110),Z5271,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6805,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z650,Z3883,(R Z7545 u40 40),Z650⟩,⟨(R u94 Z1352 94),(R (R Z4751 u8 8) u72 72),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2268,(R Z5583 u120 120),Z2268,Z2268⟩,⟨Z3089,(R Z6918 u6 6),Z3089,Z3089⟩⟩,⟨⟨(R Z802 u8 8),Z4126,(R Z7810 u40 40),(R Z802 u8 8)⟩,⟨(R u94 Z1537 94),(R (R Z4862 u8 8) u72 72),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2469,(R Z6046 u6 6),Z2469,Z2469⟩,⟨Z3263,(R Z7020 u6 6),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3283,Z7056,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u65 Z866 65),Z4210,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),(R (R Z4893 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2529 121),(R Z6098 u6 6),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z192 u72 72),Z3489,(R Z7224 u54 54),(R Z192 u72 72)⟩,⟨Z1035,Z4486,Z1035,Z1035⟩,⟨Z1828,Z5076,Z1828,Z1828⟩,⟨Z2682,(R Z6730 u6 6),Z2682,Z2682⟩⟩,⟨⟨(R u91 Z550 91),Z3763,Z7416,(R u91 Z550 91)⟩,⟨Z1195,Z4670,Z1195,Z1195⟩,⟨Z2220,Z5367,Z2220,Z2220⟩,⟨(R u121 Z2936 121),(R Z6856 u40 40),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4006 u8 8) u72 72),(R Z7610 u40 40),(R u94 Z711 94)⟩,⟨(R u91 Z1393 91),(R (R Z4781 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 Z2362 110),(R Z5813 u120 120),(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨(R u121 Z3149 121),(R Z6944 u6 6),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3312 u120 120),Z7095,(R u65 Z34 65)⟩,⟨Z923,Z4296,Z923,Z923⟩,⟨Z1614,Z4942,Z1614,Z1614⟩,⟨(R Z2591 u98 98),(R Z6370 u40 40),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3551,(R Z7270 u40 40),(R (R Z326 u5 5) u39 39)⟩,⟨Z1081,Z4542,Z1081,Z1081⟩,⟨(R Z1866 u98 98),Z5137,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u101 Z2738 101),Z6759,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z593,Z3822,(R Z7463 u40 40),Z593⟩,⟨(R Z1225 u8 8),Z4708,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2237,Z5409,Z2237,Z2237⟩,⟨(R u57 Z2952 57),Z6883,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z755,(R (R Z4038 u8 8) u72 72),Z7669,Z755⟩,⟨(R u91 Z1425 91),(R (R Z4802 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z5853 u120 120),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R u110 Z3196 110),(R Z6966 u6 6),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3355,Z7153,(R u1 Z90 1)⟩,⟨(R u91 Z971 91),Z4390,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u94 Z1648 94),Z5006,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2644,(R (R Z6617 u40 40) u54 54),Z2644,Z2644⟩⟩,⟨⟨Z462,Z3619,Z7303,Z462⟩,⟨(R u94 Z1129 94),Z4588,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u57 Z2067 57),(R Z5188 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2813,Z6786,Z2813,Z2813⟩⟩,⟨⟨Z614,Z3864,(R Z7504 u40 40),Z614⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4738 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2256,Z5480,Z2256,Z2256⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6903 u6 6),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z778,Z4094,(R Z7774 u40 40),Z778⟩,⟨Z1487,(R (R Z4825 u8 8) u72 72),Z1487,Z1487⟩,⟨Z2441,(R Z6000 u40 40),Z2441,Z2441⟩,⟨Z3240,(R (R Z7006 u6 6) u54 54),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3434,Z7193,(R Z163 u8 8)⟩,⟨Z1014,Z4446,Z1014,Z1014⟩,⟨(R (R Z1787 u33 33) u39 39),Z5036,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2660,(R Z6704 u54 54),Z2660,Z2660⟩⟩,⟨⟨Z501,Z3708,(R Z7370 u40 40),Z501⟩,⟨Z1152,Z4630,Z1152,Z1152⟩,⟨(R u110 Z2162 110),Z5295,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨Z2864,Z6814,Z2864,Z2864⟩⟩,⟨⟨Z668,(R (R Z3974 u8 8) u72 72),Z7550,Z668⟩,⟨(R u27 Z1365 27),(R (R Z4756 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2272,Z5735,Z2272,Z2272⟩,⟨Z3098,(R (R Z6924 u6 6) u40 40),Z3098,Z3098⟩⟩,⟨⟨Z809,Z4152,(R (R Z7815 u40 40) u54 54),Z809⟩,⟨(R u94 Z1541 94),(R (R Z4866 u8 8) u72 72),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u110 Z2473 110),(R Z6054 u6 6),(R u110 Z2473 110),(R u110 Z2473 110)⟩,⟨Z3267,(R Z7029 u6 6),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3290,Z7068,(R u65 Z22 65)⟩,⟨Z878,Z4226,Z878,Z878⟩,⟨(R u27 Z1572 27),(R (R Z4901 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u34 Z2551 34),(R Z6158 u54 54),(R u34 Z2551 34),(R u34 Z2551 34)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3509,Z7233,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1039,Z4514,Z1039,Z1039⟩,⟨Z1838,Z5083,Z1838,Z1838⟩,⟨Z2689,(R Z6740 u40 40),Z2689,Z2689⟩⟩,⟨⟨(R u91 Z558 91),Z3783,(R Z7426 u40 40),(R u91 Z558 91)⟩,⟨Z1199,(R Z4680 u120 120),Z1199,Z1199⟩,⟨Z2224,Z5377,Z2224,Z2224⟩,⟨(R u121 Z2940 121),(R Z6861 u40 40),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4014 u8 8) u72 72),(R Z7627 u54 54),(R u110 Z715 110)⟩,⟨(R u27 Z1397 27),(R (R Z4785 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u110 Z2371 110),(R Z5828 u120 120),(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨(R (R Z3180 u30 30) u54 54),(R Z6950 u6 6),(R (R Z3180 u30 30) u54 54),(R (R Z3180 u30 30) u54 54)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z3316 u120 120),(R Z7110 u40 40),(R u34 (R u1 Z39 1) 34)⟩,⟨Z931,Z4308,Z931,Z931⟩,⟨(R Z1628 u30 30),Z4952,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2600,(R Z6438 u54 54),Z2600,Z2600⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3569,Z7283,(R (R Z350 u72 72) u103 103)⟩,⟨Z1091,Z4550,Z1091,Z1091⟩,⟨(R Z1870 u98 98),(R Z5161 u120 120),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u101 Z2746 101),Z6764,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z600,Z3828,Z7469,Z600⟩,⟨Z1229,(R Z4716 u120 120),Z1229,Z1229⟩,⟨Z2242,Z5428,Z2242,Z2242⟩,⟨(R u121 Z2974 121),(R Z6887 u6 6),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z763,(R (R Z4046 u8 8) u72 72),Z7678,Z763⟩,⟨(R u91 Z1429 91),(R (R Z4807 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2412,(R Z5863 u120 120),Z2412,Z2412⟩,⟨(R u110 (R u94 Z3200 94) 110),(R Z6973 u6 6),(R u110 (R u94 Z3200 94) 110),(R u110 (R u94 Z3200 94) 110)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3384,(R Z7167 u54 54),(R u65 Z115 65)⟩,⟨(R u91 Z980 91),Z4402,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1652,Z5015,Z1652,Z1652⟩,⟨Z2648,(R Z6622 u40 40),Z2648,Z2648⟩⟩,⟨⟨Z478,Z3635,(R Z7312 u40 40),Z478⟩,⟨Z1133,Z4600,Z1133,Z1133⟩,⟨(R u121 Z2100 121),Z5193,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2829 u39 39) u53 53),Z6791,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z618,Z3874,Z7511,Z618⟩,⟨(R Z1329 u30 30),(R (R Z4742 u8 8) u72 72),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2260,Z5500,Z2260,Z2260⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6909 u6 6) u40 40),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z784,(R Z4106 u120 120),(R Z7795 u54 54),Z784⟩,⟨(R u94 Z1528 94),(R (R Z4847 u8 8) u72 72),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R Z2460 u40 40),(R Z6030 u6 6),(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3247,(R (R Z7011 u6 6) u40 40),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3445,(R Z7199 u54 54),(R Z167 u8 8)⟩,⟨Z1021,(R Z4454 u120 120),Z1021,Z1021⟩,⟨Z1811,Z5042,Z1811,Z1811⟩,⟨Z2664,(R Z6715 u6 6),Z2664,Z2664⟩⟩,⟨⟨Z508,Z3726,(R Z7375 u40 40),Z508⟩,⟨Z1176,Z4638,Z1176,Z1176⟩,⟨Z2175,(R Z5309 u120 120),Z2175,Z2175⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z6821 u40 40),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨Z672,(R (R Z3982 u8 8) u72 72),(R Z7561 u54 54),Z672⟩,⟨(R u91 Z1380 91),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z5748 u120 120),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3102,(R (R Z6929 u6 6) u54 54),Z3102,Z3102⟩⟩,⟨⟨Z816,Z4170,(R Z7827 u54 54),Z816⟩,⟨(R u94 Z1547 94),(R (R Z4875 u8 8) u72 72),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u110 Z2477 110),(R (R Z6070 u6 6) u40 40),(R u110 Z2477 110),(R u110 Z2477 110)⟩,⟨Z3271,(R Z7033 u6 6),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3296,Z7075,(R u65 Z26 65)⟩,⟨Z898,Z4242,Z898,Z898⟩,⟨(R u91 Z1586 91),Z4907,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2571,(R Z6222 u54 54),Z2571,Z2571⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3519,Z7237,(R (R Z296 u72 72) u102 102)⟩,⟨Z1044,Z4522,Z1044,Z1044⟩,⟨Z1852,Z5113,Z1852,Z1852⟩,⟨(R Z2696 u120 120),Z6748,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z576,Z3793,(R Z7431 u54 54),Z576⟩,⟨Z1205,Z4690,Z1205,Z1205⟩,⟨Z2229,Z5392,Z2229,Z2229⟩,⟨(R u121 Z2944 121),(R Z6866 u54 54),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z726,(R (R Z4022 u8 8) u72 72),Z7659,Z726⟩,⟨(R u27 Z1401 27),(R (R Z4790 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u110 (R Z2379 u102 102) 110),(R Z5834 u120 120),(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u54 54),(R Z6955 u6 6),(R (R (R Z3184 u30 30) u46 46) u54 54),(R (R (R Z3184 u30 30) u46 46) u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3326,(R Z7115 u54 54),(R u65 Z62 65)⟩,⟨Z935,Z4342,Z935,Z935⟩,⟨(R u94 Z1635 94),Z4969,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2623,Z6588,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z434 65),Z3578,(R Z7291 u54 54),(R u65 Z434 65)⟩,⟨Z1096,Z4564,Z1096,Z1096⟩,⟨(R u101 Z1902 101),(R Z5168 u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2797,(R Z6771 u40 40),Z2797,Z2797⟩⟩,⟨⟨Z606,Z3835,Z7479,Z606⟩,⟨(R (R Z1250 u72 72) u120 120),Z4724,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2248,Z5451,Z2248,Z2248⟩,⟨(R u121 Z2978 121),(R (R Z6893 u6 6) u40 40),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z770,Z4068,(R Z7682 u54 54),Z770⟩,⟨Z1467,(R (R Z4811 u8 8) u72 72),Z1467,Z1467⟩,⟨Z2421,(R Z5871 u120 120),Z2421,Z2421⟩,⟨(R u110 (R u94 Z3204 94) 110),(R Z6978 u6 6),(R u110 (R u94 Z3204 94) 110),(R u110 (R u94 Z3204 94) 110)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3390,Z7173,(R u65 Z125 65)⟩,⟨Z1001,Z4410,Z1001,Z1001⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5023,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2652,Z6676,Z2652,Z2652⟩⟩,⟨⟨Z486,Z3642,(R Z7329 u54 54),Z486⟩,⟨Z1137,(R Z4608 u120 120),Z1137,Z1137⟩,⟨Z2117,(R Z5218 u120 120),Z2117,Z2117⟩,⟨Z2845,Z6799,Z2845,Z2845⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3879,(R Z7541 u40 40),(R (R Z643 u5 5) u45 45)⟩,⟨(R u94 Z1346 94),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨Z2264,Z5508,Z2264,Z2264⟩,⟨Z3074,(R (R Z6914 u6 6) u54 54),Z3074,Z3074⟩⟩,⟨⟨Z796,Z4116,(R Z7801 u40 40),Z796⟩,⟨(R u94 Z1533 94),(R (R Z4857 u8 8) u72 72),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u110 Z2465 110),(R Z6038 u6 6),(R u110 Z2465 110),(R u110 Z2465 110)⟩,⟨Z3258,(R (R Z7015 u6 6) u40 40),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z181,Z3460,Z7208,Z181⟩,⟨Z1027,Z4462,Z1027,Z1027⟩,⟨Z1815,Z5048,Z1815,Z1815⟩,⟨Z2670,(R Z6719 u6 6),Z2670,Z2670⟩⟩,⟨⟨Z512,Z3752,(R Z7396 u54 54),Z512⟩,⟨Z1182,Z4648,Z1182,Z1182⟩,⟨Z2197,Z5318,Z2197,Z2197⟩,⟨(R u57 Z2915 57),(R Z6826 u54 54),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z3990 u8 8) u72 72),Z7571,(R u94 Z703 94)⟩,⟨(R u91 Z1384 91),(R (R Z4769 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2316 101),Z5765,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3112 57),(R Z6933 u6 6),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z826,Z4180,(R Z7846 u54 54),Z826⟩,⟨(R u94 Z1551 94),(R (R Z4882 u8 8) u72 72),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2481,(R Z6082 u6 6),Z2481,Z2481⟩,⟨Z3275,Z7037,Z3275,Z3275⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3280,(R Z7050 u54 54),(R u1 Z9 1)⟩,⟨(R u1 Z836 1),Z4192,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1559 27),(R (R Z4889 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2519 121),(R (R Z6092 u6 6) u54 54),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z189 u72 72),Z3471,(R Z7219 u40 40),(R Z189 u72 72)⟩,⟨Z1032,Z4474,Z1032,Z1032⟩,⟨(R u34 Z1822 34),(R Z5069 u120 120),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2676,(R Z6727 u6 6),Z2676,Z2676⟩⟩,⟨⟨(R u91 Z544 91),Z3757,(R Z7408 u54 54),(R u91 Z544 91)⟩,⟨Z1190,Z4662,Z1190,Z1190⟩,⟨Z2214,Z5326,Z2214,Z2214⟩,⟨(R u121 Z2932 121),Z6852,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z708,(R (R Z4000 u8 8) u72 72),(R Z7605 u40 40),Z708⟩,⟨(R u91 Z1390 91),(R (R Z4777 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2358 110),Z5780,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R u121 Z3142 121),(R Z6941 u6 6),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3306,(R Z7087 u40 40),(R u65 Z31 65)⟩,⟨Z911,Z4264,Z911,Z911⟩,⟨(R u91 Z1597 91),Z4927,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2588 u98 98),(R Z6338 u54 54),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3545,(R Z7267 u40 40),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1070,Z4536,Z1070,Z1070⟩,⟨Z1863,(R Z5134 u120 120),Z1863,Z1863⟩,⟨(R u101 Z2732 101),Z6755,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z589,Z3818,Z7457,Z589⟩,⟨Z1216,Z4700,Z1216,Z1216⟩,⟨Z2234,(R Z5404 u120 120),Z2234,Z2234⟩,⟨(R u57 Z2949 57),Z6879,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z749,(R (R Z4032 u8 8) u72 72),(R Z7665 u40 40),Z749⟩,⟨(R u91 Z1422 91),(R (R Z4796 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2389,Z5850,Z2389,Z2389⟩,⟨(R u94 Z3193 94),(R Z6962 u6 6),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3351,(R Z7145 u40 40),(R u65 Z69 65)⟩,⟨(R u91 Z964 91),Z4382,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u94 Z1644 94),Z4982,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2639,(R Z6612 u40 40),Z2639,Z2639⟩⟩,⟨⟨Z455,Z3613,(R Z7299 u40 40),Z455⟩,⟨(R u94 Z1126 94),Z4578,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z5184,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6781,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z611,Z3861,(R Z7486 u54 54),Z611⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4735 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2253,Z5473,Z2253,Z2253⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6899 u6 6),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z775,Z4082,(R Z7771 u40 40),Z775⟩,⟨(R u94 Z1481 94),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2433 u103 103),Z5972,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3234,(R Z7002 u6 6),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z141,Z3418,Z7186,Z141⟩,⟨Z1011,Z4434,Z1011,Z1011⟩,⟨Z1765,(R Z5032 u120 120),Z1765,Z1765⟩,⟨Z2657,(R Z6692 u54 54),Z2657,Z2657⟩⟩,⟨⟨Z498,Z3651,Z7342,Z498⟩,⟨Z1144,Z4620,Z1144,Z1144⟩,⟨(R u110 Z2155 110),Z5274,(R u110 Z2155 110),(R u110 Z2155 110)⟩,⟨(R (R Z2856 u103 103) u120 120),Z6806,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z656,Z3884,Z7547,Z656⟩,⟨Z1357,(R (R Z4752 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2269,Z5599,Z2269,Z2269⟩,⟨Z3094,(R Z6919 u6 6),Z3094,Z3094⟩⟩,⟨⟨(R Z803 u8 8),Z4128,(R (R Z7812 u40 40) u54 54),(R Z803 u8 8)⟩,⟨(R u94 Z1538 94),(R (R Z4863 u8 8) u72 72),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2470,(R Z6048 u6 6),Z2470,Z2470⟩,⟨Z3264,(R Z7021 u6 6),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3284,(R Z7060 u40 40),(R u65 Z19 65)⟩,⟨(R u65 Z868 65),Z4214,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u27 Z1566 27),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2532 121),(R Z6100 u6 6),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R Z193 u72 72),Z3491,Z7229,(R Z193 u72 72)⟩,⟨Z1036,(R Z4498 u120 120),Z1036,Z1036⟩,⟨(R u34 Z1832 34),Z5078,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2683,Z6731,Z2683,Z2683⟩⟩,⟨⟨(R u91 Z554 91),Z3775,(R Z7420 u54 54),(R u91 Z554 91)⟩,⟨Z1196,Z4674,Z1196,Z1196⟩,⟨Z2221,Z5373,Z2221,Z2221⟩,⟨(R u121 Z2937 121),(R Z6858 u40 40),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z4008 u8 8) u72 72),Z7614,(R u110 Z712 110)⟩,⟨Z1394,(R (R Z4782 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u110 Z2365 110),Z5815,(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨(R u121 Z3150 121),(R Z6945 u6 6),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨Z35,Z3313,(R Z7099 u40 40),Z35⟩,⟨Z924,(R Z4298 u120 120),Z924,Z924⟩,⟨Z1623,Z4943,Z1623,Z1623⟩,⟨(R Z2592 u98 98),Z6386,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z343,Z3563,Z7274,Z343⟩,⟨Z1083,Z4544,Z1083,Z1083⟩,⟨(R Z1867 u98 98),Z5139,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u101 Z2740 101),Z6760,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z595,Z3823,(R Z7464 u40 40),Z595⟩,⟨(R Z1226 u8 8),(R Z4710 u120 120),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2239,(R Z5412 u120 120),Z2239,Z2239⟩,⟨(R u57 Z2953 57),(R Z6884 u6 6),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z758,(R (R Z4040 u8 8) u72 72),(R Z7670 u54 54),Z758⟩,⟨(R u91 Z1426 91),(R (R Z4803 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2404 u39 39) u45 45),Z5854,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R u94 Z3197 94),(R Z6967 u6 6),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3357,Z7154,(R u1 Z91 1)⟩,⟨(R u91 Z973 91),Z4392,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1649,Z5012,Z1649,Z1649⟩,⟨Z2645,(R (R Z6618 u40 40) u54 54),Z2645,Z2645⟩⟩,⟨⟨Z471,Z3620,(R Z7304 u54 54),Z471⟩,⟨(R u94 Z1130 94),Z4590,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R (R Z2086 u33 33) u45 45),(R Z5189 u120 120),(R (R Z2086 u33 33) u45 45),(R (R Z2086 u33 33) u45 45)⟩,⟨Z2815,Z6788,Z2815,Z2815⟩⟩,⟨⟨Z615,Z3866,Z7505,Z615⟩,⟨Z1307,(R (R Z4739 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2257,Z5486,Z2257,Z2257⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6904 u6 6),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z780,Z4098,(R Z7775 u40 40),Z780⟩,⟨Z1493,(R (R Z4839 u8 8) u72 72),Z1493,Z1493⟩,⟨Z2442,Z6002,Z2442,Z2442⟩,⟨Z3241,(R Z7007 u6 6),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3437,(R Z7194 u40 40),(R Z164 u8 8)⟩,⟨Z1015,Z4448,Z1015,Z1015⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z5038 u120 120),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2661,(R Z6708 u54 54),Z2661,Z2661⟩⟩,⟨⟨Z504,Z3716,(R Z7372 u40 40),Z504⟩,⟨Z1158,Z4632,Z1158,Z1158⟩,⟨(R Z2167 u98 98),Z5297,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z2866,(R Z6815 u54 54),Z2866,Z2866⟩⟩,⟨⟨Z669,(R (R Z3976 u8 8) u72 72),Z7551,Z669⟩,⟨(R u27 Z1377 27),(R (R Z4758 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2274,Z5736,Z2274,Z2274⟩,⟨Z3099,(R Z6925 u6 6),Z3099,Z3099⟩⟩,⟨⟨Z810,Z4154,(R (R Z7816 u40 40) u54 54),Z810⟩,⟨(R u94 Z1542 94),(R (R Z4867 u8 8) u72 72),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u110 Z2474 110),(R Z6056 u6 6),(R u110 Z2474 110),(R u110 Z2474 110)⟩,⟨Z3268,(R Z7030 u6 6),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3291,Z7070,(R u65 Z23 65)⟩,⟨Z883,Z4234,Z883,Z883⟩,⟨(R u91 Z1580 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u34 Z2557 34),Z6174,(R u34 Z2557 34),(R u34 Z2557 34)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3510,Z7234,(R u101 (R u65 Z239 65) 101)⟩,⟨Z1040,Z4516,Z1040,Z1040⟩,⟨Z1849,(R Z5084 u120 120),Z1849,Z1849⟩,⟨Z2693,Z6741,Z2693,Z2693⟩⟩,⟨⟨Z560,Z3784,Z7427,Z560⟩,⟨Z1200,Z4682,Z1200,Z1200⟩,⟨Z2226,(R Z5378 u120 120),Z2226,Z2226⟩,⟨(R u121 Z2941 121),(R Z6862 u40 40),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u110 (R u94 Z716 94) 110),(R (R Z4016 u8 8) u72 72),(R Z7652 u40 40),(R u110 (R u94 Z716 94) 110)⟩,⟨(R u27 Z1398 27),(R (R Z4787 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u110 Z2374 110),Z5829,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨(R (R Z3181 u30 30) u46 46),(R (R Z6951 u6 6) u40 40),(R (R Z3181 u30 30) u46 46),(R (R Z3181 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3317,Z7111,(R u1 Z43 1)⟩,⟨Z932,Z4310,Z932,Z932⟩,⟨(R Z1629 u30 30),Z4957,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2616,(R Z6482 u54 54),Z2616,Z2616⟩⟩,⟨⟨(R Z352 u103 103),Z3570,(R Z7284 u54 54),(R Z352 u103 103)⟩,⟨Z1092,Z4554,Z1092,Z1092⟩,⟨(R u101 Z1898 101),Z5162,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2748,Z6765,Z2748,Z2748⟩⟩,⟨⟨Z602,Z3829,Z7470,Z602⟩,⟨Z1232,(R Z4718 u120 120),Z1232,Z1232⟩,⟨Z2243,Z5429,Z2243,Z2243⟩,⟨(R u121 Z2975 121),(R Z6888 u6 6),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z764,(R (R Z4048 u8 8) u72 72),(R Z7679 u54 54),Z764⟩,⟨(R u91 Z1430 91),(R (R Z4808 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2414,(R Z5865 u120 120),Z2414,Z2414⟩,⟨(R u110 Z3201 110),(R (R Z6974 u6 6) u40 40),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3385,Z7168,(R u65 Z116 65)⟩,⟨(R u91 Z982 91),Z4404,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1657,(R Z5017 u120 120),Z1657,Z1657⟩,⟨Z2649,(R Z6624 u40 40),Z2649,Z2649⟩⟩,⟨⟨Z480,Z3637,Z7313,Z480⟩,⟨Z1134,Z4602,Z1134,Z1134⟩,⟨(R u121 Z2102 121),Z5198,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2830 u39 39) u53 53),Z6792,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z621,Z3875,Z7535,Z621⟩,⟨(R Z1330 u30 30),(R (R Z4743 u8 8) u72 72),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2261,Z5501,Z2261,Z2261⟩,⟨Z3052,(R Z6910 u6 6),Z3052,Z3052⟩⟩,⟨⟨Z787,(R Z4108 u120 120),(R Z7798 u40 40),Z787⟩,⟨(R u94 Z1529 94),(R (R Z4852 u8 8) u72 72),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u110 Z2462 110),(R Z6032 u6 6),(R u110 Z2462 110),(R u110 Z2462 110)⟩,⟨Z3251,(R (R Z7012 u6 6) u40 40),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z175,Z3446,Z7200,Z175⟩,⟨Z1022,(R Z4456 u120 120),Z1022,Z1022⟩,⟨(R Z1812 u103 103),(R Z5043 u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2665,(R Z6716 u6 6),Z2665,Z2665⟩⟩,⟨⟨Z509,Z3727,Z7378,Z509⟩,⟨Z1177,Z4642,Z1177,Z1177⟩,⟨Z2191,Z5312,Z2191,Z2191⟩,⟨(R Z2881 u54 54),Z6822,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z699,(R (R Z3984 u8 8) u72 72),(R Z7564 u54 54),Z699⟩,⟨(R u91 Z1381 91),(R (R Z4765 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z5750,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3103,(R Z6930 u6 6),Z3103,Z3103⟩⟩,⟨⟨Z819,(R Z4174 u120 120),(R Z7830 u54 54),Z819⟩,⟨(R u94 Z1548 94),(R (R Z4876 u8 8) u72 72),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2478,(R (R Z6072 u6 6) u40 40),Z2478,Z2478⟩,⟨Z3272,(R (R Z7034 u6 6) u54 54),Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3297,Z7077,(R u65 Z27 65)⟩,⟨Z901,Z4244,Z901,Z901⟩,⟨(R u91 Z1590 91),Z4910,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2574,Z6276,Z2574,Z2574⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3521,(R Z7257 u40 40),(R (R Z297 u72 72) u102 102)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4524,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1853,Z5116,Z1853,Z1853⟩,⟨Z2697,Z6749,Z2697,Z2697⟩⟩,⟨⟨Z578,Z3794,Z7432,Z578⟩,⟨Z1206,Z4692,Z1206,Z1206⟩,⟨Z2230,Z5394,Z2230,Z2230⟩,⟨(R u121 Z2945 121),Z6874,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z728,(R (R Z4024 u8 8) u72 72),(R Z7660 u40 40),Z728⟩,⟨(R u27 Z1402 27),(R (R Z4791 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 (R Z2380 u102 102) 110),Z5846,(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,⟨Z3186,(R (R Z6956 u6 6) u54 54),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3331,Z7117,(R u65 Z63 65)⟩,⟨Z936,Z4348,Z936,Z936⟩,⟨(R u94 Z1636 94),Z4970,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2624,(R Z6590 u54 54),Z2624,Z2624⟩⟩,⟨⟨(R u65 Z437 65),Z3589,Z7293,(R u65 Z437 65)⟩,⟨Z1122,Z4566,Z1122,Z1122⟩,⟨(R u101 Z1903 101),Z5170,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6772,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z607,Z3854,(R Z7480 u54 54),Z607⟩,⟨(R (R Z1252 u72 72) u120 120),Z4726,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2249,Z5452,Z2249,Z2249⟩,⟨(R u121 Z2979 121),(R Z6894 u6 6),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z771,Z4070,Z7683,Z771⟩,⟨(R Z1469 u30 30),(R (R Z4812 u8 8) u72 72),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2427,(R Z5954 u6 6),Z2427,Z2427⟩,⟨Z3211,(R (R Z6979 u6 6) u54 54),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3412,Z7176,(R u65 Z126 65)⟩,⟨Z1002,Z4418,Z1002,Z1002⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z5025 u120 120),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨Z2653,(R Z6678 u54 54),Z2653,Z2653⟩⟩,⟨⟨Z488,Z3644,(R Z7335 u40 40),Z488⟩,⟨(R u94 Z1138 94),Z4610,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u34 Z2132 34),Z5219,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨Z2847,Z6802,Z2847,Z2847⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3880,(R Z7542 u40 40),(R (R Z644 u5 5) u45 45)⟩,⟨Z1347,(R (R Z4748 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2265,Z5545,Z2265,Z2265⟩,⟨Z3075,(R Z6915 u6 6),Z3075,Z3075⟩⟩,⟨⟨(R Z798 u8 8),Z4118,(R Z7802 u40 40),(R Z798 u8 8)⟩,⟨(R u94 Z1534 94),(R (R Z4858 u8 8) u72 72),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2466,(R Z6040 u6 6),Z2466,Z2466⟩,⟨Z3259,(R Z7017 u6 6),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z182,Z3462,Z7211,Z182⟩,⟨Z1028,Z4464,Z1028,Z1028⟩,⟨(R Z1817 u103 103),(R Z5051 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2671,(R Z6722 u6 6),Z2671,Z2671⟩⟩,⟨⟨(R u27 Z518 27),Z3753,Z7399,(R u27 Z518 27)⟩,⟨Z1183,Z4650,Z1183,Z1183⟩,⟨Z2198,Z5319,Z2198,Z2198⟩,⟨(R u57 Z2924 57),Z6827,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u110 Z704 110),(R (R Z3992 u8 8) u72 72),Z7573,(R u110 Z704 110)⟩,⟨(R u91 Z1385 91),(R (R Z4770 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2317 101),Z5771,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3118 57),(R Z6934 u6 6),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z827 u72 72),Z4182,(R Z7847 u54 54),(R Z827 u72 72)⟩,⟨(R u94 Z1552 94),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2486,(R Z6084 u6 6),Z2486,Z2486⟩,⟨Z3276,Z7038,Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3281,Z7051,(R u1 Z10 1)⟩,⟨(R u65 Z859 65),Z4198,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1560 27),(R (R Z4891 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2523 121),(R Z6094 u6 6),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z190 u72 72),Z3472,Z7220,(R Z190 u72 72)⟩,⟨Z1033,Z4478,Z1033,Z1033⟩,⟨Z1826,Z5071,Z1826,Z1826⟩,⟨Z2677,(R (R Z6728 u6 6) u54 54),Z2677,Z2677⟩⟩,⟨⟨(R u91 Z546 91),Z3758,Z7411,(R u91 Z546 91)⟩,⟨Z1193,Z4666,Z1193,Z1193⟩,⟨Z2217,Z5330,Z2217,Z2217⟩,⟨(R u121 Z2933 121),(R Z6853 u54 54),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4002 u8 8) u72 72),(R Z7607 u40 40),(R u94 Z709 94)⟩,⟨(R u91 Z1391 91),(R (R Z4778 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 Z2359 110),(R Z5783 u120 120),(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨(R u121 Z3143 121),(R Z6942 u6 6),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3309,Z7088,(R u65 Z32 65)⟩,⟨Z918,Z4270,Z918,Z918⟩,⟨(R u91 Z1598 91),Z4928,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2589,(R Z6340 u54 54),Z2589,Z2589⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3547,(R Z7268 u40 40),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1072,(R Z4538 u120 120),Z1072,Z1072⟩,⟨Z1864,Z5135,Z1864,Z1864⟩,⟨(R u101 Z2734 101),(R Z6756 u40 40),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z590,Z3820,(R Z7458 u54 54),Z590⟩,⟨Z1219,Z4704,Z1219,Z1219⟩,⟨Z2235,Z5405,Z2235,Z2235⟩,⟨(R u57 Z2950 57),Z6880,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z751,(R (R (R Z4034 u8 8) u72 72) u120 120),(R Z7666 u40 40),Z751⟩,⟨(R u91 Z1423 91),(R (R Z4799 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2392,Z5851,Z2392,Z2392⟩,⟨(R u110 (R u94 Z3194 94) 110),(R (R Z6963 u6 6) u40 40),(R u110 (R u94 Z3194 94) 110),(R u110 (R u94 Z3194 94) 110)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3352,(R Z7148 u40 40),(R Z87 u98 98)⟩,⟨(R u91 Z967 91),Z4386,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u94 Z1646 94),Z4984,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2641,(R Z6614 u40 40),Z2641,Z2641⟩⟩,⟨⟨Z459,Z3614,Z7300,Z459⟩,⟨Z1127,Z4584,Z1127,Z1127⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z5185,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2806,Z6784,Z2806,Z2806⟩⟩,⟨⟨Z612,Z3862,(R Z7487 u54 54),Z612⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4736 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2254,Z5478,Z2254,Z2254⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6900 u6 6),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z776,Z4086,(R Z7772 u40 40),Z776⟩,⟨(R u94 Z1482 94),(R (R Z4823 u8 8) u72 72),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2434 u103 103),Z5974,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3236,(R Z7004 u6 6),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z161,Z3432,Z7188,Z161⟩,⟨Z1012,Z4438,Z1012,Z1012⟩,⟨Z1773,Z5033,Z1773,Z1773⟩,⟨Z2658,Z6700,Z2658,Z2658⟩⟩,⟨⟨Z499,Z3704,Z7366,Z499⟩,⟨Z1148,Z4622,Z1148,Z1148⟩,⟨(R u110 Z2156 110),Z5276,(R u110 Z2156 110),(R u110 Z2156 110)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6810 u40 40),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z665,Z3886,Z7548,Z665⟩,⟨(R u27 Z1363 27),(R (R Z4753 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2270,(R Z5713 u120 120),Z2270,Z2270⟩,⟨Z3095,(R Z6920 u6 6),Z3095,Z3095⟩⟩,⟨⟨Z804,Z4146,(R Z7813 u40 40),Z804⟩,⟨(R u94 Z1539 94),(R (R (R Z4864 u8 8) u72 72) u120 120),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2471,(R Z6050 u6 6),Z2471,Z2471⟩,⟨Z3265,(R Z7027 u6 6),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3288,Z7061,(R u65 Z20 65)⟩,⟨(R u65 Z872 65),Z4218,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1570 27),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2537,Z6102,Z2537,Z2537⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3493,(R Z7230 u40 40),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1037,(R Z4500 u120 120),Z1037,Z1037⟩,⟨(R u34 Z1833 34),Z5079,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2687,Z6733,Z2687,Z2687⟩⟩,⟨⟨(R u91 Z555 91),Z3776,Z7421,(R u91 Z555 91)⟩,⟨Z1197,Z4676,Z1197,Z1197⟩,⟨Z2222,Z5375,Z2222,Z2222⟩,⟨(R u121 Z2938 121),(R Z6859 u40 40),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u110 (R u94 Z713 94) 110),(R (R Z4010 u8 8) u72 72),(R Z7624 u54 54),(R u110 (R u94 Z713 94) 110)⟩,⟨(R u27 Z1395 27),(R (R Z4783 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 Z2367 110),Z5820,(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨Z3155,(R Z6946 u6 6),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3314 u120 120),Z7100,(R u1 Z37 1)⟩,⟨Z929,(R Z4300 u120 120),Z929,Z929⟩,⟨Z1626,Z4945,Z1626,Z1626⟩,⟨(R Z2593 u98 98),Z6388,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3564,(R Z7275 u54 54),(R (R Z348 u72 72) u103 103)⟩,⟨Z1086,Z4546,Z1086,Z1086⟩,⟨(R Z1868 u98 98),Z5152,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u101 Z2742 101),(R Z6761 u54 54),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z596,Z3824,(R (R Z7465 u40 40) u54 54),Z596⟩,⟨(R Z1227 u8 8),(R Z4712 u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2240,(R Z5413 u120 120),Z2240,Z2240⟩,⟨(R u57 Z2956 57),(R Z6885 u6 6),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z759,(R (R Z4042 u8 8) u72 72),Z7671,Z759⟩,⟨(R u91 Z1427 91),(R (R Z4804 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z5857 u120 120),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨(R u110 Z3198 110),(R (R Z6968 u6 6) u54 54),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3359,(R Z7155 u54 54),(R u1 Z92 1)⟩,⟨(R u91 Z977 91),Z4394,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1650,Z5013,Z1650,Z1650⟩,⟨Z2646,(R (R Z6619 u40 40) u54 54),Z2646,Z2646⟩⟩,⟨⟨Z472,Z3632,Z7305,Z472⟩,⟨Z1131,Z4594,Z1131,Z1131⟩,⟨(R u121 Z2093 121),Z5190,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2824,Z6789,Z2824,Z2824⟩⟩,⟨⟨Z616,Z3868,Z7507,Z616⟩,⟨Z1321,(R (R Z4740 u8 8) u72 72),Z1321,Z1321⟩,⟨Z2258,Z5496,Z2258,Z2258⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6905 u6 6),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z781,Z4102,Z7778,Z781⟩,⟨Z1499,(R (R Z4842 u8 8) u72 72),Z1499,Z1499⟩,⟨Z2445,Z6004,Z2445,Z2445⟩,⟨Z3245,(R Z7008 u6 6),Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z165,Z3441,Z7197,Z165⟩,⟨Z1016,Z4450,Z1016,Z1016⟩,⟨Z1799,Z5039,Z1799,Z1799⟩,⟨Z2662,(R Z6713 u6 6),Z2662,Z2662⟩⟩,⟨⟨Z506,Z3719,(R Z7373 u40 40),Z506⟩,⟨Z1164,(R Z4634 u120 120),Z1164,Z1164⟩,⟨Z2170,Z5305,Z2170,Z2170⟩,⟨Z2868,Z6816,Z2868,Z2868⟩⟩,⟨⟨Z670,(R (R Z3978 u8 8) u72 72),Z7557,Z670⟩,⟨(R u91 Z1378 91),(R (R Z4759 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2275,Z5737,Z2275,Z2275⟩,⟨Z3100,(R Z6927 u6 6),Z3100,Z3100⟩⟩,⟨⟨Z813,Z4158,(R Z7817 u40 40),Z813⟩,⟨(R u94 Z1543 94),(R (R Z4873 u8 8) u72 72),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u110 Z2475 110),(R Z6066 u6 6),(R u110 Z2475 110),(R u110 Z2475 110)⟩,⟨Z3269,(R (R Z7031 u6 6) u54 54),Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3293,Z7073,(R u65 Z24 65)⟩,⟨Z894,(R Z4238 u120 120),Z894,Z894⟩,⟨(R u91 Z1584 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2563 u54 54),(R Z6202 u40 40),(R Z2563 u54 54),(R Z2563 u54 54)⟩⟩,⟨⟨(R Z294 u72 72),Z3512,(R Z7235 u54 54),(R Z294 u72 72)⟩,⟨Z1041,Z4518,Z1041,Z1041⟩,⟨Z1850,Z5085,Z1850,Z1850⟩,⟨(R Z2694 u120 120),Z6744,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z565,Z3786,Z7429,Z565⟩,⟨Z1201,Z4684,Z1201,Z1201⟩,⟨Z2227,Z5379,Z2227,Z2227⟩,⟨(R u121 Z2942 121),Z6864,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u110 (R u94 Z717 94) 110),(R (R Z4018 u8 8) u72 72),(R Z7657 u54 54),(R u110 (R u94 Z717 94) 110)⟩,⟨(R u27 Z1399 27),(R (R Z4788 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 (R Z2376 u102 102) 110),Z5831,(R u110 (R Z2376 u102 102) 110),(R u110 (R Z2376 u102 102) 110)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u54 54),(R Z6952 u6 6),(R (R (R Z3182 u30 30) u46 46) u54 54),(R (R (R Z3182 u30 30) u46 46) u54 54)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3319,Z7113,(R u34 (R u1 Z44 1) 34)⟩,⟨Z933,Z4312,Z933,Z933⟩,⟨Z1631,Z4959,Z1631,Z1631⟩,⟨Z2619,(R Z6570 u40 40),Z2619,Z2619⟩⟩,⟨⟨Z406,Z3572,Z7285,Z406⟩,⟨Z1093,Z4558,Z1093,Z1093⟩,⟨(R u101 Z1899 101),Z5163,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2784,Z6766,Z2784,Z2784⟩⟩,⟨⟨Z604,Z3830,(R Z7471 u54 54),Z604⟩,⟨(R Z1248 u72 72),(R Z4720 u120 120),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2244,Z5445,Z2244,Z2244⟩,⟨(R u121 Z2976 121),(R Z6889 u6 6),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z765,Z4062,Z7680,Z765⟩,⟨Z1447,(R (R (R Z4809 u8 8) u72 72) u120 120),Z1447,Z1447⟩,⟨Z2415,(R Z5869 u120 120),Z2415,Z2415⟩,⟨(R u94 Z3202 94),(R Z6975 u6 6),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3386,(R Z7170 u54 54),(R u65 Z117 65)⟩,⟨Z989,(R Z4406 u120 120),Z989,Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5018,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2650,(R Z6642 u54 54),Z2650,Z2650⟩⟩,⟨⟨Z481,Z3639,Z7316,Z481⟩,⟨(R u94 Z1135 94),Z4604,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u121 Z2106 121),Z5201,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2831 u39 39),Z6794,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z624,Z3876,(R Z7536 u54 54),Z624⟩,⟨Z1331,(R (R Z4744 u8 8) u72 72),Z1331,Z1331⟩,⟨Z2262,Z5506,Z2262,Z2262⟩,⟨Z3069,(R Z6912 u6 6),Z3069,Z3069⟩⟩,⟨⟨Z789,Z4110,(R Z7799 u40 40),Z789⟩,⟨(R u94 Z1530 94),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u110 Z2463 110),(R Z6034 u6 6),(R u110 Z2463 110),(R u110 Z2463 110)⟩,⟨Z3252,(R (R (R Z7013 u6 6) u40 40) u54 54),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z176,Z3447,Z7203,Z176⟩,⟨Z1025,Z4458,Z1025,Z1025⟩,⟨(R Z1813 u103 103),Z5044,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2666,(R Z6717 u6 6),Z2666,Z2666⟩⟩,⟨⟨Z510,Z3729,(R Z7389 u54 54),Z510⟩,⟨Z1180,Z4644,Z1180,Z1180⟩,⟨Z2193,Z5315,Z2193,Z2193⟩,⟨(R Z2884 u40 40),Z6824,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u110 Z701 110),(R (R Z3986 u8 8) u72 72),(R Z7565 u54 54),(R u110 Z701 110)⟩,⟨(R u91 Z1382 91),(R (R Z4766 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z5759,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3105,(R Z6931 u6 6),Z3105,Z3105⟩⟩,⟨⟨Z822,(R Z4176 u120 120),(R Z7831 u54 54),Z822⟩,⟨(R u94 Z1549 94),(R (R Z4880 u8 8) u72 72),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2479,(R Z6074 u6 6),Z2479,Z2479⟩,⟨Z3273,(R (R Z7035 u6 6) u54 54),Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3300,Z7078,(R u65 Z28 65)⟩,⟨Z904,Z4246,Z904,Z904⟩,⟨(R u91 Z1591 91),Z4915,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2578,(R Z6318 u40 40),Z2578,Z2578⟩⟩,⟨⟨(R Z298 u102 102),Z3522,(R Z7262 u54 54),(R Z298 u102 102)⟩,⟨(R (R Z1067 u5 5) u53 53),Z4526,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1854,Z5128,Z1854,Z1854⟩,⟨(R Z2698 u120 120),Z6750,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z580,Z3795,Z7433,Z580⟩,⟨Z1208,(R Z4694 u120 120),Z1208,Z1208⟩,⟨Z2231,(R Z5399 u120 120),Z2231,Z2231⟩,⟨Z2946,(R Z6875 u54 54),Z2946,Z2946⟩⟩,⟨⟨Z733,(R (R Z4026 u8 8) u72 72),(R Z7662 u40 40),Z733⟩,⟨(R u27 Z1403 27),(R (R Z4792 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u110 (R Z2381 u102 102) 110),(R Z5847 u120 120),(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,⟨(R u110 Z3187 110),(R Z6957 u6 6),(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3337,(R Z7137 u40 40),(R u65 Z64 65)⟩,⟨(R u27 Z941 27),Z4358,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1641,Z4972,Z1641,Z1641⟩,⟨Z2626,Z6598,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z441 65),Z3591,Z7294,(R u65 Z441 65)⟩,⟨(R u94 Z1123 94),Z4570,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5171,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6775,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z608,Z3858,Z7481,Z608⟩,⟨(R (R Z1253 u72 72) u120 120),Z4732,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2250,Z5453,Z2250,Z2250⟩,⟨(R u121 Z2980 121),(R Z6896 u6 6),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z772,Z4074,(R Z7685 u54 54),Z772⟩,⟨(R Z1470 u30 30),(R (R Z4814 u8 8) u72 72),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2429 u103 103),(R Z5956 u6 6),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3219,(R Z6980 u6 6),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3413,(R Z7180 u40 40),(R u65 Z127 65)⟩,⟨Z1005,Z4426,Z1005,Z1005⟩,⟨(R u38 (R u34 Z1724 34) 38),Z5026,(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,⟨Z2654,Z6684,Z2654,Z2654⟩⟩,⟨⟨Z489,Z3645,Z7336,Z489⟩,⟨(R u94 Z1139 94),Z4614,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R Z2140 u46 46),Z5233,(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨Z2850,(R Z6803 u54 54),Z2850,Z2850⟩⟩,⟨⟨Z645,Z3881,(R (R Z7543 u40 40) u54 54),Z645⟩,⟨(R u94 Z1350 94),(R (R Z4749 u8 8) u72 72),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2266,(R Z5547 u120 120),Z2266,Z2266⟩,⟨Z3076,(R Z6916 u6 6),Z3076,Z3076⟩⟩,⟨⟨(R Z799 u8 8),Z4120,(R Z7808 u40 40),(R Z799 u8 8)⟩,⟨(R u94 Z1535 94),(R (R Z4860 u8 8) u72 72),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2467,(R Z6042 u6 6),Z2467,Z2467⟩,⟨Z3260,(R Z7018 u6 6),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z183,Z3463,(R Z7212 u54 54),Z183⟩,⟨Z1029,Z4466,Z1029,Z1029⟩,⟨Z1818,(R Z5053 u120 120),Z1818,Z1818⟩,⟨Z2672,(R (R Z6723 u6 6) u40 40),Z2672,Z2672⟩⟩,⟨⟨(R u27 Z522 27),Z3754,(R Z7403 u40 40),(R u27 Z522 27)⟩,⟨Z1184,Z4652,Z1184,Z1184⟩,⟨Z2201,Z5321,Z2201,Z2201⟩,⟨(R u57 Z2929 57),Z6828,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z3994 u8 8) u72 72),Z7574,(R u94 Z705 94)⟩,⟨(R u91 Z1387 91),(R (R Z4774 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2320 101),Z5774,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3132 121),(R Z6937 u6 6),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4184,Z7848,(R Z828 u72 72)⟩,⟨Z1553,(R (R Z4886 u8 8) u72 72),Z1553,Z1553⟩,⟨Z2488,(R Z6086 u6 6),Z2488,Z2488⟩,⟨Z3277,(R Z7045 u40 40),Z3277,Z3277⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33793 ok33793)
