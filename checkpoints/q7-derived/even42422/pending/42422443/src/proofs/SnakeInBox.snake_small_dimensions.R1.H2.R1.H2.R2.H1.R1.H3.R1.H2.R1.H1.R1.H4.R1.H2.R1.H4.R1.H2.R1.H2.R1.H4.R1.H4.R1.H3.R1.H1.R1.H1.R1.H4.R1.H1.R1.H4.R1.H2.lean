import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s33351 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 792723700679311396) (lf 57349)) (node (lf 125905692598437) (lf 1135032460087623780) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575611) (lf 1071955127135223822) (lf 12953575611) (lf 12953575611)) (node (lf 69826572574827) (lf 693631314603229196) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9740061028098481635332) (lf 878297595049787416) (lf 130855037943876) (lf 9740061028098481635332)) (node (lf 59926672416781) (lf 9150422815860589019164) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490495625) (lf 130853897093152) (lf 13490495625) (lf 13490495625)) (node (lf 16980582645) (lf 8781316789903305113614) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403111059) (lf 954870335466537012) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526737) (lf 8412499018511429255212) (lf 97318524526737) (lf 97318524526737)) (node (lf 1108003719927611542) (lf 8590909532) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70927023743041) (lf 1071938082556870676) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 981886983952621714) (lf 774702708455473176) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543145) (lf 9298239987019668127816) (lf 4362543145) (lf 4362543145)) (node (lf 13134604253569890156580) (lf 882780298318970888) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457327) (lf 882790197950447642) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597575) (lf 3482023) (lf 11006607396) (lf 1597575)) (node (lf 6912598055) (lf 8855337958876459368472) (lf 6912598055) (lf 6912598055)) (node (lf 70922862534689) (lf 891794098066341908) (lf 70922862534689) (lf 70922862534689)) (node (lf 132507192058031) (lf 738667310877016076) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 122891) (lf 1080971123422527516) (lf 13288603718) (lf 122891)) (node (lf 130304007577765) (lf 9372026939125384740892) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 1062947929356861476) (lf 7449731143) (lf 7449731143)) (node (lf 2089207) (lf 7231862345302922264590) (lf 2089207) (lf 2089207))) (node (node (lf 6641530511650192507012) (lf 963877535526600768) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607889) (lf 8855337969871575646252) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711753881) (lf 16577839214) (lf 16711753881) (lf 16711753881)) (node (lf 3211529) (lf 882786896999645204) (lf 3211529) (lf 3211529))) (node (node (lf 86321998758028) (lf 954848892573876252) (lf 86321998758028) (lf 86321998758028)) (node (lf 1531963) (lf 792708304630841352) (lf 1531963) (lf 1531963)) (node (lf 13208400242012121219110) (lf 792708307516522504) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3522871) (lf 10335813658) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 8781532981377116962864) (lf 9463472261)) (node (lf 31339370061861) (lf 8412471988117571960860) (lf 31339370061861) (lf 31339370061861)) (node (lf 55531042054213) (lf 738675004706947098) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507192107185) (lf 8707745985290935238668) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9961593105863866925062) (lf 878300894658461736) (lf 1071986461069115486) (lf 9961593105863866925062)) (node (lf 11879702695) (lf 8855337962174994251806) (lf 11879702695) (lf 11879702695)) (node (lf 1974417) (lf 107760126230596) (lf 1974417) (lf 1974417)) (node (lf 17114833147) (lf 891790797719519246) (lf 17114833147) (lf 17114833147))) (node (node (lf 14429708439) (lf 1144024269602144328) (lf 14429708439) (lf 14429708439)) (node (lf 11363716797751741530148) (lf 9372026947921477763116) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 51133398294557) (lf 8707493781512778776584) (lf 51133398294557) (lf 51133398294557)) (node (lf 3358995) (lf 1062930883168419860) (lf 3358995) (lf 3358995))) (node (node (lf 104464276177038) (lf 1134999474738790440) (lf 104464276177038) (lf 104464276177038)) (node (lf 16980123835) (lf 135798813884424) (lf 16980123835) (lf 16980123835)) (node (lf 15906726115) (lf 74773099675656) (lf 15906726115) (lf 15906726115)) (node (lf 3227975) (lf 1062946276330831904) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543626759) (lf 94567664214060) (lf 891820484533469252) (lf 1543626759)) (node (lf 792726454291169416) (lf 9371720694350722990108) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8486466157489772093634) (lf 108856349188128) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2056371) (lf 76974404648972) (lf 2056371) (lf 2056371))) (node (node (lf 97316511015049) (lf 1116999921515298860) (lf 97316511015049) (lf 97316511015049)) (node (lf 26941189365801) (lf 7379562412976084877352) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308438262509879364) (lf 13288128563) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 14020088513050675347548) (lf 6493947549655459119124) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269787) (lf 1135032463510175844) (lf 1269787) (lf 1269787)) (node (lf 2023609) (lf 9298059838636526469184) (lf 2023609) (lf 2023609)) (node (lf 7181475939) (lf 7231790284410349322248) (lf 7181475939) (lf 7181475939)) (node (lf 3211553) (lf 738675007458410522) (lf 3211553) (lf 3211553))) (node (node (lf 15235080355) (lf 900825488254632000) (lf 15235080355) (lf 15235080355)) (node (lf 1135012671697354924) (lf 16577036300) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 13429788193594314407980) (lf 5682263784414951669772) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3424599) (lf 753696) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286727) (lf 3195245) (lf 7305793448880598712356) (lf 286727)) (node (lf 125906229436549) (lf 1135043455203901560) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819325103) (lf 693635709898276884) (lf 12819325103) (lf 12819325103)) (node (lf 69826572574767) (lf 8781343810401557757964) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9740205152083657170948) (lf 954870333587488792) (lf 1071964472044535876) (lf 9740205152083657170948)) (node (lf 11879686309) (lf 8412580074508629049372) (lf 11879686309) (lf 11879686309)) (node (lf 647179) (lf 792723697793630244) (lf 647179) (lf 647179)) (node (lf 16980549861) (lf 7231817309306648477710) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 1135014320561684532) (lf 1220629) (lf 1220629)) (node (lf 132503030849705) (lf 9371756731943835041836) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761481) (lf 2023518) (lf 1761481) (lf 1761481)) (node (lf 70926621089857) (lf 7305649324896429572116) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 51129505521691) (lf 1080947483117223960) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639529) (lf 9372081006510169096264) (lf 8120639529) (lf 8120639529)) (node (lf 134706081079493) (lf 9127067656) (lf 134706081079493) (lf 134706081079493)) (node (lf 3309873) (lf 8707755000186771390490) (lf 3309873) (lf 3309873)))) (node (node (node (lf 873787397950718084) (lf 3473779) (lf 11006623780) (lf 873787397950718084)) (node (lf 11342766215) (lf 9372026936926361485336) (lf 11342766215) (lf 11342766215)) (node (lf 12953526449) (lf 98416223567892) (lf 12953526449) (lf 12953526449)) (node (lf 140203773452463) (lf 738667313292935180) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1206988890263601156) (lf 1135014318951071772) (lf 770140) (lf 1206988890263601156)) (node (lf 11611185293) (lf 6346436652957855711262) (lf 11611185293) (lf 11611185293)) (node (lf 7449731087) (lf 90168544387108) (lf 7449731087) (lf 7449731087)) (node (lf 1693423836756623476) (lf 8707601871202370748430) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 7822230220957683957892) (lf 1116999922857476160) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855301943827497287824) (lf 9298113870836938735660) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6241869907) (lf 2023552) (lf 6241869907) (lf 6241869907)) (node (lf 3178765) (lf 8781532965983954173972) (lf 3178765) (lf 3178765))) (node (node (lf 52229017165851) (lf 1134992877669023772) (lf 52229017165851) (lf 52229017165851)) (node (lf 1414197357163462682) (lf 74774777397256) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 131407143297191) (lf 7305793433487435923464) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473723) (lf 882795691481792544) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 8781541988576371720240) (lf 10000375941)) (node (lf 10920688686960707141640) (lf 9297915703657241051164) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 125907571875973) (lf 135800021549082) (lf 125907571875973) (lf 125907571875973)) (node (lf 811091) (lf 108861046964236) (lf 811091) (lf 811091))) (node (node (lf 96216999387271) (lf 1026927928699289640) (lf 15972958318) (lf 96216999387271)) (node (lf 97318524477583) (lf 9298239963929923944478) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698586323) (lf 135802840137796) (lf 14698586323) (lf 14698586323)) (node (lf 17114816747) (lf 891790800135438350) (lf 17114816747) (lf 17114816747))) (node (node (lf 18143619768329) (lf 1080980471888609364) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622741) (lf 7379535394676855488558) (lf 12416622741) (lf 12416622741)) (node (lf 1567320846287716380) (lf 6493893499862860808200) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3277077) (lf 130851816718356) (lf 3277077) (lf 3277077))) (node (node (lf 10625612834976808796184) (lf 900814493138354220) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 16980074669) (lf 1112473779751305228) (lf 16980074669) (lf 16980074669)) (node (lf 16846282987) (lf 74775381377032) (lf 16846282987) (lf 16846282987)) (node (lf 3162443) (lf 107758448312352) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10134560903) (lf 109964250185800) (lf 8781541999571487998020) (lf 10134560903)) (node (lf 11745468579) (lf 7822203199355556839452) (lf 11745468579) (lf 11745468579)) (node (lf 1646665) (lf 7986708512) (lf 1646665) (lf 1646665)) (node (lf 9224480056518695862450) (lf 8781713105571002810380) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9731940489) (lf 878307492130979886) (lf 9731940489) (lf 9731940489)) (node (lf 62125695688745) (lf 9150449844055423057960) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916741) (lf 135802974634054) (lf 14295916741) (lf 14295916741)) (node (lf 2089087) (lf 693635712783958036) (lf 2089087) (lf 2089087))) (node (node (lf 85232590831888008332066826) (lf 1135033563021803622) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564839) (lf 9371900858127027437632) (lf 1564839) (lf 1564839)) (node (lf 15504023779) (lf 81372987424776) (lf 15504023779) (lf 15504023779)) (node (lf 3457315) (lf 738675009874329626) (lf 3457315) (lf 3457315))) (node (node (lf 29140078370853) (lf 1135012668878323776) (lf 29140078370853) (lf 29140078370853)) (node (lf 1135012671294636188) (lf 98415686975500) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 139104127639781) (lf 7231790286609372577804) (lf 139104127639781) (lf 139104127639781)) (node (lf 3277149) (lf 770080) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 548883) (lf 3342701) (lf 8707745998485074772004) (lf 548883)) (node (lf 8412526037914533249156) (lf 8855193843688383250456) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 806234503185203220) (lf 17114325167) (lf 17114325167)) (node (lf 69826438291503) (lf 882782497342226444) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 92919001391241) (lf 1135014318682636312) (lf 1071965570348056646) (lf 92919001391241)) (node (lf 1417381) (lf 9150539909450900865052) (lf 1417381) (lf 1417381)) (node (lf 1794255) (lf 98417297293348) (lf 1794255) (lf 1794255)) (node (lf 16443547829) (lf 738668406630514702) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801187861) (lf 954870335869190202) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766697) (lf 9150422824656682041388) (lf 106114751766697) (lf 106114751766697)) (node (lf 1745097) (lf 12013535326) (lf 1745097) (lf 1745097)) (node (lf 3195139) (lf 8781388850795878055956) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 711654512695427100) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622745) (lf 9298276037806919712880) (lf 12416622745) (lf 12416622745)) (node (lf 1099008066820260036) (lf 738665111853760520) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424565) (lf 1062934181703286810) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 129753378816036) (lf 2483101701)) (node (lf 11745419399) (lf 8412426952121298173980) (lf 11745419399) (lf 11745419399)) (node (lf 581699) (lf 1062947928283119636) (lf 581699) (lf 581699)) (node (lf 9372022478413690945710) (lf 792710506539778060) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 774704907479523460) (lf 878307491057238046) (lf 15972810844) (lf 774704907479523460)) (node (lf 1433647) (lf 7822194193255813709854) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 135801497960496) (lf 16040714439) (lf 16040714439)) (node (lf 136905708437688) (lf 7305703364793423233038) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5838675991) (lf 963880284506996808) (lf 5838675991) (lf 5838675991)) (node (lf 483379) (lf 8486529189186280128556) (lf 483379) (lf 483379)) (node (lf 8255168603) (lf 630578716770140168) (lf 8255168603) (lf 8255168603)) (node (lf 3293453) (lf 8707754996888236507156) (lf 3293453) (lf 3293453))) (node (node (lf 52228882915343) (lf 783713206245113886) (lf 52228882915343) (lf 52228882915343)) (node (lf 1532059) (lf 74774777413640) (lf 1532059) (lf 1532059)) (node (lf 1108016365720617126) (lf 8707745983091911983112) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3547567) (lf 11006148640) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 1071953475720151088) (lf 13221666949)) (node (lf 92919941079177) (lf 6862963500321660567580) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670170696942895236) (lf 1112519960179884058) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2007267) (lf 76972122931212) (lf 2007267) (lf 2007267))) (node (node (lf 783713206245908614) (lf 1135014319756378152) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16040452263) (lf 7379472340983537303592) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 1112518863486812228) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372081034554964132026) (lf 78073916276750) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 84122774184073) (lf 1026938375871692886) (lf 84122774184073) (lf 84122774184073)) (node (lf 16443154581) (lf 8855301945472603127860) (lf 16443154581) (lf 16443154581)) (node (lf 69825364418591) (lf 78074452492296) (lf 69825364418591) (lf 69825364418591)) (node (lf 3424537) (lf 1071938083765469204) (lf 3424537) (lf 3424537))) (node (node (lf 1297071879269613592) (lf 1035922481959714860) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 16980123829) (lf 1112485874379390988) (lf 16980123829) (lf 16980123829)) (node (lf 1941613) (lf 74775381393416) (lf 1941613) (lf 1941613)) (node (lf 3293515) (lf 107760730013728) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208351879) (lf 126456924602470) (lf 1062957271447470148) (lf 11208351879)) (node (lf 102266259734690) (lf 9150368772665060474908) (lf 102266259734690) (lf 102266259734690)) (node (lf 13490512069) (lf 7986724896) (lf 13490512069) (lf 13490512069)) (node (lf 8121131093) (lf 666610812324053006) (lf 8121131093) (lf 8121131093))) (node (node (lf 1204243) (lf 1035935128356700206) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 9371846801737359360040) (lf 62126769446957) (lf 62126769446957)) (node (lf 16443416725) (lf 974940) (lf 16443416725) (lf 16443416725)) (node (lf 1148555360443678910) (lf 738671705165398036) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 87421711769747) (lf 1144046259834699888) (lf 87421711769747) (lf 87421711769747)) (node (lf 2023591) (lf 9298276011418640646208) (lf 2023591) (lf 2023591)) (node (lf 8634112179769926238370) (lf 6493947543058389352456) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309863) (lf 792718203121172506) (lf 3309863) (lf 3309863))) (node (node (lf 55528894341157) (lf 1135017066924834888) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 135799215751182) (lf 4362592287) (lf 4362592287)) (node (lf 139104396091565) (lf 81373255860236) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211615) (lf 15838576672) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 108862657576996) (lf 1335429)) (node (lf 2751782947) (lf 9371729699350954491928) (lf 2751782947) (lf 2751782947)) (node (lf 35738356162593) (lf 882786895388893204) (lf 35738356162593) (lf 35738356162593)) (node (lf 110621361578709332299202606) (lf 9395503116) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7379454317793297612932) (lf 878300893853155356) (lf 1071965570348073030) (lf 7379454317793297612932)) (node (lf 1941677) (lf 9371972895929856196636) (lf 1941677) (lf 1941677)) (node (lf 1925339) (lf 11006271524) (lf 1925339) (lf 1925339)) (node (lf 1040503) (lf 78071499849742) (lf 1040503) (lf 1040503))) (node (node (lf 83418980840616371656237060) (lf 1135014320964337722) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 132503030833297) (lf 8412580083304722071596) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295834777) (lf 15838666860) (lf 14295834777) (lf 14295834777)) (node (lf 3416479) (lf 792714904452071444) (lf 3416479) (lf 3416479))) (node (node (lf 86322065875085) (lf 810733704497758236) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711688377) (lf 2023475) (lf 16711688377) (lf 16711688377)) (node (lf 9003074083391570215076) (lf 738665114269679624) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359031) (lf 1062934181703303194) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 7305793455477668479024) (lf 4630618117)) (node (lf 1384489) (lf 6420223628153316507676) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 98416223846420) (lf 1630403) (lf 1630403)) (node (lf 70926084202545) (lf 792710508821479436) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 94568470126724) (lf 1116999920575774750) (lf 130850474541148) (lf 94568470126724)) (node (lf 61026184060943) (lf 9371720695450234617886) (lf 61026184060943) (lf 61026184060943)) (node (lf 16174932113) (lf 16577331248) (lf 16174932113) (lf 16174932113)) (node (lf 8389615707) (lf 107761669537806) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893319) (lf 1117002671837872200) (lf 10268893319) (lf 10268893319)) (node (lf 1532083) (lf 9150620983040286703660) (lf 1532083) (lf 1532083)) (node (lf 14698569883) (lf 7305541231908302716936) (lf 14698569883) (lf 14698569883)) (node (lf 3244303) (lf 1062930883168403476) (lf 3244303) (lf 3244303))) (node (node (lf 855771350710796430) (lf 774711504548495400) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16845856923) (lf 16577003528) (lf 16845856923) (lf 16845856923)) (node (lf 8255283307) (lf 108860778528776) (lf 8255283307) (lf 8255283307)) (node (lf 3260741) (lf 891809487940616224) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1006706695) (lf 107212853870620) (lf 129754184122416) (lf 1006706695)) (node (lf 101716168319113) (lf 8412490002516081475612) (lf 101716168319113) (lf 101716168319113)) (node (lf 98530627489893313900199942) (lf 135801497583648) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023651) (lf 76974404632588) (lf 2023651) (lf 2023651))) (node (node (lf 927837191354310790) (lf 878307491996762156) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131403384938639) (lf 9150359772062875484200) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045637) (lf 108857825738803) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727732019293) (lf 8781713106670514438158) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10268876937) (lf 1144031966183538774) (lf 10268876937) (lf 10268876937)) (node (lf 1515699) (lf 9150611983537613340730) (lf 1515699) (lf 1515699)) (node (lf 12913288357382577569822) (lf 5682263782215928414216) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277083) (lf 10335027226) (lf 3277083) (lf 3277083))) (node (node (lf 10699552943005363372067) (lf 1144008873016803372) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12148121757) (lf 98415686680588) (lf 12148121757) (lf 12148121757)) (node (lf 68727060930605) (lf 1062924287440945160) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490133) (lf 1062958370958917664) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7305658333200028598407) (lf 139651064135806) (lf 1062957271447486532) (lf 7305658333200028598407)) (node (lf 128655344124066) (lf 8855247889082935050268) (lf 128655344124066) (lf 128655344124066)) (node (lf 13490512009) (lf 974880) (lf 13490512009) (lf 13490512009)) (node (lf 8389566517) (lf 7305577264003856629774) (lf 8389566517) (lf 8389566517))) (node (node (lf 82814444134824463330082835) (lf 1135014320159031342) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11216124835161333678124) (lf 9298239969427482083368) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12618104422856248672278) (lf 130853897093212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70927023841393) (lf 81370034733076) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 120409073901723) (lf 1144052852273938499) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543157) (lf 9371909869724328706120) (lf 4362543157) (lf 4362543157)) (node (lf 55531981545509) (lf 84671522357256) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457321) (lf 882790195668746266) (lf 3457321) (lf 3457321))) (node (node (lf 88255274414891845003001860) (lf 1135023663994601556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341883) (lf 12013649934) (lf 8523341883) (lf 8523341883)) (node (lf 1135039063399415980) (lf 693631310576697356) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3514795) (lf 129750962896928) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 96768029491236) (lf 155653)) (node (lf 125906229469349) (lf 1117024658647875696) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 98415821193230) (lf 12953575599) (lf 12953575599)) (node (lf 62129856929839) (lf 693631314737446924) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9740205143286557491204) (lf 878300893584719896) (lf 13154385988) (lf 9740205143286557491204)) (node (lf 59926403915789) (lf 9297996768450533867548) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646729) (lf 135805658841120) (lf 1646729) (lf 1646729)) (node (lf 16712114405) (lf 666610818766503950) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161207443) (lf 1026927929504596020) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 9150368781461153497132) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761493) (lf 16576938076) (lf 1761493) (lf 1761493)) (node (lf 70926889590897) (lf 81372450652180) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1286173) (lf 810731505474502680) (lf 1286173) (lf 1286173)) (node (lf 4362543129) (lf 9372026963314640552008) (lf 4362543129) (lf 4362543129)) (node (lf 130307497681093) (lf 891787497707929608) (lf 130307497681093) (lf 130307497681093)) (node (lf 3178801) (lf 891797394789285914) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3359091) (lf 1062939679261425700) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 9371846792941266337816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 70922862469153) (lf 81370034888724) (lf 70922862469153) (lf 70922862469153)) (node (lf 140203907735759) (lf 738667311011233804) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 221195) (lf 1116978477548142603) (lf 8781713137456840015942) (lf 221195)) (node (lf 11879686285) (lf 9298275991627431346204) (lf 11879686285) (lf 11879686285)) (node (lf 5302181903) (lf 1062939679999754276) (lf 5302181903) (lf 5302181903)) (node (lf 2023655) (lf 738668410388643854) (lf 2023655) (lf 2023655))) (node (node (lf 7822122132367603810436) (lf 1026927930309902400) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7084346957107568115856) (lf 9298059827641410191404) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1117010369560772760) (lf 1048627) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 3227913) (lf 882786897133862932) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 1026906486611935260) (lf 1302559) (lf 1302559)) (node (lf 67624193450011) (lf 891787500996575240) (lf 67624193450011) (lf 67624193450011)) (node (lf 13208400238163494748198) (lf 96766150443016) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359035) (lf 8781713113267584204826) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 891809489417191472) (lf 10000343173)) (node (lf 26940786647049) (lf 8486258964412544385052) (lf 26940786647049) (lf 26940786647049)) (node (lf 11953868501719538221060) (lf 792718200235491354) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175194289) (lf 8781532961585907662860) (lf 16175194289) (lf 16175194289))) (node (node (lf 9961593105864873598986) (lf 878307491728326696) (lf 129750962896990) (lf 9961593105864873598986)) (node (lf 12819243183) (lf 9371846796239801221150) (lf 12819243183) (lf 12819243183)) (node (lf 131955221397648) (lf 107758448312371) (lf 131955221397648) (lf 131955221397648)) (node (lf 16980599019) (lf 108861181181966) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 963886881576763476) (lf 14429642887) (lf 14429642887)) (node (lf 11363716797751741530132) (lf 9298276000423524368428) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725718556701) (lf 8781280757807751200776) (lf 68725718556701) (lf 68725718556701)) (node (lf 3522835) (lf 1071938082557378580) (lf 3522835) (lf 3522835))) (node (node (lf 18144022470681) (lf 1144006673993547816) (lf 18144022470681) (lf 18144022470681)) (node (lf 12550840477) (lf 806222408020246540) (lf 12550840477) (lf 12550840477)) (node (lf 16846266603) (lf 9127559176) (lf 16846266603) (lf 16846266603)) (node (lf 3375433) (lf 1071953475719790624) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2617368583) (lf 107213927612460) (lf 891820484667686980) (lf 2617368583)) (node (lf 828755251310133384) (lf 6862972507520915324956) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7896134315035445444742) (lf 135802974158880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859795) (lf 129751768203276) (lf 1859795) (lf 1859795))) (node (node (lf 9731956873) (lf 1135014320024813612) (lf 9731956873) (lf 9731956873)) (node (lf 35737416622125) (lf 7822284270745919422504) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262509879316) (lf 13289021510) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980599021) (lf 7231817312605183361044) (lf 16980599021) (lf 16980599021))) (node (node (lf 32437673631771) (lf 1144039662764933220) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564851) (lf 9371846814931498893376) (lf 1564851) (lf 1564851)) (node (lf 6778806307) (lf 7305577260705321746440) (lf 6778806307) (lf 6778806307)) (node (lf 3244321) (lf 738675007592628250) (lf 3244321) (lf 3244321))) (node (node (lf 1859747) (lf 1026926277821235264) (lf 1859747) (lf 1859747)) (node (lf 1135012671697354908) (lf 1112518859728715788) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 13429788191944845590572) (lf 666609712812425228) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3178845) (lf 129749620588576) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 548871) (lf 3244397) (lf 882795693092667428) (lf 548871)) (node (lf 6641602578041397330052) (lf 1144050654458658936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325087) (lf 81367283269652) (lf 12819325087) (lf 12819325087)) (node (lf 62129856700463) (lf 693631317019148300) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 110511187370119) (lf 1026927927625547800) (lf 108857960136774) (lf 110511187370119)) (node (lf 1450157) (lf 8855301932278463594524) (lf 1450157) (lf 1450157)) (node (lf 876635) (lf 882803944261713956) (lf 876635) (lf 876635)) (node (lf 16980549845) (lf 693632414249074702) (lf 16980549845) (lf 16980549845))) (node (node (lf 29139004497941) (lf 1144021519816441908) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783057) (lf 7822257251347178405932) (lf 106114751783057) (lf 106114751783057)) (node (lf 2040023) (lf 129754385449054) (lf 2040023) (lf 2040023)) (node (lf 14167680482238421401664) (lf 738671708923527188) (lf 14167680482238421401664) (lf 14167680482238421401664))) (node (node (lf 15944730714125) (lf 1116976280136253464) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639513) (lf 9298239993616737894484) (lf 8120639513) (lf 8120639513)) (node (lf 134706081079461) (lf 1062924286098145288) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326257) (lf 891797397205205018) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1089541) (lf 3506547) (lf 1062939679261442084) (lf 1089541)) (node (lf 15503532199) (lf 6346391615862070296604) (lf 15503532199) (lf 15503532199)) (node (lf 106115624272048) (lf 9932529684) (lf 106115624272048) (lf 106115624272048)) (node (lf 9372026984762366017742) (lf 7231916387398939181068) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1206988891270258698) (lf 1144021518205829148) (lf 129749620605020) (lf 1206988891270258698)) (node (lf 15906218149) (lf 8855193846986918133790) (lf 15906218149) (lf 15906218149)) (node (lf 1695943) (lf 96763197677616) (lf 1695943) (lf 1695943)) (node (lf 13872528070710259515448) (lf 8781388847497343172622) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7822230220957885309060) (lf 1135014321366990912) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8855301943827363070096) (lf 9371900847131911159852) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8255152219) (lf 1071986465699643500) (lf 8255152219) (lf 8255152219)) (node (lf 3195149) (lf 882786899415564308) (lf 3195149) (lf 3195149))) (node (node (lf 18144022421519) (lf 1144000076923781148) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564859) (lf 135798813589512) (lf 1564859) (lf 1564859)) (node (lf 1108016365720846534) (lf 882780299929878536) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3522875) (lf 891802890870751264) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 96763332231216) (lf 11074117765)) (node (lf 10920724715757726105608) (lf 9371702679952213475356) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1026937276696404162) (lf 84668703989786) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 111830139851395718072385586) (lf 8707754992490189996044) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 96217938927759) (lf 1035935127954047016) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221927) (lf 9372080983420424912926) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 13154803780) (lf 14698602707) (lf 14698602707)) (node (lf 17114816731) (lf 9530212366) (lf 17114816731) (lf 17114816731))) (node (node (lf 18143619751945) (lf 1117009268907638868) (lf 18143619751945) (lf 18143619751945)) (node (lf 101716973625493) (lf 7379562416274619760686) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492372788973043740) (lf 7231763262812585050120) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3326229) (lf 9933160468) (lf 3326229) (lf 3326229))) (node (node (lf 1297054836638056472) (lf 954857688666898476) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 16980074653) (lf 98415686189068) (lf 16980074653) (lf 16980074653)) (node (lf 1958123) (lf 9127575560) (lf 1958123) (lf 1958123)) (node (lf 3195211) (lf 13153894432) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11208302727) (lf 116561319952468) (lf 891820486949388356) (lf 11208302727)) (node (lf 12550791341) (lf 7895990175650529263644) (lf 12550791341) (lf 12550791341)) (node (lf 40136939708425) (lf 16576643104) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007157) (lf 1062926486464200716) (lf 2007157) (lf 2007157))) (node (node (lf 11879456909) (lf 900827139535339566) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446959) (lf 9298023796645367906344) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916693) (lf 12013256796) (lf 14295916693) (lf 14295916693)) (node (lf 70927023726687) (lf 84672327663636) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 85232590957989897477251082) (lf 1144040762276560998) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564823) (lf 9150666030031676768320) (lf 1564823) (lf 1564823)) (node (lf 15772459235) (lf 8707529810309797806088) (lf 15772459235) (lf 15772459235)) (node (lf 3195173) (lf 7231916395095520575514) (lf 3195173) (lf 3195173))) (node (node (lf 24741763391493) (lf 1144019868133081152) (lf 24741763391493) (lf 24741763391493)) (node (lf 1564735) (lf 76974404853772) (lf 1564735) (lf 1564735)) (node (lf 130307900350637) (lf 7305577262904345001996) (lf 130307900350637) (lf 130307900350637)) (node (lf 3293533) (lf 129749620604960) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 882795695508586532) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 7379472332187444281368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 738671710735466516) (lf 17114325151) (lf 17114325151)) (node (lf 110621361578709332567834702) (lf 891789696731185164) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 6198790635083801870468) (lf 1144021517937393688) (lf 108860241838150) (lf 6198790635083801870468)) (node (lf 11611185293) (lf 9298113862040845713436) (lf 11611185293) (lf 11611185293)) (node (lf 1925327) (lf 90167940186148) (lf 1925327) (lf 1925327)) (node (lf 16443416757) (lf 792711602964267022) (lf 16443416757) (lf 16443416757))) (node (node (lf 83417800140907063963435012) (lf 1026927929907249210) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030833321) (lf 9297996777246626889772) (lf 132503030833321) (lf 132503030833321)) (node (lf 2040021) (lf 16576938078) (lf 2040021) (lf 2040021)) (node (lf 3227907) (lf 738671711339446292) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521685) (lf 756690508969213980) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622837) (lf 9372063014101892137072) (lf 16711622837) (lf 16711622837)) (node (lf 1099008066820260004) (lf 738665111987978248) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3473717) (lf 1071941381092245530) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 130852890460196) (lf 4630585349)) (node (lf 15503581351) (lf 8855148809891132719132) (lf 15503581351) (lf 15503581351)) (node (lf 680003) (lf 1112518860265586708) (lf 680003) (lf 680003)) (node (lf 1974385) (lf 96766418878476) (lf 1974385) (lf 1974385))) (node (node (lf 85771571798148) (lf 900827138461597726) (lf 1048668) (lf 85771571798148)) (node (lf 26941189316623) (lf 8855211861385427648542) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893165199) (lf 11811577904) (lf 13893165199) (lf 13893165199)) (node (lf 2056315) (lf 96766553096206) (lf 2056315) (lf 2056315))) (node (node (lf 5838725143) (lf 1026930679290298440) (lf 5838725143) (lf 5838725143)) (node (lf 417827) (lf 9150611975841031946284) (lf 417827) (lf 417827)) (node (lf 6376087579) (lf 6051162634893771505672) (lf 6376087579) (lf 6376087579)) (node (lf 3326221) (lf 891794098670321684) (lf 3326221) (lf 3326221))) (node (node (lf 52228882882575) (lf 864777999537930270) (lf 52228882882575) (lf 52228882882575)) (node (lf 2056379) (lf 135798813605896) (lf 2056379) (lf 2056379)) (node (lf 9076870067985174806694) (lf 882780302345797640) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178821) (lf 1062939679260966944) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 3178881) (lf 11811930160) (lf 13221798021)) (node (lf 97318121824393) (lf 7379472334386467536924) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630279) (lf 135800021843994) (lf 1630279) (lf 1630279)) (node (lf 2007251) (lf 9395994636) (lf 2007251) (lf 2007251))) (node (node (lf 927828394321764486) (lf 1144021519011135528) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12819226767) (lf 7822194198753371848744) (lf 12819226767) (lf 12819226767)) (node (lf 1744981) (lf 1071964475467087940) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 129751902421006) (lf 2072701) (lf 2072701))) (node (node (lf 10268893333) (lf 1080981571400237142) (lf 10268893333) (lf 10268893333)) (node (lf 134702322458773) (lf 8855337974269622157364) (lf 134702322458773) (lf 134702322458773)) (node (lf 12913288357382577635406) (lf 8707502788712033533960) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3162395) (lf 738675003700281370) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 1080958478233501740) (lf 1335331) (lf 1335331)) (node (lf 12953428125) (lf 882803942651101196) (lf 12953428125) (lf 12953428125)) (node (lf 68726792478821) (lf 129751499767816) (lf 68726792478821) (lf 68726792478821)) (node (lf 3342667) (lf 108857825738784) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355835527) (lf 131954482741360) (lf 1071964470836428868) (lf 13355835527)) (node (lf 128654538801314) (lf 9297942725255005323292) (lf 128654538801314) (lf 128654538801314)) (node (lf 13490512069) (lf 16576659488) (lf 13490512069) (lf 13490512069)) (node (lf 8121131061) (lf 6051198666989325418510) (lf 8121131061) (lf 8121131061))) (node (node (lf 1812111379) (lf 1080959575597277230) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446953) (lf 8412670153098246389800) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098995421161226388) (lf 2023516) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204511772862) (lf 792714901499150356) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 102815008792731) (lf 1135043458626453624) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023575) (lf 9372062987713613070400) (lf 2023575) (lf 2023575)) (node (lf 1876069) (lf 7231817306008113594376) (lf 1876069) (lf 1876069)) (node (lf 3375401) (lf 96767358402586) (lf 3375401) (lf 3375401))) (node (node (lf 88253503491431971867082756) (lf 1144024266179592264) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523358271) (lf 882803942785318926) (lf 8523358271) (lf 8523358271)) (node (lf 139104127590573) (lf 8707529812508821061644) (lf 139104127590573) (lf 139104127590573)) (node (lf 3277151) (lf 15972810784) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 8707755005684329529380) (lf 1597573)) (node (lf 3154452519) (lf 8855301930079440338968) (lf 3154452519) (lf 3154452519)) (node (lf 70922862583857) (lf 882786898811584532) (lf 70922862583857) (lf 70922862583857)) (node (lf 140203907735787) (lf 1062926485121400844) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7379454317793767399558) (lf 878304192388087836) (lf 108860241854534) (lf 7379454317793767399558)) (node (lf 15906218125) (lf 9298194926834138529820) (lf 15906218125) (lf 15906218125)) (node (lf 128657491869890) (lf 12013830180) (lf 128657491869890) (lf 128657491869890)) (node (lf 974951) (lf 9529720846) (lf 974951) (lf 974951))) (node (node (lf 99516071190675) (lf 1144021520219095098) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751733905) (lf 8855301941074556616748) (lf 106114751733905) (lf 106114751733905)) (node (lf 2040009) (lf 16577822828) (lf 2040009) (lf 2040009)) (node (lf 3547567) (lf 792714904586289172) (lf 3547567) (lf 3547567))) (node (node (lf 10537361557) (lf 837755302262030364) (lf 10537361557) (lf 10537361557)) (node (lf 12416524441) (lf 806221308240166920) (lf 12416524441) (lf 12416524441)) (node (lf 1099008066820014244) (lf 7231916385199915925512) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408183) (lf 84670986043418) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3539321) (lf 882802290162434096) (lf 2483200005)) (node (lf 26940786663461) (lf 6862945485923151052828) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728707) (lf 81372451364884) (lf 1728707) (lf 1728707)) (node (lf 70926084186161) (lf 882782498953134092) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1171471) (lf 1135014319085289502) (lf 15838576734) (lf 1171471)) (node (lf 61026049777679) (lf 8855220868584682405918) (lf 61026049777679) (lf 61026049777679)) (node (lf 1974473) (lf 1071953475719815216) (lf 1974473) (lf 1974473)) (node (lf 8389615675) (lf 8707745986390446866446) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671546515) (lf 1135017070347386952) (lf 10671546515) (lf 10671546515)) (node (lf 1466531) (lf 9298194935630231552044) (lf 1466531) (lf 1466531)) (node (lf 16846119067) (lf 630578720796672008) (lf 16846119067) (lf 16846119067)) (node (lf 3260687) (lf 1071938082557362196) (lf 3260687) (lf 3260687))) (node (node (lf 87421510402190) (lf 864783497096069160) (lf 87421510402190) (lf 87421510402190)) (node (lf 12953542837) (lf 1071955126732570632) (lf 12953542837) (lf 12953542837)) (node (lf 7449960547) (lf 8707754990291166740488) (lf 7449960547) (lf 7449960547)) (node (lf 3293509) (lf 96763197653024) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543577607) (lf 107212988088350) (lf 130853695766576) (lf 1543577607)) (node (lf 101716705222793) (lf 8855211860285916020764) (lf 101716705222793) (lf 101716705222793)) (node (lf 98531217785703672605851654) (lf 107756703342624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023603) (lf 9396011020) (lf 2023603) (lf 2023603))) (node (node (lf 79724190736521) (lf 900827139401121836) (lf 79724190736521) (lf 79724190736521)) (node (lf 131404458745999) (lf 9297933724652820332584) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132995510293) (lf 108859637858374) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926889492573) (lf 1062927585975828494) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12416393365) (lf 1035953271707844708) (lf 12416393365) (lf 12416393365)) (node (lf 1564857) (lf 9298185936127558189114) (lf 1564857) (lf 1564857)) (node (lf 12913288357382309134366) (lf 666607513789169672) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3293467) (lf 1062934181702795290) (lf 3293467) (lf 3293467))) (node (node (lf 11208532131) (lf 900822189719748666) (lf 11208532131) (lf 11208532131)) (node (lf 16980025517) (lf 135799082024972) (lf 16980025517) (lf 16980025517)) (node (lf 68726792429613) (lf 1071931486695702536) (lf 68726792429613) (lf 68726792429613)) (node (lf 3539285) (lf 1071965570347876384) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122313) (lf 878287699444989976) (lf 1071964470836445252) (lf 1122313)) (node (lf 1417261) (lf 9371756723147742019612) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 2023456) (lf 13490512009) (lf 13490512009)) (node (lf 7852564565) (lf 666610816350584846) (lf 7852564565) (lf 7852564565))) (node (node (lf 10134659219) (lf 1144021519413788718) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678120) (lf 9372026945722454507560) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12618104419007622332438) (lf 135805658841180) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 70927023841345) (lf 81370168950804) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 837756402579759250) (lf 1144052856904466556) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639465) (lf 9371972920119112007752) (lf 3825639465) (lf 3825639465)) (node (lf 64328745918533) (lf 693629117995892744) (lf 64328745918533) (lf 64328745918533)) (node (lf 3457325) (lf 107762474844186) (lf 3457325) (lf 3457325))) (node (node (lf 88255274414894044026257412) (lf 1144030863249358932) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 9530433550) (lf 4228243487) (lf 4228243487)) (node (lf 1135037413930598572) (lf 6051225687487578062860) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3342691) (lf 130850474541088) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 8707655926492527198244) (lf 286725)) (node (lf 125905424130181) (lf 1135039057157390448) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575583) (lf 78073916481550) (lf 12953575583) (lf 12953575583)) (node (lf 69826572574823) (lf 84671790792716) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9740205152082650513412) (lf 878307490654584856) (lf 8781713136357328388164) (lf 9740205152082650513412)) (node (lf 1351139265060642852) (lf 9371783744745506291740) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 745551) (lf 12013535264) (lf 745551) (lf 745551)) (node (lf 16712114389) (lf 6051225688587089690638) (lf 16712114389) (lf 16712114389))) (node (node (lf 14161240211) (lf 1080971125033140276) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783081) (lf 9297942734051098345516) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711868629) (lf 770099) (lf 16711868629) (lf 16711868629)) (node (lf 70926889590849) (lf 6493992585651732906004) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 18143888236565) (lf 864774701003046936) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120705081) (lf 9298276015816687157320) (lf 8120705081) (lf 8120705081)) (node (lf 130307497681061) (lf 74772964966408) (lf 130307497681061) (lf 130307497681061)) (node (lf 3211569) (lf 891797394923503642) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3391859) (lf 1071946878650384420) (lf 1597587)) (node (lf 11342766243) (lf 9150666008041444212760) (lf 11342766243) (lf 11342766243)) (node (lf 11806208975238511067168) (lf 98416223551508) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 140203907735727) (lf 90169349013516) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1155085) (lf 1116978477548462108) (lf 1062958372301406278) (lf 1155085)) (node (lf 15906250925) (lf 9372062967922403770396) (lf 15906250925) (lf 15906250925)) (node (lf 7449862223) (lf 1112518861339328548) (lf 7449862223) (lf 7449862223)) (node (lf 2023639) (lf 738668410522861582) (lf 2023639) (lf 2023639))) (node (node (lf 7822230220957885309074) (lf 1035935129564659776) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8855234388183685070992) (lf 7896161321232462676012) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1794139) (lf 1466496) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 107762072190996) (lf 3260681) (lf 3260681))) (node (node (lf 18144022454287) (lf 1035913685866692636) (lf 18144022454287) (lf 18144022454287)) (node (lf 1414197357364863026) (lf 74772965122056) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 13208400242012120989734) (lf 8707655911099364409352) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3391803) (lf 1062934183045595162) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 891809489551409200) (lf 11074084997)) (node (lf 31339370061833) (lf 8855193845887406506012) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953940559313576148996) (lf 84668569772058) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175177905) (lf 882782501369053196) (lf 16175177905) (lf 16175177905))) (node (node (lf 81605370723245044522893318) (lf 900827139132686376) (lf 130857722298476) (lf 81605370723245044522893318)) (node (lf 11879702671) (lf 9298185920734395400222) (lf 11879702671) (lf 11879702671)) (node (lf 5839167571) (lf 107764152778820) (lf 5839167571) (lf 5839167571)) (node (lf 16980599003) (lf 8707754993589701623822) (lf 16980599003) (lf 16980599003))) (node (node (lf 7895918115861830975622) (lf 1026937276360065108) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568007182266614972436) (lf 9372062976718496792620) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1567320846287716436) (lf 630578723212591112) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3178773) (lf 81372451160084) (lf 3178773) (lf 3178773))) (node (node (lf 35736342749209) (lf 837764098355052588) (lf 35736342749209) (lf 35736342749209)) (node (lf 16980074677) (lf 806225706555179020) (lf 16980074677) (lf 16980074677)) (node (lf 1941739) (lf 1062924286098636808) (lf 1941739) (lf 1941739)) (node (lf 3408201) (lf 891820483057057824) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4764852231) (lf 107214464483380) (lf 108864805060676) (lf 4764852231)) (node (lf 828759099802173576) (lf 7084333436405832597532) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8486430125394151096454) (lf 6174433312) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859763) (lf 130851279847436) (lf 1859763) (lf 1859763))) (node (node (lf 11879456911) (lf 878300895061114926) (lf 11879456911) (lf 11879456911)) (node (lf 62125695688749) (lf 8412580081105698816040) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308434414017740820) (lf 1062958375723958342) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549869) (lf 7305604288900155785236) (lf 16980549869) (lf 16980549869))) (node (node (lf 32437673615379) (lf 1080990367493259366) (lf 32437673615379) (lf 32437673615379)) (node (lf 1466535) (lf 8855392024062220468288) (lf 1466535) (lf 1466535)) (node (lf 7181492323) (lf 666607517815701512) (lf 7181492323) (lf 7181492323)) (node (lf 3277089) (lf 90170288537626) (lf 3277089) (lf 3277089))) (node (node (lf 1351717) (lf 1080969473349779520) (lf 1351717) (lf 1351717)) (node (lf 1135012671697289372) (lf 1071955127001006092) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 13429788193594314358828) (lf 6051198665889813790732) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3195229) (lf 130849266434080) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 155659) (lf 3260781) (lf 882795693226885156) (lf 155659)) (node (lf 8412526040113757855906) (lf 1144052853481914492) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325179) (lf 98416223059988) (lf 17114325179) (lf 17114325179)) (node (lf 69826438324327) (lf 738667307118886924) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 84122371432581) (lf 1080971123154092056) (lf 13288308806) (lf 84122371432581)) (node (lf 11879686285) (lf 8855337961075482624028) (lf 11879686285) (lf 11879686285)) (node (lf 12175328519692063621130) (lf 891802890870874148) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16980549813) (lf 84671925010446) (lf 16980549813) (lf 16980549813))) (node (node (lf 46731190542357) (lf 878307492936286266) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607919) (lf 7896044227642150830124) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761433) (lf 135805524607070) (lf 1761433) (lf 1761433)) (node (lf 14167680481138641338432) (lf 90169885884436) (lf 14167680481138641338432) (lf 14167680481138641338432))) (node (node (lf 51129237069845) (lf 1134990678645768216) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526453) (lf 9372026969911710318676) (lf 12953526453) (lf 12953526453)) (node (lf 130307497435301) (lf 74775380885512) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375413) (lf 84668704325658) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3539315) (lf 1071946878650400804) (lf 872488965)) (node (lf 11745419427) (lf 6420178592157042720796) (lf 11745419427) (lf 11745419427)) (node (lf 1597507) (lf 12013699092) (lf 1597507) (lf 1597507)) (node (lf 8855513644349823500462) (lf 7305703363693911605260) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887652997285959254020) (lf 878294296917508126) (lf 130849266450524) (lf 9887652997285959254020)) (node (lf 130303739076749) (lf 6420241643651337650206) (lf 130303739076749) (lf 130303739076749)) (node (lf 1958095) (lf 135801497944112) (lf 1958095) (lf 1958095)) (node (lf 1693419988264583224) (lf 738668412804562958) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1677910035) (lf 1144021520621748288) (lf 1677910035) (lf 1677910035)) (node (lf 1466419) (lf 9150548925446248644652) (lf 1466419) (lf 1466419)) (node (lf 6241869851) (lf 5460866824533992112136) (lf 6241869851) (lf 6241869851)) (node (lf 3244301) (lf 891794096254402580) (lf 3244301) (lf 3244301))) (node (node (lf 52229017165839) (lf 756691608480841758) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325083) (lf 74773099339784) (lf 12819325083) (lf 12819325083)) (node (lf 1108016365720846502) (lf 882780300064096264) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3350935) (lf 90166127788064) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 11811913776) (lf 13221601413)) (node (lf 10920724719606218145800) (lf 6420241642551826022428) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 954873085387358340) (lf 10335182874) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2023669) (lf 8781541968785162420236) (lf 2023669) (lf 2023669))) (node (node (lf 113810124972175) (lf 1080971124227833896) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403519221903) (lf 6862963506918730334248) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 16577495108) (lf 14430134419) (lf 14430134419)) (node (lf 17114816699) (lf 78073916260366) (lf 17114816699) (lf 17114816699))) (node (node (lf 10330428900450345598996) (lf 1135023667417153620) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12148056213) (lf 8855337970971087274030) (lf 12148056213) (lf 12148056213)) (node (lf 1567320846287667228) (lf 639585920051429384) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3375385) (lf 8781713109969049321492) (lf 3375385) (lf 3375385))) (node (node (lf 1297071879269629980) (lf 963864887921655852) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 12953493677) (lf 135799081533452) (lf 12953493677) (lf 12953493677)) (node (lf 1925347) (lf 1062924286098653192) (lf 1925347) (lf 1925347)) (node (lf 3244363) (lf 1062957271447273504) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355786375) (lf 117660831580246) (lf 107758448508996) (lf 13355786375)) (node (lf 15772016813) (lf 8486285986010308657180) (lf 15772016813) (lf 15772016813)) (node (lf 180324806475844) (lf 6308651040) (lf 180324806475844) (lf 180324806475844)) (node (lf 8389599349) (lf 1071933685718958092) (lf 8389599349) (lf 8389599349))) (node (node (lf 11879456905) (lf 954870335063883822) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605737) (lf 9371810772940340330536) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443416773) (lf 753715) (lf 16443416773) (lf 16443416773)) (node (lf 115457138711704186634747966) (lf 8707556838504631844884) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 85232590957988797898440714) (lf 1117024662070427760) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023615) (lf 9298239982621621616704) (lf 2023615) (lf 2023615)) (node (lf 15772475619) (lf 666607520231620616) (lf 15772475619) (lf 15772475619)) (node (lf 3227941) (lf 7305703371390492999706) (lf 3227941) (lf 3227941))) (node (node (lf 55528357437477) (lf 1080973871396290632) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592315) (lf 135799082319884) (lf 4362592315) (lf 4362592315)) (node (lf 139104396091621) (lf 666609716838957068) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342685) (lf 130849266450464) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 891802892347424804) (lf 1106053)) (node (lf 8412526040113757855876) (lf 9150368770466037219352) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9371810785588751483038) (lf 792714901700608020) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 110620845065368920025317422) (lf 76971988221964) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7379382255801213173892) (lf 878296495806578716) (lf 13288325190) (lf 7379382255801213173892)) (node (lf 15906218149) (lf 8855464061865049227292) (lf 15906218149) (lf 15906218149)) (node (lf 1794243) (lf 135800692637732) (lf 1794243) (lf 1794243)) (node (lf 9298276040562678857908) (lf 882783596853854222) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 83418980732527781374738436) (lf 1080971125435793466) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751766673) (lf 9371783753541599313964) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745049) (lf 15838576691) (lf 1745049) (lf 1745049)) (node (lf 3252619) (lf 7231916391796985692180) (lf 3252619) (lf 3252619))) (node (node (lf 51129505521677) (lf 774704907478728732) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526441) (lf 9372081028500401651824) (lf 12953526441) (lf 12953526441)) (node (lf 1062975421309026468) (lf 90169080578056) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3506485) (lf 84670986027034) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 11006902308) (lf 1409392645)) (node (lf 15503515783) (lf 9371657643955939688476) (lf 15503515783) (lf 15503515783)) (node (lf 811075) (lf 1071955127537877012) (lf 811075) (lf 811075)) (node (lf 70926084202605) (lf 8707655913298387664908) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 94567664820356) (lf 1026927928028200990) (lf 1071986461069115484) (lf 94567664820356)) (node (lf 34637904994319) (lf 9150359766565317345310) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040714383) (lf 12013928496) (lf 16040714383) (lf 16040714383)) (node (lf 8523849851) (lf 882783598464761870) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268893331) (lf 1035937878545055816) (lf 10268893331) (lf 10268893331)) (node (lf 417811) (lf 9298185928430976794668) (lf 417811) (lf 417811)) (node (lf 6107586587) (lf 6493884492663606050824) (lf 6107586587) (lf 6107586587)) (node (lf 3162383) (lf 81370169442324) (lf 3162383) (lf 3162383))) (node (node (lf 87421577519247) (lf 1026907586123563038) (lf 87421577519247) (lf 87421577519247)) (node (lf 16845856923) (lf 9127223304) (lf 16845856923) (lf 16845856923)) (node (lf 1925227) (lf 891787499184635912) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 90168543707168) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7231862348606289805445) (lf 3309953) (lf 1062946276331208752) (lf 7231862348606289805445)) (node (lf 101716705222821) (lf 7822194192156302082076) (lf 101716705222821) (lf 101716705222821)) (node (lf 56630687899719) (lf 90163376324640) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007219) (lf 1062926485121892364) (lf 2007219) (lf 2007219))) (node (node (lf 927837190414786694) (lf 783720897659125804) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16040583343) (lf 8412490009113151242280) (lf 16040583343) (lf 16040583343)) (node (lf 51132995625029) (lf 107760730431556) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926889607277) (lf 130851414065166) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10268893321) (lf 1117010368419266646) (lf 10268893321) (lf 10268893321)) (node (lf 9002839869819446395028) (lf 9371846808334429126708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12913148743045081579550) (lf 8781289765007005958152) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195163) (lf 882790193923620890) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 1116987275252531244) (lf 2617548835) (lf 2617548835)) (node (lf 16980123821) (lf 1112496869495832588) (lf 16980123821) (lf 16980123821)) (node (lf 68727060930661) (lf 130851011411976) (lf 68727060930661) (lf 68727060930661)) (node (lf 3391829) (lf 108857959956512) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355901063) (lf 136352529252472) (lf 107760730210372) (lf 13355901063)) (node (lf 128655344124076) (lf 9371729701549977747484) (lf 128655344124076) (lf 128655344124076)) (node (lf 110514274869385) (lf 417824) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389566565) (lf 6493920524759159963662) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812127763) (lf 1080971124630487086) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681343016) (lf 8855464068462118993960) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1761367) (lf 129754385449052) (lf 1761367) (lf 1761367)) (node (lf 140204243271870) (lf 882786895388737556) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 120407194837147) (lf 1144050657881211000) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361316282518) (lf 9372081002112122585152) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 59930162520133) (lf 693629115579973640) (lf 59930162520133) (lf 59930162520133)) (node (lf 3408169) (lf 8707655920994969059354) (lf 3408169) (lf 3408169))) (node (node (lf 88255274414894044227608610) (lf 1026937272937513044) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228341807) (lf 98415820914702) (lf 4228341807) (lf 4228341807)) (node (lf 1135039063399416036) (lf 8781316788803793485836) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3318163) (lf 1048608) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 891802894763343908) (lf 1204359)) (node (lf 6912548903) (lf 9298023787849274884120) (lf 6912548903) (lf 6912548903)) (node (lf 70922862583841) (lf 891794094777851924) (lf 70922862583841) (lf 70922862583841)) (node (lf 132507192090799) (lf 76974404141068) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7379454317793767399556) (lf 878307490923020316) (lf 129755660517446) (lf 7379454317793767399556)) (node (lf 11879686309) (lf 9150666010240467468316) (lf 11879686309) (lf 11879686309)) (node (lf 1695823) (lf 11006828580) (lf 1695823) (lf 1695823)) (node (lf 974935) (lf 1062927584633028622) (lf 974935) (lf 974935))) (node (node (lf 117108525703317) (lf 900827140743299136) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607913) (lf 9150449846254446313516) (lf 132504104607913) (lf 132504104607913)) (node (lf 1646745) (lf 15972810803) (lf 1646745) (lf 1646745)) (node (lf 3383707) (lf 96766955749396) (lf 3383707) (lf 3383707))) (node (node (lf 10537361549) (lf 864776900026302492) (lf 10537361549) (lf 10537361549)) (node (lf 16711622825) (lf 74770213502984) (lf 16711622825) (lf 16711622825)) (node (lf 1892455) (lf 7305703361494888349704) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 129752707727386) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 882802290296651824) (lf 4630683653)) (node (lf 22542605918217) (lf 7084306414808068325404) (lf 22542605918217) (lf 22542605918217)) (node (lf 1859779) (lf 135799619190804) (lf 1859779) (lf 1859779)) (node (lf 13577380161132323242032) (lf 882782499087351820) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 9961448981879698046982) (lf 1144021518340046878) (lf 15972810846) (lf 9961448981879698046982)) (node (lf 11142328850567662002214) (lf 9297942726354516951070) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1646737) (lf 891820490371940420) (lf 1646737) (lf 1646737)) (node (lf 8523833435) (lf 8781532962685419290638) (lf 8523833435) (lf 8523833435))) (node (node (lf 14429642899) (lf 1144024264971190283) (lf 14429642899) (lf 14429642899)) (node (lf 1466515) (lf 9150666019036560490540) (lf 1466515) (lf 1466515)) (node (lf 137453652033690) (lf 630578720930889736) (lf 137453652033690) (lf 137453652033690)) (node (lf 3293455) (lf 81372451143700) (lf 3293455) (lf 3293455))) (node (node (lf 104464276209814) (lf 1026913083681701928) (lf 104464276209814) (lf 104464276209814)) (node (lf 12953542829) (lf 1112519958971924488) (lf 12953542829) (lf 12953542829)) (node (lf 8255299691) (lf 8781541966586139164680) (lf 8255299691) (lf 8255299691)) (node (lf 3342661) (lf 96763331870752) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 107213659177000) (lf 11812208688) (lf 2617319431)) (node (lf 6789194545579406164104) (lf 9150359765465805717532) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98531217821732469624815622) (lf 107764152565792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056419) (lf 1062926485121908748) (lf 2056419) (lf 2056419))) (node (node (lf 97316511015053) (lf 954870334929666092) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959783715618958) (lf 9371720700947792756776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327672045589) (lf 108857959956531) (lf 64327672045589) (lf 64327672045589)) (node (lf 14020102025499227619436) (lf 693635708623208468) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12416393353) (lf 1080989267981631588) (lf 12416393353) (lf 12416393353)) (node (lf 1515687) (lf 8855337980866691924032) (lf 1515687) (lf 1515687)) (node (lf 1859683) (lf 6051198663690790535176) (lf 1859683) (lf 1859683)) (node (lf 3326235) (lf 6493992588950267789338) (lf 3326235) (lf 3326235))) (node (node (lf 1351843) (lf 954865385248292922) (lf 1351843) (lf 1351843)) (node (lf 16980025501) (lf 98415686696972) (lf 16980025501) (lf 16980025501)) (node (lf 13429788193594314408036) (lf 7231763265011608305676) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359063) (lf 108860241657888) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40134925950983) (lf 878294296514854936) (lf 107760730226756) (lf 40134925950983)) (node (lf 26941055082509) (lf 7822257242551085383708) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646789) (lf 129754385448992) (lf 1646789) (lf 1646789)) (node (lf 7852564533) (lf 81373390077966) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403094675) (lf 878307492533633076) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333661736) (lf 9372080988917983051816) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14430134471) (lf 8590688307) (lf 14430134471) (lf 14430134471)) (node (lf 70927023808625) (lf 9932374036) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 981871590655615122) (lf 702645114417414168) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825639449) (lf 9371981927318366765128) (lf 3825639449) (lf 3825639449)) (node (lf 59930162274341) (lf 738665108095631368) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359023) (lf 8707745992987516633114) (lf 3359023) (lf 3359023))) (node (node (lf 88255274414894044227608580) (lf 1026938372449140822) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341871) (lf 16577052686) (lf 8523341871) (lf 8523341871)) (node (lf 1135039063399366828) (lf 6493947545257412608012) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3391845) (lf 7231916400593078714404) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 155655) (lf 3178861) (lf 8781442902787499622436) (lf 155655)) (node (lf 125905692565637) (lf 1144046256412147824) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114341567) (lf 135799216537614) (lf 17114341567) (lf 17114341567)) (node (lf 62129856897071) (lf 8707556834106585333772) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9740205152083657170950) (lf 900827138058944536) (lf 1062957272789778500) (lf 9740205152083657170950)) (node (lf 1351139265060642828) (lf 7379562406379015110684) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 876623) (lf 16576938016) (lf 876623) (lf 876623)) (node (lf 16712114357) (lf 6493947546356924235790) (lf 16712114357) (lf 16712114357))) (node (node (lf 7748434236364146507923) (lf 1116999922052169780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524493969) (lf 6862999537914772619308) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430150809) (lf 1466462) (lf 14430150809) (lf 14430150809)) (node (lf 70926889525313) (lf 7231862348601457147924) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 18143888236557) (lf 900803498022076440) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825541145) (lf 9372062992111659581512) (lf 3825541145) (lf 3825541145)) (node (lf 125909316706469) (lf 74773099184136) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244337) (lf 108861986488346) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597603) (lf 3424627) (lf 90168544165924) (lf 1597603)) (node (lf 11745435815) (lf 9298239960631389061144) (lf 11745435815) (lf 11745435815)) (node (lf 12953575601) (lf 81370169106452) (lf 12953575601) (lf 12953575601)) (node (lf 131407411994799) (lf 8781388846397831544844) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1206980094170578948) (lf 1116999920441557020) (lf 1071965571556163654) (lf 1206980094170578948)) (node (lf 130304007577741) (lf 9372080982320913285148) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989263) (lf 98417297588260) (lf 6375989263) (lf 6375989263)) (node (lf 2039929) (lf 90169483231246) (lf 2039929) (lf 2039929))) (node (node (lf 7822230218758660702340) (lf 1080971125838446656) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8855301943827497320592) (lf 9150539918246993887276) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376104027) (lf 1048695) (lf 6376104027) (lf 6376104027)) (node (lf 3326217) (lf 8707745989688981749780) (lf 3326217) (lf 3326217))) (node (node (lf 34636831121435) (lf 1116978479159509020) (lf 34636831121435) (lf 34636831121435)) (node (lf 11585104751532957909018) (lf 98415418245128) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 131407143526599) (lf 8781442887394336833544) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440955) (lf 792723697592205344) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 108863462883376) (lf 13221568645)) (node (lf 10920724719606218145828) (lf 9150341751067296202780) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 11953940565910645915652) (lf 84670382047258) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132507124990128) (lf 891789698207891468) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 87420906365063) (lf 954870334661230632) (lf 15838740588) (lf 87420906365063)) (node (lf 16040468655) (lf 9298194927933650157598) (lf 16040468655) (lf 16040468655)) (node (lf 5704933395) (lf 107760126246980) (lf 5704933395) (lf 5704933395)) (node (lf 16980598971) (lf 8781541969884674048014) (lf 16980598971) (lf 16980598971))) (node (node (lf 1253401) (lf 1035944475614822484) (lf 1253401) (lf 1253401)) (node (lf 12416622757) (lf 9372080991117006307372) (lf 12416622757) (lf 12416622757)) (node (lf 1567303803656110108) (lf 5682236760618164142088) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3227925) (lf 129752305074196) (lf 3227925) (lf 3227925))) (node (node (lf 35736342732825) (lf 864785696119324716) (lf 35736342732825) (lf 35736342732825)) (node (lf 12550774941) (lf 806229005090111500) (lf 12550774941) (lf 12550774941)) (node (lf 16040943843) (lf 1071931485487595528) (lf 16040943843) (lf 16040943843)) (node (lf 3457353) (lf 107758314094624) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9597689991) (lf 107215269789760) (lf 8707755023276515573828) (lf 9597689991)) (node (lf 828759099802157192) (lf 7379481341585722294300) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8486466157489704943750) (lf 12013240352) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1728691) (lf 9396289548) (lf 1728691) (lf 1728691))) (node (node (lf 97316510998665) (lf 864786790463569966) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416622121) (lf 8855301938875533361192) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726246480931749908) (lf 108863664685126) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139105000128748) (lf 693635712649740308) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 85231410240267290920763402) (lf 1117019164512288870) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466519) (lf 9298113881832055013440) (lf 1466519) (lf 1466519)) (node (lf 106993846205060452603936802) (lf 666607517949919240) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3326241) (lf 8707601877799440515098) (lf 3326241) (lf 3326241))) (node (node (lf 55528088969251) (lf 1116998270368809024) (lf 55528088969251) (lf 55528088969251)) (node (lf 1135009372759752860) (lf 76974404296716) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 132507057873125) (lf 6493920523659648335884) (lf 132507057873125) (lf 132507057873125)) (node (lf 3244381) (lf 8590688288) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 286739) (lf 3309933) (lf 107763145932836) (lf 286739)) (node (lf 8412490009117514285188) (lf 8855139800492854706200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 738671706172063764) (lf 12819226783) (lf 12819226783)) (node (lf 69826438324271) (lf 792710503452639244) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 92919001325701) (lf 1116999920173121560) (lf 1062958370959097926) (lf 92919001325701)) (node (lf 15906250925) (lf 8412670146501176623132) (lf 15906250925) (lf 15906250925)) (node (lf 1695939) (lf 90166127910948) (lf 1695939) (lf 1695939)) (node (lf 16443547861) (lf 693632416530776078) (lf 16443547861) (lf 16443547861))) (node (node (lf 46732801155093) (lf 900827140340645946) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849681) (lf 8855274919476792344620) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711868569) (lf 130853897093214) (lf 16711868569) (lf 16711868569)) (node (lf 3162371) (lf 8707601874500905631764) (lf 3162371) (lf 3162371))) (node (node (lf 51129237069837) (lf 1143997877900525592) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622761) (lf 9372081013107238862932) (lf 12416622761) (lf 12416622761)) (node (lf 134705543946405) (lf 6493992579054663139336) (lf 134705543946405) (lf 134705543946405)) (node (lf 3391797) (lf 10335518746) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 90168544182308) (lf 1409359877)) (node (lf 15503515811) (lf 7379409283991684235292) (lf 15503515811) (lf 15503515811)) (node (lf 565315) (lf 16577101844) (lf 565315) (lf 565315)) (node (lf 9372026984762365821102) (lf 792710506405560332) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 95118293082253) (lf 783713201077731358) (lf 15838576732) (lf 95118293082253)) (node (lf 15906218125) (lf 7379472335485979164702) (lf 15906218125) (lf 15906218125)) (node (lf 1695887) (lf 96763331895344) (lf 1695887) (lf 1695887)) (node (lf 1693423836756623416) (lf 7231916388498450808846) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 2080579607) (lf 954873085252239432) (lf 2080579607) (lf 2080579607)) (node (lf 434227) (lf 9298122878036193493036) (lf 434227) (lf 434227)) (node (lf 6376087635) (lf 5682227753418909384712) (lf 6376087635) (lf 6376087635)) (node (lf 3260685) (lf 108861583835156) (lf 3260685) (lf 3260685))) (node (node (lf 34636696870927) (lf 774706006990356510) (lf 34636696870927) (lf 34636696870927)) (node (lf 16845889723) (lf 98415418261512) (lf 16845889723) (lf 16845889723)) (node (lf 1108012517094375590) (lf 107761266884616) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375425) (lf 90166262005792) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 1062946276331192368) (lf 11074183301)) (node (lf 97318121824421) (lf 6641602571436743295004) (lf 97318121824421) (lf 97318121824421)) (node (lf 1026930679425286276) (lf 1071955127940530202) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056437) (lf 891789700623810572) (lf 2056437) (lf 2056437))) (node (node (lf 96217938911367) (lf 1116999921246863400) (lf 96217938911367) (lf 96217938911367)) (node (lf 11745419407) (lf 7084324435803647606824) (lf 11745419407) (lf 11745419407)) (node (lf 14698569875) (lf 1062957276212330564) (lf 14698569875) (lf 14698569875)) (node (lf 16846119099) (lf 9530228750) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428896601853558792) (lf 1144030866671910996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16443154597) (lf 9371846805035894243374) (lf 16443154597) (lf 16443154597)) (node (lf 69825364451359) (lf 639585920185647112) (lf 69825364451359) (lf 69825364451359)) (node (lf 3408153) (lf 1062930884510711828) (lf 3408153) (lf 3408153))) (node (node (lf 1297071879269629976) (lf 1026915282704957484) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12953493661) (lf 1112479277309526028) (lf 12953493661) (lf 12953493661)) (node (lf 2056427) (lf 1071931485487611912) (lf 2056427) (lf 2056427)) (node (lf 3260747) (lf 1071964470836232224) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10134610055) (lf 125357412974692) (lf 13154091076) (lf 10134610055)) (node (lf 15772115119) (lf 8855220867485170778140) (lf 15772115119) (lf 15772115119)) (node (lf 180324806475784) (lf 12013256736) (lf 180324806475784) (lf 180324806475784)) (node (lf 8121131109) (lf 5682263785514463297550) (lf 8121131109) (lf 8121131109))) (node (node (lf 792713258540826760) (lf 1026927929101942830) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 62125695672361) (lf 8855337967672552390696) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295802005) (lf 1466460) (lf 14295802005) (lf 14295802005)) (node (lf 140204511772910) (lf 693635715065659412) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 85232590957989897410068490) (lf 1135039060579942512) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1368215) (lf 9372026958916594040896) (lf 1368215) (lf 1368215)) (node (lf 15504007331) (lf 693629111553441800) (lf 15504007331) (lf 15504007331)) (node (lf 3309861) (lf 792718202986954778) (lf 3309861) (lf 3309861))) (node (node (lf 55528894308389) (lf 1117002668415320136) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592303) (lf 98415820406798) (lf 4362592303) (lf 4362592303)) (node (lf 132507057823917) (lf 666609716973174796) (lf 132507057823917) (lf 132507057823917)) (node (lf 3162463) (lf 8590704672) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1204357) (lf 3260783) (lf 891802892481642532) (lf 1204357)) (node (lf 1368103) (lf 9297942723055982067736) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 1112485874916261908) (lf 1581121) (lf 1581121)) (node (lf 110621361578709332567638062) (lf 76972122439692) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7379454313395251101828) (lf 878297595318222876) (lf 1062958370959114310) (lf 7379454313395251101828)) (node (lf 1417357) (lf 9298185919634883772444) (lf 1417357) (lf 1417357)) (node (lf 1925315) (lf 90166262128676) (lf 1925315) (lf 1925315)) (node (lf 991351) (lf 891790796242812942) (lf 991351) (lf 991351))) (node (node (lf 83418980840616371454885892) (lf 1116999922454822970) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132504104607917) (lf 7379562415175108132908) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711852233) (lf 15839158380) (lf 16711852233) (lf 16711852233)) (node (lf 3326211) (lf 7305703368091958116372) (lf 3326211) (lf 3326211))) (node (node (lf 51129237020685) (lf 783712106733486108) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526425) (lf 9372081032898448162936) (lf 12953526425) (lf 12953526425)) (node (lf 1099004218327990436) (lf 8707601867903835865096) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3522869) (lf 10335535130) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 8781713118765142343716) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 6346436651858344083484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 81372450807828) (lf 1614019) (lf 1614019)) (node (lf 62129856946225) (lf 8781442889593360089100) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 94568470151309) (lf 1080971123556745246) (lf 129750962896988) (lf 94568470151309)) (node (lf 61027123601455) (lf 9297933719155262193694) (lf 61027123601455) (lf 61027123601455)) (node (lf 1695889) (lf 11812134960) (lf 1695889) (lf 1695889)) (node (lf 8389615723) (lf 882783598598979598) (lf 8389615723) (lf 8389615723))) (node (node (lf 10671562903) (lf 1080973874818842696) (lf 10671562903) (lf 10671562903)) (node (lf 1482931) (lf 9371972904725949218860) (lf 1482931) (lf 1482931)) (node (lf 8255135771) (lf 7231754255613330292744) (lf 8255135771) (lf 8255135771)) (node (lf 3211535) (lf 9932865556) (lf 3211535) (lf 3211535))) (node (node (lf 105014032031887) (lf 1080950781652107294) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325083) (lf 12013600776) (lf 12819325083) (lf 12819325083)) (node (lf 7449976939) (lf 891787499318853640) (lf 7449976939) (lf 7449976939)) (node (lf 3227973) (lf 882802288551657504) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 107212585435160) (lf 1071953475720167472) (lf 1105927)) (node (lf 97318121808009) (lf 7895981168451274506268) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217821735768226848834) (lf 96760446189600) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2056439) (lf 1071933684510851084) (lf 2056439) (lf 2056439))) (node (node (lf 927837191354318991) (lf 878297596391964716) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16040452239) (lf 8855211866882985787432) (lf 16040452239) (lf 16040452239)) (node (lf 46734814781461) (lf 135802840416324) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926889607261) (lf 9530507278) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 101715094446217) (lf 1135024766928781398) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104730989123072213014) (lf 9372026952319524274228) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12913288357382577635358) (lf 639585922467348488) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3244315) (lf 84668569616410) (lf 3244315) (lf 3244315))) (node (node (lf 6644080675) (lf 1135001673762045996) (lf 6644080675) (lf 6644080675)) (node (lf 16980123805) (lf 1112497969007476748) (lf 16980123805) (lf 16980123805)) (node (lf 62129722662957) (lf 9127854088) (lf 62129722662957) (lf 62129722662957)) (node (lf 3424597) (lf 13288128544) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13356032135) (lf 138551552508028) (lf 13154107460) (lf 13356032135)) (node (lf 128655344107682) (lf 6862999529118679597084) (lf 128655344107682) (lf 128655344107682)) (node (lf 1646791) (lf 1466400) (lf 1646791) (lf 1646791)) (node (lf 8389566549) (lf 7231790287708884205582) (lf 8389566549) (lf 8389566549))) (node (node (lf 5570256915) (lf 1116999921649516590) (lf 5570256915) (lf 5570256915)) (node (lf 11216124826914795126824) (lf 9150666016837537234984) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 52232641470535) (lf 135805524607068) (lf 52232641470535) (lf 52232641470535)) (node (lf 70927023841401) (lf 891794094777696276) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 120409073885339) (lf 1144052852273938443) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515577) (lf 9371900862525073948744) (lf 1515577) (lf 1515577)) (node (lf 59930162520101) (lf 693629115714191368) (lf 59930162520101) (lf 59930162520101)) (node (lf 3424553) (lf 882790195534528538) (lf 3424553) (lf 3424553))) (node (node (lf 88255274378863047984037892) (lf 1117009265485086804) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341791) (lf 9529876494) (lf 4228341791) (lf 4228341791)) (node (lf 1080994218402152620) (lf 666609719254876172) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3342687) (lf 1071986461069115424) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 90166262464548) (lf 1335431)) (node (lf 6912532515) (lf 9371810764144247308312) (lf 6912532515) (lf 6912532515)) (node (lf 35737953509409) (lf 891811142442729492) (lf 35737953509409) (lf 35737953509409)) (node (lf 140203907735783) (lf 7231862344203410636812) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 106507) (lf 954870333855924252) (lf 130855172161606) (lf 106507)) (node (lf 97318390243469) (lf 9298239962830412316700) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 16577232932) (lf 6375989319) (lf 6375989319)) (node (lf 2040055) (lf 78073915768846) (lf 2040055) (lf 2040055))) (node (node (lf 99516071190661) (lf 954870336271843392) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030800529) (lf 9371810775139363586092) (lf 132503030800529) (lf 132503030800529)) (node (lf 2039961) (lf 15973376110) (lf 2039961) (lf 2039961)) (node (lf 3178761) (lf 8781442893991406600212) (lf 3178761) (lf 3178761))) (node (node (lf 10537312397) (lf 900805697045331996) (lf 10537312397) (lf 10537312397)) (node (lf 16711622809) (lf 74774776905736) (lf 16711622809) (lf 16711622809)) (node (lf 61029808136231) (lf 792708307382304776) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473719) (lf 130852219371546) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 107763951239216) (lf 4630814725)) (node (lf 26940786663433) (lf 7822176177757792567324) (lf 26940786663433) (lf 26940786663433)) (node (lf 1613893) (lf 84665818152986) (lf 1613893) (lf 1613893)) (node (lf 16175194349) (lf 107761535320076) (lf 16175194349) (lf 16175194349))) (node (node (lf 9961593097067773902854) (lf 878297596123529256) (lf 1048670) (lf 9961593097067773902854)) (node (lf 91277957943850287122137102) (lf 7379535385880762466334) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174882961) (lf 107758314094643) (lf 16174882961) (lf 16174882961)) (node (lf 8523833403) (lf 882783600880680974) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671546503) (lf 1144024264971190339) (lf 10671546503) (lf 10671546503)) (node (lf 1482805) (lf 9298239971626505338924) (lf 1482805) (lf 1482805)) (node (lf 68725718605909) (lf 76974940848136) (lf 68725718605909) (lf 68725718605909)) (node (lf 3326223) (lf 9932881940) (lf 3326223) (lf 3326223))) (node (node (lf 104464276209806) (lf 1116985076229275688) (lf 104464276209806) (lf 104464276209806)) (node (lf 12953542813) (lf 98415418540040) (lf 12953542813) (lf 12953542813)) (node (lf 16040960235) (lf 891787501600555016) (lf 16040960235) (lf 16040960235)) (node (lf 3162439) (lf 11811553312) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 94567664025611) (lf 8781713125362212110384) (lf 4764803079)) (node (lf 828759099802173604) (lf 9297933718055750565916) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 98531217821735768159698950) (lf 107760126033952) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056403) (lf 1071933684510867468) (lf 2056403) (lf 2056403))) (node (node (lf 9731956877) (lf 1080971124496269356) (lf 9731956877) (lf 9731956877)) (node (lf 1450033) (lf 7379481348182792060968) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 135802974355526) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020102025499227619420) (lf 6051225691885624573972) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 828746454143238280) (lf 1117018065000661092) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515671) (lf 9150485886046581620800) (lf 1515671) (lf 1515671)) (node (lf 6913040483) (lf 6493920521460625080328) (lf 6913040483) (lf 6913040483)) (node (lf 3178785) (lf 7231862351899992031258) (lf 3178785) (lf 3178785))) (node (node (lf 1368227) (lf 1026922979286351930) (lf 1368227) (lf 1368227)) (node (lf 16979959965) (lf 12013633548) (lf 16979959965) (lf 16979959965)) (node (lf 13429734148749317144620) (lf 78074720927756) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3408215) (lf 6308986912) (lf 3408215) (lf 3408215)))) (node (node (node (lf 40134926082057) (lf 878296495538143256) (lf 129755526299716) (lf 40134926082057)) (node (lf 59926672416805) (lf 8855274910680699322396) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 135805524607008) (lf 13490495625) (lf 13490495625)) (node (lf 7852433461) (lf 8707529813608332689422) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161191059) (lf 900827139937992756) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 7379481350381815316524) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430036119) (lf 12013535324) (lf 14430036119) (lf 14430036119)) (node (lf 70927023808577) (lf 1062930883167911956) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 981886983818403986) (lf 756688309945958424) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639541) (lf 9150666034429723279432) (lf 8120639541) (lf 8120639541)) (node (lf 13134604257418382426148) (lf 792708304429383688) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3440943) (lf 8781532969282489057306) (lf 3440943) (lf 3440943))) (node (node (lf 99517413531813) (lf 1117018061578109028) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341855) (lf 1062947927880466446) (lf 8523341855) (lf 8523341855)) (node (lf 1957999) (lf 7231817308207136849932) (lf 1957999) (lf 1957999)) (node (lf 3457381) (lf 792723700545093668) (lf 3457381) (lf 3457381)))))))
set_option maxRecDepth 524288 in
private def p33351 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ca10ac05f23b5083610a801904190b6603882d901a9496e264853ca4b306d41ba47538ea620f492bc75f03991e861ab87b10f411d5641f8754a427008c09351758b9a484a3f2d1750fc9113621b844ca4ab1c84395c83f0e55494e2118088a4a3108c36d89e8a49f10dc029844e8fd31fa440c87b8a49b1b2c869524b9e8e136c83f524985a60dd2923c0670086024a922c4c116d9490e16b90d0a4830b5c2e58272a47f0cfc093523d8ea6045441e8744a477173c3345239852648de0ee8276a46b172c13a478b8f5a1e2a412c8250c9548ce00e8180a463007c107521985ae172c90c40898112130425d89e08113279425e8b5c810f02240008086a45f1cbc916c76503a148ae08b8747905e1d1a914c753107a1eca3f0c8370fc1489e21e85cd0935488e2e79222a44b019c07180d2a447173433452218ea620f43af521f80ce036c06a521d85ae47ca3b3c7ad0ecd486e24d85c78b92171c334521984f2007c06c5217874209e2411c437008e120422747d590461f5290ac3a104ed484e0f18278a3ef012c8fb5211887a19a2907c5cb241b0a4c8a2520b83ba09c2904c1dd0415481e19f81fca3670d2c0934489891212148d95205802e05fa901c49904f148061499132a3df012c0ee91eea3ff037c89951fd89a6049a8fdc06701c6435a399c7ad0e6547e600f80d4a3ef0a4c05c476590321d928fac83f0fc947ce2e5862ea3e3172c24d51ef8526082a8f6c2d723d7172c8a251e980ce036c06951e7874247962e58278a3c700b405451e183ba00a28efc3650cca16b28eec2cd01a9476e0168084a3b3048c1e78126a3af061c8e280f323591d6640c8758a3ab077413c51d38522077410751d1a39602a28e7c4ef02451fae40787eaa39b0cf419d8028a397436c2f051c9848607ca8e3c2d701a91e263fa8788a35300e48d451c5813e00d40c880a6a197087486551c3a1b6177a407c7f5101d188e02984508c37188c30d849aa2c31a842069160a383011c2408450a37f1ad434c86f90c121bb239ac735107a1c7a8dece0f031e3eea3e9c7d309191c8e4178722901320fc40451bb832a3dba1d3c33102c60e9a8dcc331074d212e426884a8d631a7c1ce86b0a36f14cc0d88168a36b0dac21551b381e605a28d8d1a7015146be39b87b5907e1ed28d6c1692357437c39451a9814e110c8d3c7330f5a1ef28d2c3d10241468e3e0882f0e71468634d90caa33f056404a4791906e1e428cec10f06851e8e42687a29adf063c6b7519b845616ba3c7cef51bd2061c77147198e321e3c1a15199821e3c928cbc133098a13ea8cac1bf0685464e1ef85f68de71a84379836b0a01464634f86b0a2af1a7c8ab518f8d1217b4373518d880a10aa8bec69706fe45f28c5c69f073a455a8c4c4110c59461e12390f786ae43dc3b947978436460238dc71b0f2d0d0e1978342a30b1a8436086eea30721143ea4f55831a3d528b2c6a322c946061c4869723011de64108778906b20dc41a5181849a1ab43bc8821107145fe1c48697065e19cc0f4917d8d5a0d040dfd163106506ee0dd836b037d45ee0c68df8a2f3072c8bbc72b22eb20fc3b051738cba1b9a8b8c407085545be7c78e53030e3f823a8c8370ea120164108804a2db1a7c341916506ba1ac28b5c69f0d0e0e4c3584823908a1d3a38ec71d1046192a8b4c7dd0e99459e8b1874ea2cb15a42d75163908a1e3a8b0c6cd0de51e6638e879906ad1dde41b877690032134400515f80fe35a28aec14d22b70d5c87b874ca2b308cc31085b0a2af1a04358481f9042207a76ec1951db9455636086688f5f1a441aa44258f5e1092165c6a108221bcc37a866105960dd28a9c18f030e3be22d2c69d0c0e11542d2515186721a84366866886ab0cdc1aa514f82b202628a6c3f522971aec1d247dd909a1f728a4c6c10de1451e2e2914583ba09ca3a4c8190e91450e32e85928b371a8c117856f0b5916562ca86510b352e4e1ad836904c52e465b58b910df62e4a8a0c0fd02f944fe02680b2a27b1a3c2c8513b880e1bca89cc39b04c944de02480b2a26b0ab4899c04b016944c640587b7905e1eda3bfc04d089d0afe15f83570efe20dc3ce4465887211923c0c04d01690a7e14f80b484cf20843c0426184c20d74133512f846615a42d6512d806e09f4054912b85ee44a6395883f0f09449e255843900e6037c01480b321ae034c09d8171081e06f2892c2c70c591c56054872d0e2a1edc22251238e5e448640c87e8a23f10bc2be803f088944763448668a237171424d51198b7e126a88bc29b0bed44563dd876f8fea1dba889c63f0b7e17da888c2b90181443e25784c2a1b300dc86c80a9813e02a2886c019221703ac8825109807e090c235805f0109030605080c0a20f12bc8815105851a02d2881c2c501a9440604b809521ff0e6c12f50fd872e10aa3dfc83d0f7d43ee31b85dea1f30d5c3c690f7909a1e6287ac257012d43ce2938558a1e3052c0e550ef804e006422750ed80ca0302875c63f21d312b426150e78826439636090d2a1c71ca4870c83d0e69437e41e8752a1bb1d5441f8736a1b7203c3fa8730a1b307dc396876d905e1db286bc4af01a90e9619883a4a1ab131427c50d38d421bca868c4b501b118a635086290b6708cc2d950cf845616b2866c379065e07c41a050cb8abe1682354c6970d51) (ReplayFast.packedGroup 6 0x6940b4922103954ace29681a5256605a29a4c15724c54d1e00f8210a68b1e643b9824ca687056c0a98374a5eb10e497a5341a6724cfe0e5933d8eca1cea8a7c043229d4cee03b8374a673129c99c4489834a122405f5339835a02fa99bc065094606940c39335817e438c05346078b6e181c2ef526f83ba49ba999c05901054cc698880a6a65f052c041532d84e609dc113932b88120b72994c2ad009602e2993c29b01714c9614d80b6a647469c93b53218e921cba98fc27d015115c60f18570905306c4414531da61e43b298dc39504bd4c661608272a62f129c0d880c2a62b04843498122a38f12d48e3531381fa20f2988d1a708894c3e39b872b01514c362e1930b8b8219a2984c0f30316204a983c1e30b2d4c1622d82b10b3a18b2903c4d30882481c092530385ae09e2980c79b0fe14bfe21b849aa5fb08e404251cf80a2473a97dc28f0bed4be6945873501014b7e25392dea5ef03fc26852f58b7e49b28d1c58d249d04ae22d91a321d90496095801702494bce14a820ea5e309f412191e324aa476a977c5c5051e09ca976c5390cd14bae16b9146a5d3200c3f7857ea5cf063c0b552b183164ac2972d255014d4b262df82a125914b8e13e910924aa478a970c19709b620b296fc1b1017d4b7614d80b4a5b7136c08a52d9a1c643b296bc4db08854b5639b872b01554b4e1538780a5a31b4c2fa52cf8e5202b2206c40d0d9a1bc2966c5690b594b2e2bf87fd0f3d201624985f686af20141ab52c98c8217da945c4a925154b1e2b985f6a58b0b148a352c389d213b4334416d8a5a05b2960c5270a8d4afe3de92bd8e66029a95dc729014d4ae60a384d302294a3e01e928ea56f03cc0c68168827f0dd409d813f00514ad687080bea5671d6439d80bea56303cc0b452af86d2097a956c68f09e54aae36d863b0bc94aa62e9854aa54f007404a52a5851a4972951c7b30a5a1da2950c4ef08994a7e15880c0a53b113494dc68f0b254a660368028a42b1b6c31d85e0802703cc29680a125320ac406087370eaa004c90e81d324294a66139827503a60e84389875702d9485e0e99216a52f49c4222529588d6110a949c7e30a8d4a469318092a51f177c8989276a51b0a343c0528b80b24442944c2c70c5d4a1e3fd8802a50b0b0c1ba52838a4e1f4a940c4b300e60ac406c527f83b600a2428c7ab10a149f60cb8035015949ee2458548a4f3161c2c78668a4ef136c22352758d0615a42c95265a1be14b40b480110ed1487629680f302d9486601680a6a3af14cc41451b780b202fa8d6c28123c546a62588462a32f015c05f518780b203028bec49304e5454e2598073238d4356259807301b1432e292879a90ab0ae4876484d8362204c422c007017d210e2db82b90c2d094e129825b06e920fe259807301a520f6036843923c120de25a921883b307643cf482f805a461a416c09f235120ae05191d68e2b00e438a4829806a46b2413c67322f92096217926490431a748cb4813814646da3ffc69b21951fe60c591528b471a6c2d145a18d361682221c42f0885111e2178446888b10bc22244f98d3a13e23ebc69d21a91abe34b86ae8d571a5c35546ad8d2e1ab227dc69d09f51bb634c86ec88bf10c422f43a986620ea20b7c0a302dd059e051816682db028c0b6416b814605aa22bc43108ad1176218845c88b710c422d4169814605a2061c0a101850d061978340868b0cbc1a240bd814202f2062c0a1018902fe05080be88b310c422c40a7813e029a055c09f015502b604f80ac8f6312d490e47118f621c423d5c7b10f551f2641b87c88e8720dc3a147ad906e1f5a38bc7ad0e2d1d763d6875c8e971eb43a5473f8f5a1cfa3cdc83f0f35004e41f80128ed720fc3b547d98ff21f620ecc82103b11ff641087fe8ef720843bd47c790421f1a3fdc84510491fd642288428fdf21143fe47a5908a1e9207cc84d01f11df6426877c84471fd411147d18fea2152389c82f0e251f0641787c08ed320f43b4470f907a1c3a3e7c83d10251f3641e87ee8c9720b432547cb9056192a3e4c8270c951e7e414864a8acf1fec2b3448d8f9e12323cec7cd09191e6e3e5848c8ee31f4424647698f9212321abc79f06ad1d0e3ce83568e831e6c1ab42238ee2088a0ecc76903b103e63a080f88e231d0c07c40138e22004a38bc71700251c4e38980128e1f1c3c00950ed8946028487651c1808e113a8dfc43723810ff61fe91bea3371a8c8cd51498d424522311c4370c4545663519158a2771a8489d512f8d4644ba233c43908cd118621c84608ddf1a8437746f18d421bc2268c43b09a11bd635086f4820f0cf408345af8d4616ba2d9c6a30b6516ae35185aaa19b19f486650cf8d46433a2d6c6a30b5916c635185b088c710e42314571887a15c2225c4370895114621b8450889f10dc22745018d4a140216cc4b505b1477e32d91dea44b12bc9125147852a451a3bfc4370efd206603984b32205205e40b87f390321fca8d6c09f031603cc8d680aca4e70a248a252718f6a1c82937c289041d49b6258849aa3c301148f0526b85920dd240dc7f5103549a6144820ca4cf1bac30b51dd896a4772932c039050615f438a526380d201ac1ba5187a3b6020c1c39186a4c344c42ef525f808202ca393c7ad0e4d027613d85b5056209ca04dc09b002a027292ec5cb058e)) (q (ReplayFast.packedGroup 6 0x1d7c3aa90e1018602f424294cf800e05a2a66c34d0415532e12881db0415532607d8151024d531e0c78168a98b0aac2e294aca987162c2c28668a983011c22847a186620fdc3d054bf843a157c2d154bd835a51a2a5dc4b500e6169c23254b9876209d2a5bc295246d52d62db85bd25954c1603290e10f7e4c14060517d81ba0b1405a8015003245f406a429f81d60a7a9f3c483008203a425593e6a96714b40c48168a963010490fc297016947a603380db243e47a4a1554af8072110a943c471089516e62af85b9250e46829c6c5270f9a438499c81ad00ae4e32a56c1dd29570ec413b445b80be116aa54c2810151529e1ca8264a94b110ca51c7e90a8952863dd880f0bb9527e0ca92bd8a924af43f6549d820a1342a4dd1ab014d526605391ab02d5525e0ca9495a86e02aa9f0c37d27c14cee09987d680eb01d499d549386de0992a48c0910736057aa47c84d0e5120ee41d86aca91b017c2358082a91701743cc5489804600640935213809e484c109548788d24cc2a42c1dd0425520e26284e2a4db10e4936548182960742a3fc18726c951f603984b308c551ee220907ea68f00549a35479837e0d12a3bc04f024e008c108547589461162a39c1b1236d51c64cf89a10882268a09ac135020d51be34586e6a8db104c37a546b9d4e3ae42be8ed2a8d301649e18084a8cf04e409a8028a8cb00e4054546385a20b541ba54618b220a542cb51e1892a4782426d0df21c2129c426533180724cc2a2fc13d0051517635186a10c61516e712857d1cc54fae207840b23c9213e35a93eb0dbe1fd442744498e36192a103c20708921652a2cc065094603129c2c6732709515e3d18840a8ab00e48d88442a8a7126424894518d461a84315544f80ca01646ce544d80b20212a25c4990172512600c8276a88f01d42325445809e048238ac42f0e29510e17c878321d9339698b8813a1ba204a5ffcbff21da3392a20c72901514ad602c92b50e5150fe14086370bc150f64228168a877063c2968168a873065ca099437a246151aa1ac06508b550ce16b9032a863037c0595363830a4d8aa17c49902f209e2a16c039278943fe04a8097044e43faa15c095012e089c0aa5429a2421532073c04101cd509e3758558903b1ccc40e51cba39602b222cc06508b14ade29692b6a84b0a6ca11c5c504ed50863f4854aa83f1d743f6541d8a5a027c93287d30e521d74056816b04f60e84138541b805a01648c380bf23b6020c1fd812f05c2086c417541982ae0d2409054178e621cf40548001017d50560118276a82700d40cb80a6a823017c22c540f831e4d9601c80a6a55310bc01c84db032e029c394872d0e5e1da43db91212552111a3a2c14b030a03cc08a874521c2437c9b2540d81fa502e1d8817ea8130d148b3814ea80f08741255405a2d6082aa01c66f0d51500611985aca7ff01fc8c053fd844e097a9fdc029239a08b41ba46c38d861b1424d53f9802a007c10953f78b9649ca9fac6c10dcd4fce33986aca7e31afc8dc53ef8cee150c36f53ed80e612cc06a53eb8d6a1bb29f4c677070646729f3c06d08c6143404a53e59fe23fd436d8fe0a7c710443129148a7c3043c0a653df8b7e17e29eec0eb016d4f6e2938548a7b302840d88533274602fa9ebc03727ab0a0c05453d38002029a9e8c5b50da617e29e7c4d126190a7e025829e8fbf05243ef53cd8b7e17d29e5c7790f254de69bc91408aff091c3f7857ea79312642fb47ef8fde1dd2997c02f265d4f1e01693c5832a029a9e1d2b50e3d4f060c793bf8a5a151a9dec48d277744842a2530b8bfa17dc361930aa7731c4c39653b7834a02fa9dac05f25cb00b497253b3a1b602a29d8c52d0f354ebe98a86688f0743843c153ad894e06b4061521b8872486a9d5d0e127254ea600e8098a74f202c40887230eda1e2c0fb82fd0012071c04053a58b7e18ba9d1c73f0fa546be01984a308d646dc8d78444a607172c98153a182b6048a9cfc00901094a5e2358033252d4e760a38126a22b44540fb42bf87ea0afa9cdc01f04e54a5e884857d252d4e660038080a72f15a43344771901e1dc29cac03f0afa111a9c9c065094602fa9c8c4ff08c54e3e1b781c0a3d347a4207921ea71b155427a8462a43712c490d538b8572030a882c041220944462549110a713136c96b87e925814e1e36d854ca70b0dfc3555383818a0ac413a53818f9a1f8a9bfc7b90f7a1d24393937f022949c601e805f08d649c29bfc00701054df60799350a6f7016401e9271a65e49c496b5379881605fa96bc03d25ad039e0739377854e02d29bac5cf25854dce03b85ad08c14d060d69340a6e314ec29c936f8b061624334536da24212329b5c80902b94da696093390e7e1fb29b3c61510361cf29b2c05909114d8e0178059265e1c8438f875521c212229b0c1a5236d4d7e239844ca20b039c882535d8afa057287dc37502ae491a0aec5b721f5038603380e082ab05740aa8374a6b71a242c95359894a1da2935c0d324d603523a5c74b0fd94d5e2208922a5e707749795249859e4922935c40f24d503860709102a6ab1c843959218a6a70d6c0de5351835214cc0b452e583224b9499751b382b646ca92cc06f00e20dd23e5c1b724b114d629a853709c61f643e5534f8a3a048a3efc4c509f2138c8c187dea69b0144950534b8a5a) (ReplayFast.packedGroup 6 0xcc401c81872936059aad2c64f0cba165aacdc1950322308a0b9c3e102e60fa2682c5c518ea566c19a8039030e029c39490df26a2341261fcc3f02da3192ad1c195030e3112ad0c5c504ee52dc9835267894a499aacfc6890b2d491e0a8924681c312bc070559d832a4cc2acdc2c52972313204ec09d17ed56662b986d30bf9565e1a6820ca22b00fc88a540986fa50229ecc4a727b112260c28488a5670624959534b83124d2a932c0a324c9531e0c794c6a97b129ca5e48298a6620a2421c637108555f6017957ca39300c48e44459894611620dfc37f037d535e0c494d6aa5b1c0ca964745805e1d12a0cc04328314b8621792e081f30cd407c4567886a159a388c3350e2149de01e9276904f0cbc41345a584421692ab7c2992add54ee076953aa993010ca64552586fe5492a65c045299550d62519434a95b0a44a5654b181d252c29f9c37f27e54fc61fc93f0a43b063490e5261a4c21112a5bc5c5296d5646026844c8ae317342b85589892617e2abbc6450bf155d686e816e973300e45cc4a0d941627ac3828a0ca82b01b423c90f4a63f12ac66e5313826e070268ec75919c31cbc9b2409d813a33b266ec0ed2ad53236375855a98c3108c17c4c4b88060b72613c38d0855302e31b861497334c7c13e87310ede56123cec5c50bf11c5e2938554865b10e4255911a813b0cb468e84a9085e0284625852719c2312c2938c0b0e2e0564241804302da0cb468e8039085e027404a80ed187e315c07e879d184e10e425595908f3b028419a8333173102761968d1d095200e421780a1066a0ccc00f80570e1e1c4c39487390f3a02a404e80c0989731b40b68c4b18161c5c0ac8483008610bc050942d032a1cc439493b90ede015c032914f012a337411c80ed09564c4c6578c8d04fa55da613c06518c1302e9158c2724560cb468e84a9085e02842938c0b19c350b40d6872921c21f343b480c31857183c2ac4bb5876250540bd4b998e261ce48884a7785065612196c0a10e2e2ed4196847919c10cb60b6922b085e565c9dc8057095a31346158b9919c255d423185a90b4e066c27f80fd00860cb4198832f28320dd41d6817f14ee14ec29c83510cd12ed621780a100ca566238bc16d007210bc050833506662ed46268d0500b2129c293870f0e261c5c3e987290e7216d40549589018156669dc9597832a31d2646cc8d2b2e3154aa38c96a1eb011487a558984f656220b6c18f281e46ac0b6559788f63232acac2c7297105b619a833102d94ee619a833300724ee49b25189a31218aaac9c043087203f4ac8d4e30051563e2b490ceab1b0cd41978035032e045aac5c0fd2915562615894b8ab0f11ec8a7522b80720cd4197941309b648aaa66c04f29994c8e01c932328255616199832f006e07ea915c19724561cb2ac1c42f1059560626d9394aaff013405c557d866a0cbcabdc14b022555e623a91c0a3930ccc19791c8aaef0ccc197803703e555d625594dca6bb09fc9ae557383264e22ab8c28b07560b0c138556f8b8a0eac13a542b81c650aaab6c527287143d607690f4aad719142615569808a43d2ab3c2b9225955968d3927caac7055404c55618956118aaafc8350f4d557614d94d2a4bf03a492f555ba4aa021aaacc11b0051484602c93388dbf1c7442086dea24f10ec908426981be02d49f68269224d4df60c2937caaaf12ac23884c2aaab11f43bf5375810200240fb5227886e126c9139374aaa7140c23050e98c8643a2aa8c4310a4e127c3b4554f88fa1132aa6c57308954b4e07592d2a543014423e92a0aa97149c2a555498b8a09caaa3c4a72719551602384750899445688a8444aa870a349ee445988d61162a6cc1ad094e149ca6c554183064d02a9fc4a7017d54f62939358aa77190c23f90e8a9ab09f4056542b80ce4894a1594d490a30fe435f83a510a21bb20dfd525037e4e12a9cc0fd02f549fe21c807724fd4fde16393f6aa6f1aec36f55358cfa0d0aa99c3890d5554c61c486aeaa5f1e8c8a5552d8cda1aaaa95c21b048d54a633c8340aa4f19e41a155258ce60d0295ac4110de9486695a9218aa47043ca1c5521831202f2a8fc7f510654f5601c93d5234e4e52a8ec41121c9531e29694c7235602aaa8dc4d3088d4d56016805926aa0212a8cc38f0d22080c1aa55178ae64cc2a8ad51502d14c162519304a2b7456c0a75515890a02faa89c7230101544615285f8a857103ca1554d381d2534aa87c00302d1467e021919eaa1b08cc16e550b8d061ac240bc619102e154aa6cd4d90aa9542639f87f6aa0f06540555505834a061c06187370e561d54053800302cd0d1e022834704b2082aa81c2f707020be2a80c037263d53fe1ba9249075609c2a45c3b102f552062119480a81b066ca06405b80b6522aa7ec8330d5953ee02d8080a9f34a2c15c8782a8e7129ca3947838f060bdaa7bc04929eb0a5c05c54f381be4802a78c19321e153be2598073107e118c0d184f50aa91c6633e8718a9db172c31854eb80da025aa74c497005145f6146917c835701840d580bea9cf056404d53c3a786020aa72c417039948c600a9230a9c7007c2cd8464a9c3128422d526f808a49baa6fc4ab08f253760368464a9b715a42d554d98fee1cfc05f54d78a5a06940b554d580ce435aa69c041016953460c0802304e102f60d281cd0ec2))) (q (q (ReplayFast.packedGroup 6 0x49ac9398fd71eb217340ec85371df91506b20882505be00e404f842f18f231d474d93f71fe616dc254962128361ed43cd84430a823f8215dc73110360aec2548612853b0a745cc4535829614d28f9c23904192c1e16391f28a6b021c29a8b068a6f077421f804f2b4e0d34ade8573227a1644127825526621934a7f81830a6d59064128fb0ac7f503424c94b8ac7b20946be55d985120b1493992312bb149a619f9268837f1bdc0df563b86720cec13c5639858a435c00f9637851609cab1acdd72c6711ac85056318afa40d28d3d27d234e49da9d9d3b30bc931466278c5106e958be2538768a77b12949de45e18db61782b16c28b24b91d263dc8749023158ae00f801901291236246854ba242152a9dec6db0b6e027c21785272a7a4ef440384410bb958a632f86e6ac4f1a243735625878a09da937c25724dd588e6b48c411b854a8e95192d6ac430aec053561f97722edc1ba45dd8b6e18d42ee53c380b24f0ab0ec023003204a2a0dc7210e6e506ab0dc4910985178631a85e0ab5b18d4ad65619a3c6495499956178576478ab0ac29d2b2d584e9c99018ac2339f46208ecaac1f0a0c6ca560dab7a3d2215dc4a900b21ca439690e10e4602fc06082bb01054ece01c93b2ac1715cca42482fab76060215dc12f07f60aec4175609832a57eab03c18703524cbaafdc6db0a914e76afd81a92739581651084c1130d184e34c869b0c25580e021942a9eaf0d347ab523b84f245d491d54778ae651daaadc2432ab65402a70c4a50aa920b60ca93da8a6f03ec094453584720cfc106421f8a5a14d20ecc05f0072027c21780f30316029c998882d0e5215ec2ba84d70f7e4e7c38794e10a6e087c0ec55df81f6577a0ecc33303b1472e0cb86db239558062358214a367013c8d9549b830e526cafd55ff884607420e7c423039d318619b81268b7b18ec63045318b7a14c43b455fd846616c2afdc18726a144ae89594a8abf347b46c7501b84fa406aafbc38d06e957d60c3818b1dfd0d4e2788353024d507eaf9941f256d1fae3f585e4abe714b426d818d0a8d57c69028d70902b1e6c40a54b58b7652d2af7c4db128957b607d8028abd716dca9e539f8b6e12843b4537f8b6e12843cd51158066447c2be827f04861ef488a8727273d1d6e019814b25ae136c0c9937e8aaf1d6c2ab55e9847256f2af3c4070de91c3631d870cabcb4b5c26d8193285350a43dc55e3835214cc2ac55e19fc24b5c77e55df81fa06f2aeec19f29e91c3621186db0e19576e1ed8124a8ef134ca3b470b88461bac38545e18b6e1782974c211004604a22d0c55f25d21682aecc49301a91ffe3fd88030ffd575e1a69476a73b072c078939cabab12d435086a329db0b5ca7652618b6e18dc93051e7804603c48f355d387b20842ae8c57d1f6104060808028a4c300fc2be827f24c1573e19b833b0421573600194b2ab97067c05855c9866e0cec32a86650b2208420b3c0f302cd571e12c825106e957162a391fd81e247f2ae1c19b02fd570609b8374ab7b0774ade55bf805203ec92455bd85225332adbc29123d956b62db9260a5030be40d19280ab4f0a44a4255a385b64352233c4b308cd566e0c48033029603cc96d51e7a3ce05baab2c52d2ac955f60e887e50a991d6e37487b08eaf052c9be875b0eae1dbc9bac72326e955960c48546a65f108c0e652fb81fa066c091526b83ba49aa949c5270326136c949526b87620a44138523d82964df40c280f3247915560d485330aa9481614b83b1033a512c90280b8a4571e943a04f5383263d4a909c6eb16dd3d5e07e819b28893d4e26d92c09dbb15f413f85de9a0b1644348820a9977108c17e4caf80ce01148e64cab8ff232ac0c881971ead32ae3fc8edd1dcd325e02b92fd24613226296818f0a91315e24c85f898ab01c493544678d461a940398466989b14b42938d769887408426d8f0c9883559496b4c3f8b8a4bea611cfe1032e3bf260ac6a308cd2e860ca92c097330d34909820d028e08e4043431f841a4fe418f830901a92c1e0a5932f000e044a527c533035205aa0fcc33d067205fa0b6cfad031e3d4a04ec5c50be901f614c809d189a05b42b98d0500fa2e640fc8cbb298a48ac0b6857317320cc4607819b0b8a0ec4a5c8bb50196266a0fcc16d0ae600e4682807d173256dc39687b7088e134c6578c5518c901f6199832f007210bc04f8c571956310c60a8195285a03f40cd93b926621cc4396876f0f6e111c269807d03f22c1c644407d88d2015c11c807d229e2e820b6ca4f192e30fc611816d245656b46204c97949e56dc39791211976325c62ac195298a3152611c0392b46029c3968747191e3114ad381a3244a2e94abe94851845325ea628c970a4e152436995aea6b303f40cd8b06997753146474caf83060654acd8c8f01fa2c1e027834d0251293e6578331065e09f4ad78ced18ea065452783cb07ba2c1a527c331065e293c1e28a50995f341462b8d05085e027c655942d032a1ca43978caf2242149c2a486d30bfa17ec31f85b526b232eaaddc53b25d93136626816d19d956e621186dcab6f5314647942d18a956d610995b3878a17ea5dac5c5176956c6011817a982b30549158caa9887310c0b68caaab5f17142fd55ad98125216027834d29093416682809cab5713f433455a98036009c10555a7866a) (ReplayFast.packedGroup 6 0x403a53cca95148a07bc53c515d806e00d47834bc98546572a5e3cbc9178e0dd287dc2c525dd346621e84970bf2567c2fb4d15808a054264bc7550fe2156263fc48b0ab131f63db84468b8317e42fe85c10b2d09560ca825482db06540b64c61830e3e4a61fd24721f5261e63e8c7f06e921163d783e0900b04dc0de474d8e9a17ea3a7c5970d221a3ca44474d878a0f2c0904429992e06540c38d7483cf01b4ac3414d87b2049a07cc1a5108a52ca045c1e70e9e022c01c814c81171d343a781e7011609ec21492e1100a370c7f0819101f12016970805925ca3f8207cc0f9266110a679b8efd032a10a23a6c08b0e991d3e32281e68e9b39f49708eca8aff11e498f45638dd626aa271c06d08f255820f3c08b026a3d1c97090ae825b079c09643a3831e2132188c52b0a91087e1c38059230e02fc10d8c6081f315cc402848319b9022e07c86450115086615285fd0dca4c2a0d7c645187d022e01c808b029b02a439687b7252103e60458135007203e4021814d02b203b4241829d012a015c036909d09463fc4054898713921ca418890e113c2071405f414d826a3b4a07cc08b026a00e416f80f903ca345468c8ed31ba6585c9fb90c4825b08642b1857e81f3022c0848135007210bc04f8d151a323b4c8188dd32c32478c02c87290e5a515487090df0e461edca268445070e08f40f3867b0af21c3c09680f9029a4ce485d40f9898e1d343a7879901f21c748c181af043e0e8c97384e2a19712ac9c64c61825e0fec8ae456b83be09e2214c64521950cae25393c28117022c21f832b0c8a432c322842886570cac09a8d171a3603b4241829d233e096c2b5432b81160cac32290cb087e10a60c3819504f63e3c2e28c3f076217e437295a08657022c09a80391ba63b4c1958239297a42ea195c13506564d5499881ed0ae65854818432b826a065485742bb894a149c6304255830e3e42045c135087e0aec045825b04ae010c13d8c7718f63fc432285c5187e17e4ad286890b2e568489381e30756498caf68252811703b4021825504f631dc63d8ff10c8a0cac213842924c6022c5dc42bb8576060c6c48e9b26aa4cc411c857303da58547d842bba24a3a6c92e82bb04724d546c442bb84f6362415d9355266207b47d85291888a15cc61f525d8c8a09ec21f85c5187e17e43448fe12b42063c1d88f58a24b04d47f84f5b9fc6063c7ad510783c604dc9d750cbaa2e30fa6b7c1a529653416161956e992f35bc6c24c8f8b8a04941e282770046323a649c4a90a6606c4a134c8f8032048a630c6eb0aa52ee602180972692026a191c33d18c1059e24190f482af066c8a0413582ce03b409a828b090627220a8c3370676082a045c0430646024c0ab815101160dd40ef82c124ba09cc11b85cd0b550c8e1618427064515ae00f957124c50a7624194e684ab11e4a7541d98b96449209ac27b02ce174421f80ed03b2095412b804524de0774ab8834704160cdc1a785910cb2198c21e856b2522498c01494ad026909560ec82831e1a4b8481041d982ce07640b3828304aa00e414e80a726621cbc2ed912120424f6c814429d832a408212acfb103b3095cade4167853a07642e8843f02ce039425782c5051207748a280d721ae09c42e6801500e201bc20582551a0a576212ac2552c3d059e14e81d90072059c6c48d510152515439484d32c46370c0ca93591af221346e5424f832a06446b24167853a076401c827b191e2edc5dc8d891aa20774138926b074235e40c39337034a029c6dc8729049e437c0b38d68991f323c158829d03b24fdc6a88dd5192612a40ec8039014e1ca487080c3035a372a647c1d91b110a7614e81d90072583c647911f0f7a1ccc0568c93832a370a647c1d91b291506145963e853b0764b1e424f83ba55c4ade824f0872077402795bd04aa0dd403a95ec83b30a74072854100720764054872d0e461c542b98c8f01ca015c8834c8fa3b608e4aec429d80720764054829d191e00e4054872921c2584402c933925ca3cfa647c72d0f6e578214ec1d90a8200e4054872d0e46515426987150ae60a725ccc19503223c2a2a0c03903b202a4396872328aa134c4128fb10a823a9c07282c51032435c80c801d002a007c02b821501064b9411c81471e1a049c145827107760c8a2a0c8251f621ca48708059267240a229bc3372bed14d616391e483b307642a042bb807258541a694cd0ae6008c22294450f7a051c393933283b3076413d85d100720aec07282c521ae015c9728535014e4cc439685730e46325a29ac2c5030e14d49358eea8a6b0b140ee8271067249cc2e6853685774fdc0ec827b05be00e45cc80a726621cb42b987230e8e14d46479355057608e4b064c8fa90a39f25ccc1d904f606540c88ecb1e6e016401c8b990472021439087b52c1611125ccc1dd299915060ec827b104a150425780e5007210bc162881921ae035c00f80570346497413992e50b6a40648198f0d2c7e12847b28187283a40822a0c1d904f6209416f80391d4e01649728f0d0a8240cc25682c70b964974b1f8275004e3d941d091f1030e069429294988a8320942db8541057716dc02c88250072027c21793b9014e4cc42eb82ba8a8312a404f842f030e06546478c931ec2506c865940c83b309ec41285d12c8215040728c7718f24fdc16288191fe6)) (q (ReplayFast.packedGroup 6 0x403c0268759203209a4753805918863c347d8814b20525504059475998863c3464d8d951f62052c3ac8f650aaa38943e3900f009a40a402f902103264d04753819d2861326e3e3900f1f6215547129029193e326c92f924708fe4f9c0c18ea72b22406481084d319391d666218f0d0f8e403c7d885551c4a40a464f8c9b26fa06a43ac873b2196365492393e72c263a9a865d02918863c347d887c7201e1554712802f247a326623e94ea988740847d8902921963d940d487c7201e310c39d90ff1b2a51cc64c8ea6a1ff15547128557193e326c074924708fe3a9c8cb92e698873ec48658c431ec9432e2aa967a8f8f3ec42aa8e250f8e3c34abc90212052155471285570352310c39d8c991d4e46dc9c980bf1b2a406402b80e9206311e48cf4c998aaa389406f91369887062481481a90a4e155471280490eb21d9489094b30396151c078814709a6067c09147c78f8e11a40848fb10aaa38948148c9f193632646ca925f00824f9c8f4818320323a9c8108c43193b01949b44c998f8e11a47d885551c4a40a42ab846b203240842938f530fc61f349c68ea701be53ba3e3cfb1205255cc8104555a0421f1c80790310e523ec48708c992042155475390290aae06b49c990cb203132663e3900f007240842aa8ea72052155c64c8c9d08d24b8487f87290e5a438439184831b2a016404293332672087a87fc7c7201e4084818d42d1f611f1e23e87c7269a3c323e3c5551d4e1f1c6ca8059204240a4a09872921c24ce47d847c7a04240a42aa8ea708fe011c22684d32d0a3ec22aacfb120421f1c8018555201e11f487f8d95205206549e3872f0eca44845d084d3089a0144786814b2bfe40d23e3c555201e11f487f8d95095e40a4072956b206240842938195278e40d439791212bf515562aa9021032a3ec22aac42f21fe3654016809f2052155c64c8c9d26ca1ca4396872f0f9a1edc89096871e1a408429387690a8e15247d890350cee1354b37844508d211ac80c947d29de13d428584c10aaa154c7b286f90dee066c54e46278c4e08cc3e3568782124d9439791212d1240a287fd029193e326c923900f21fe5a1c9b2872f22425a268108c4325815a1e87f8f0d03223ec287fc0e100ce47ec0718043090643fab42cba1032a4da43f680012d071ccc9e25681852e55fa1dac53b076959fe02391c1089a1a3cb36567d85720be2b3dd2051c4959e6024829b033e02e2b3bc039085e027c29687690e525962b3ac01500ee4b34227566d8b9a164aabcd2051ec944de0cf9136a9770a04a8387310e5e203c8909215091658222abc5571d4e129c814543381d643a22abd66d08ee40a4b3680732866435c07290032af23894a5d903123f6365401694a90e521f3486a81a3094a40cc242947d09ea13042ab5433a0521294a195579a0521294819966d00e6037c8e35545aaf24a6caa2567188ee130aa5dd4bb2cdb59c480c54bba052129481994bb08ee43aaa5dd029094a40cc31f92f50b7e3ec464f8c9b01be038c0728e251b2a400cb368f650a7214ec8108195278e1cbc89093db25821b4c26985f50ae64dbc8079331188611a4a5d947d0cd21434348967383360492b38c49f205159be2b085d30d6e4b2ab36d66d1c4a59bc0d4967326a2000cb3a872f0eca59c2b3ad659204159ce0d4966f21be1d7cb38d32f206959b606f966d033e0abc96e8f0d0f02534c015900f1b2a310c91e9028acdf060c0c38e252cdb037c992566b805a02b2b34c19d23ed15be117856f0b5d56fe0d29392a4f702ac398872f101e448493d85e290770774adf47a1825e1e8441d566786824f2c125434586fa043c1a247ff8d36157c3ff5665897e17e2b31c04f069a084a09cc1370272034ab30c6f713d1597e36d91d0acbb035420780d2984759746118e18acbb597472981911e6d59760c981951be1596e35f83a4acb3063c053413d899a04f4083553f80b254fab2bc2b1051609c2b2ac6e707c1594e03984b308c959463aa8168ac9f0d941ac826506760cdc02582ad04155936121912c9a570ac415c8d2aac97578468b5649ac82345ab23c14b12fd591619d8339260534ae19d833923ca34aab21c27b2c79590614c963d86760ce4a115623852658861b2836306760ce413882770b960b72a12c33b06725092b0cc437009a4732b0bd0e326c9480e9018180ac2b0674b08453586760ce429a561186c60d9c19c833d2c1b07040bd560b8e0e0732afbc2a11a294eae9d58728abdb06b466255e186760ce41479422abb30ac48f24d1584ae3452ae5c6d30a91570e16684b50b7e190431655a1833604a2acfc36506c60d641b3961ea5330cec19e84392531561e033931e8647010c0ac8322aae31ca4a1655618ebe072a1dac0fd076a570a3e3c56d0b591e7e3e3879eaa2f064c71d4bc9830e3dda3a7c1e30e9d037606e8049179153ae269959098fb31f439654e78da61532a4cc2c505160ec41384c9783524df42998c96a9131cac9e354858b8a4bfa8fcc3b1297209c424991f8a3af06a48eb541d88d64ed2a0dc0fd2b85159e29681892bf5075e0eb85668bc3178483e45dd8db617729e1d1a71b854ebe14594b885470a8c0ce93dca6ab1f8c9ed5349890650aa98fc437008e4732973d13f0086025408e9590a523120cb01525d8eba1fda923c04708fe50aa54ace3f0506) (q (ReplayFast.packedGroup 6 0x188c324831d0d5a0e244e04623adfe188c81d49cf8a3a0e441e883bb079a147c27089cf2dc20f3cb7e94712dde1104b7986f7080e27ea4e7c3cf07a227c44cf85db0dee5bcc20389f2939b20cc3fa89dd139a27c44e789da93bb27744fc89cf8d76176c37049cd88825bf4141864889c327544e489cf13ae272c337844116721bdc38189d913a614348b889cd063a13144dc84e10712460ca7e5701879a0eec13e828319ee413c1388427058214dab7fcd951ffd5b8e12b96e2adfb112c8384649907220cc3fe91830b02192427056f3adc20f341dd8cf71fc614dc0c88f39023e5bcab7dc6bb074e515ca9b4c55884e5bda068c37118aa06f406856f9869a046c1e6842707763254b7bd4e90a6d5bce08d94e89673275c4ea96f30cea1aa642388350d512c0e58196bf16715bd62be9058ad935bd41418cf72d915bd664a96c8a9d353a40ef823104e136566ca8e5504fe3882976d41b076a4bb2a74c1df29d209dab79c9d7138a27543369536ade3125401456ef93f2280422089f0addb1014b2d80e108555bae7e581911e49078621e83370a6e498c0f08028add35a6421556e789324082b6fc251041d45be8b796df1c0a06547ac56e58362507ab6fd6df22dd5b8e0229231012d5b861e883cd2b5d2f265e48fc6adbf06240c78e18adaf01c41b483712dad5b767ef8e51030e3e32b6dce11032637a2b6cc4970bf55b5e9fd80d4a643065ca09932102310e9e1fb83a6adab211c41a86aaada720d4a9849a1934219c44d356d1935226ac37b89a6ad9f19c433b8aa2ad9b10140de56cb880608c429b56c98a6e0b040ef94e904f14ceeb6387030dee2a82107c1db041d3156a9c817f18aa5af22a8c551267528fea2d8e3e83db07b452f8a5514b61754a3d41ed83da291451f85d728f52ee61298bb8ad8f2a7c55186fd154d31562488c54a79f17e462b93cead7b1014b5e56c5886e5b0e2f68590ad831a842038536ad7f100c35182330a6d5af6b0681b8aab346fc0af42c9845e08d411440d180e20b240684229823e5562112c2290449452e3d2914aa9d711a4a755561834a2134ab05683ad061fb2b5dcf5303261fb43b381caad73064c9b456b78db64f6ab5ac05929b15ace39f9210865706b419556b1a1c64ce2987c039261e4ce2988c0332622478aae1c5bf05b20b34ae1916501ae18bc87385f482570194251812aa45f4f1c0ca922e81b7010406d80b4ad5f06b481a4225844a00a2357c6af134d1b2636486eead1715f4b4556ad89b650e2b55c22705b9446625a91188277458420981bb0382493409d817e83fb171413a41f580620202002c1fd000a07d2b54c2692d4f41341218dc2ad4b15f483756a38092442a4dac1a91369450e3279142aba3198c32e853c959757447f84abd95922af43048acaad3f10e4b4f56a1835a06947cb569f8956126ab4ec1ef04d15a6e22a8dbcad330da41ad825cad2f13d49c6c4a7032a4e32b4ad5470e524f1ab49c187109a1ca4a3f56918352061c8bc947ead1f11fc87553098f4655e286ed30921ba51cab46c01508994aa604f8527094e4aa2b45c28318855a2626d956c82ab008c0c0406b8136025c0358154a1a30b6c8685687acb2063ca47567ba2c24792b18d0c72c62420ab2fc337071e0dd2b2dc405038148ee1dc923aa32b19cc8ca938499371bfc3808af697232db45c88c9b16dd584e1ae836f2542057a23ac04708ea01b404c55d3848609a2acac57d04d12db63748b6c9a3310dc68c4353809e0d4a91ec02f24792ed614c8bb4908712a44215437895a50daac3c39923214de607e9378868b19fc1a2557987f2596a923d587248d457601c915ca037172c80d552d871254b2009c18d002516e62bd85b8a40f00fc9034817894a205aab5c6c90935550639b872b2a01544e079818d19c953be121802d2a02436439680092a2552ce3678668a7a745dc9b2538da71a536439493d2825718bc31582b10b3a04aaa1fc4a7014243843b4800b26714e7e218939ea4cb063c25481a524ca1ca49e2800100064acaa1bc43723e150c624091a2a7fb00c41218084a71711143f485488ee316dc3b8815ca69b198c2c953338c56462492652e78526534a95fc50328f94a9e2db943ea46f0ae496c51e988d64c128cbc4e9089943fe026910aa1970a0c31a85b72cbd40d6254938aa0671884897502981ca435a80dc28b2b292e3e140901a971b005c9534b67971a2d9c5b48707171d2d9e37c870116cd2e365c58b650df62e32810c291246d39b67358e390c6e39b280cc4db032e50dc93e500f806e02a2801c3d31f630efc13b4f65aba6083a786c62508221bc2753c68922e61662712c017003a025a6cac27d0502408a3e3c7c720fd32762048276972f326c5c88b7199362e5a5b6cb711722326c5b64b718dfa1c0437c8b70972f1c1c5cb4c9b8e121bfc64d4b6d8dfa1bdc5b64c9b8e0a2e5263ec70117212c7637e87011639310e01c8c7d01591f1e14182811ff91e0e01c92bf088d1d6683f8e2b04fe387a2abc7830181155618493fc84d33ec413484af1d4e12ac80c8065095a40cc8148557035a4ce439d87f32042149c2ac86eb206909a62aa8e252052155c7d887c7201e01346218f0d193636540a58759203209a475381ad236e1cec3b28c9d01d6400c0e79034993f064c9a04c9d993636542aa8e250f8e) (ReplayFast.packedGroup 6 0xf34594851f168619c41c488e307221a8420396c10a1a10ac10b8b2f05be4604356807b1062057c28e8801023e046c1648b2304aa2cec2d28b04864b18cc2a18ad3164e2c2ca9686bb10621e8c1d38ab1080a10ac3fc8b2b059604ec0728324939b1e8c42589cc93eb19c43368b8a8ddb1afc1fc87a31096273c3768a730c0a5afc54d49df8d76176436e96cf0cda2a424eeca5d2a5a297a4edca5114fe2a0c5428a7d1502176435a96cf0d521b724e7c3f5074927361e883f90d7e0e9c9f886ed02c25b3455e8ac92d7e181456349cb906254c24dac3890cda5b54a9b47f9a7e20584b66416d8cee05b23b1d6792afe16523a4d6792afe1662335cbc91c75114622691750b31095620196cb27f5094e21b843d279e1662107c03d24ee136c3a440d1add63844a8b8de8816332ac1298e011bda061470a40919c721b6c71a408f808a5b7a035c51500d502360468f551de902360c481931dc501ae1078091011e02341a6806b2dc20f341e783d10162398c068830b2c7e399c8b786db152d03467338e3304d21b6c13f8b348163023408f834d0a3a114403596e1147d0246046811f079a0f3c058851d08a20d3403596e10122034470d8e110afa3832068c39107a20eec1e783cd2dc21474035808d069a047c228808f0162024412a8337023619ac0a38763084e14dc068945b1bfe377471e81892ac11d8e3b18e1f1bfe39047228e2b031209fc36d8a5e8ec751c40c48e070afa37ea12acbe3179e15f45ea4091811a047c1e683cf0162023c28e8451023601acb7083bb07a20e4419b809104aa5b345f0866a84ab54e412a8e071bfe382c36d96ee84ab062454b8a310352397436d8e608123386c5e68e1d0cd61b6cb668df9158a2a5c0b18b5a811f023408f811b00d60f341e783bb07220cdc0478091016238540588bdb04aa19aea9c941b2d7a1f2c24884952dad09560588e012d9a26d47284091811a0564047808d069a01acb7083cd04aa037c0488e211a7603947178d9504862b5212ac08d0236047c03583cd0776083c5ed8c5501dd083e046811f04a9023e28e808d023e11441a6806b2dc20f341e780b9011d046683896a52015023e72a8e3b0afa3882046c06b079a0f3c1c8808d02be083c729808d079e0f341e8808f0a3a0e44046815f079e0f341079559023201ac1e8866b2dde5b6c4d4466b8bb61b6c70e8df70326268a1d4c42720b9094e129917b1bc5094e0c981891bc10466046806b2dc20f341e78391028e0cfc0af9559041e386c72a8e411be600f426d819302321d1c3f38f531cb9083e02080b0811b083c1c8815f011a556403596e1082e051c19f82551c3639547208df309b600f40c981190e8e1d8c0e8420f8722057c046949100d6094c107842723a609a413f82551c65083e1c8815f011a5564a48806b2dc20f341e7825517c2394c6f88e3f184614dc26d820f147e2a3a12ac3cd079e02e2129c39102be0234aac806b079a0f3c05c8e531be238fc61184db14a90786a8f953682db54dc9f786b5162901ae28e83cd079e105c1c8814704a601acaac80a51846294c52c8a5501561104397922d1f9501ae129806b0a3a5b841e683cf0776047c08d834d01220784228825502da07b212aca5314b251ec52a41ed84aa3d6a048c091063609820f0c51d023e11441a6825300d60294b7083cd079e0f440f08321061609a4b1f916f14a607b452c41e18a3a047c228834d04a6147cb7083cd079e0eec1e88391075219ac1a8834d0236047c05283cf07760e440a3833719e609a4826916f2d4a53bca9c92ed1b8610140f0466b832a3f2c01c80a90e5a1edc1348acb272a150c59a43a994ba29645288a370cde0e24356917110624c245304253adc2094c08f811b069a0ea4141826887530ea482c864984fa09a21d4c3cd0776109c68d96f684a7094c03596e10722051c19f955907523d1c01a924b26410ea61c8815f011a52441d44623806a4c82129c06b2dc20e44129949102be023485783a98506474c1344253814a5b841dd811f02360d346ca82532046413cb808427003e5b22129c0a5079a0eec14196ff192a31520b6d53928365af424c80cb04e901ae28e96e1079a0f3c1dd83d1082e0e440a383a9011e01ac0af850d023e046c1a6845104a606540b69539080a5af4a3e862305020a0c7d38fa91afa13847d54623a9d2261a129c9a9134651c412985db006e4042035c3d1079e0f341d4808f0a3e1474b7094c100d6056431189a9134651c42ed907e8c4706540cb8ef305023bfa129c9a9134651c405385db0e5e48b47e6416d832a05b41418f5a811f275c4ca8543139501ae0ac83cd2dc6038421382df00f60f3c1dd839106aa01ac326866b002e023c29b960d042e32ac4d39181132501ae1e68337084e5b8c1aa864d04a601aa270c46b02690ea628f80a50a3a0f341e783bb07a20e442708623134627fc4fa89df140219b435d864905020a0c4e6850d02be1fe44fe83a90f4e1eb4a4181911f7649bc7d649cdadc2047c1a696f92dfd1926b7083cf07763f8cb798187032210147c895391e71188e1c883d107760f3428e851f09c25b8431189ef13ee282422085db2df9188e1c883d107760f3428e851f09c25b84311866f139a500a311c66f07220f441dd83cd0a3a147c27080a52dc2273c14082830bb6175cb7789f9140a))))) (q (q (q (ReplayFast.packedGroup 6 0x26f42be8ccb07eb11c43bf43eb9a4a32d41ac836507220994164836301be12fc2158c770846588c33286550582164c1348ae50efe0e962be8cca857b0d641b2839104ca0b24332865506ce114c65a8bb7074a037c03c96190b22332c15e83a9a52e09a21d2d2010cca19542c98269252e55546654391a9620b22192c87905971bfc43a42c98c8632d432182cb06b20d9412f829105910b2e165833b066e0c94022829104150c9631f82cb1a2e1954332859310460cec19c8bdf064a1cc43c48d2518ee57642de4325a952403c01c8c8a859718fcb2282cb1a2e2fe4acf833b06722f7c8d687310e52203c8708325090e57648c343259a4a485467742cb8c8632d2164d6452c410b06ae9959e857b012cae7428788260504869865f0a0109561fd812f0f31094e01c91b1088d09260b691710c8e12b431842478bce59b208fc6d1224d03762e0859480d7091c03580dd2a32047c28e82030a2a11342ca424787a20f341c8806b01ba080c3ce81b9863a046e957842a81bb0e441e6811b02da03741dd81fc81bb046c06e83cf07760e440dc815f24be147412441b9823e0e4428a811b02da0d34035869107761474228411b87220eec035811b0f5e5b9c1c883cf079a046c03587af02be497c06e80b1077614740bf8e2503c2482a08dc06b07a20eec1e783cd0d2203741a6811b0cb21d240dc85928237046c19b839107a20f3403586910a2a0d34286811f04a6095412342858dee270a124c0b12dda05ec2608e24848f037403583cd079e0eec1e88391048e057c92f8c22848f1a441a68763037245d42c941b998ae506c8b740dd837203741e7851f072207844d340dd8a3e0f3c1c881b902da037428a83bb07a20a141238a491476291438186a913bd091e1e883cf0a3e14541428391037205b406e83bb048e2a0c54f824926762a9ca9986ed1061092620182cb0855091e1e883cf0a3e14541c88403085605b41e683bb048e0b04b604247850a4ceca9989db10661fd44ef8aa107f2452a0dcc3cf037228e4123851d14cd091e1e883cf14e60eec53186bb0a3e29c43368391049220c43d1824705be10ac1f583a4848f14541e78a690a3e29c41e88a730cda092441987f5230620e43bc88310fba0e2434b83bb14c61aec198806b0d220e441439181048e01ec0f2815f0a1a042453584c50e3a13942ae843f08d6166441085d1145a1b742d286f714e90a1e1e883cf14e6085c10e96c114da29d435186f7075214da0dcc0dd0a2a147c1e683cf07760f441c881b8850b5b3c3368a92837306e44c989a91342269c143899a837306e4215840709820a12143c2492abe4532142c285153a291499d82e120b90a16172905d26765b1c0f5c6f9154906e616f842706420c940f58aa315062a4c52496cf043606e4133c831049106e61fa87a30efa273cabc82bd0d6606e455341eb8bb20b2454888a511462a0452396cf0d760fd48a6821b0f521eac133877b10920af414282870dc2182c30181eb0a7e1da495d42c98e060b2451d914d28ae277a164c2c92a590c9654e8a9f148a27d412482c98cda20c441c88330f46207c3fa914d14fe1c0c2ec89db0dba18f435981b98bfe1bc206ec51f079a0f3c1dd83d10722037452e8a5f14a228dc34b8389132a078452682c90642296c4ee81b910610b2651b8a5114be2974215840714c21bdc98489ca83c3100c185842a8373212c19883fd07ea086c53087990a1a169452b8133145505b6201830d0855037628a851f079a0eec1e8839102da037459f8adb16862ca458989d70ce20c842159171080a2d1c55b86bf059103760b6851f079a03740dc8b3d03c2143459641e18a3e0f341c883bb16221aec19283f7080a078421543f7968a2ad41d387a70fc21542192d17103c30c844ea41b981ba05b41e683bb072207845878acd03722c548b88321138906e637b86b50371078606e86770a8605b41e683bb07221aec0f08ad7064a2b7437b84e727de21043d187f8864b45c419089b883c31aec33b81e105930e9c3d3883504930e2435641e1879a0e4416481e104910b261e68391080e16942158ab3064226ba124cb4115721014215832113b1078635d86f7037307849f740dd8a2a147c1e683bb07222b4c5938b0b07121aec1648b2b0dee092419283a727e22ac40b08189031e063420281b91c3a3c0c06e842a864b5b4c3d342c98a2a0eec1e68b0b0662147c593869707225b0428685a5042e2c9455883f7074e04cc91542498a2a0eec1e68b0b0a3e26d459341e1ada6211a0b6c5150a3e0f341e783bb07220b24192816d15a62c9c585952d0cda1c0c0f0416d87220eec1e783cd0a3e1454164832500d619dc0b684072d821434215821705be1694124870309ce54b41c4883910661de48c187f5048e54dc0f28b0d0f5e0424a4144e7959a5bec554424982da5b0410b86770a3e01ac1e683bb07222b645888b2d06621aec34e84c5156a0e9c3d387ab0eee1eb43e488490aba1b842e884e70f5e057c0f2807b0491139e3488109069a139c21f85988b4b101cb7690d32d9a0ed40af416d8cee147c1e683bb02da2c445a286f907f2213c3048605160505b6381816d108e210441a87a32a5a2b7456686b50ff20e9c55442c98c66145428f83cd07760f4456d8b4316522c4c1c4867105922d1c37e89cd10621aaa164c3d10a2a) (ReplayFast.packedGroup 6 0x19d435b85610c95277626d842f0a8e1f8c3f387690f6e16d4963927693b747d43cd93d10a91273e29386be939b18d43f5c6db0fd65ada4e5c4d32a992716140815d100e2044870873322220004a5449b58a4e4af24d1c55905621ba4317477b84fe090c3bd49a1876e0b0c9014999836251cc2999574914b204ca3948a3a8e606c429980f32ca21cda009c0650025213e139827503c60ecc961484ba43a48a493b41038502040c7f8483b8b9e0ecc81043e997e2119c631410387d209f408182690b1a3f2a0a2c06723c1040e13d85c507d209f416f81030c9252b42b993311eb2063ca5b85c5228a10242c581dd2c7a0ecc655804f2b7a089c63587f92986449cae3834701fe04fca33814300d20512081c26908d258f42e280a5228a52dc2c28103280220ec4278c7b10963f5a427c46b1b1120ee0528469020617148a294b708120ac4b1e8045107631eca1594ad1d360b747ac90ed04a21cdcade872b1dfa062c9b241038b8a4514a5b84090b160774b1e92eb0c7e12b487593df28a203bc3718347008a530c893926328c6040c014484b876612acb4f8461108f132ca61483b8b0a17148a29401296e10242c581dd2c7a0114a6f8c6307660d1ca1594c3224e498c16e802904a2532c2678e25078a126c25c85f8906b11f48d143e984fa0fa413446af876209dc0f192ec87d309ec2e280a505be45140ee95a7296e531465581a1106a08341098227008a0fa41e0883b27c6462c13283770982268c4ce89a7133226ac86686ff22c620cc357483b84f617da1f4c227294e0fa241ac27b296e1714ad9481f8cea59ba116c22d05b91fe6a5b83b303ba451cad394cd069a15cca618227266203fc89c818328891eae01c87aa8feb129c15c86eb0c311f4eb2e81bc8f930d6c16e45a980ee16a423247af8c7e18ba3d6c29b2a911eae98294408f530a6c06d477d8a4e4aac36d93bb10191dee31b94f88ef3051c311420f867e083a3bbc28323c51d8e41185692a891d2688692a48ddb43ec162801f20511b76256864501ca0b349f695c28d7f0284b1746bb809e20ea355c32f07e243e4a9446a9a2ce4672348c407249919c61a6804f25d104fe207813e8c7b103cae04345868a459c9f0460b80860252028c12700a2013c2cb43938d0e0e4c1aa41438286517a304c67b068a16043fe8792829f04c40a746038262131408784fb22d2053a2ecc6c9230a17e22e0c3a50b7b124c66545a58da64af22c9c46b01151576235845a8aaf052c079934a8927124cb258cb48aa303ac2614543aa8e1ca229ac47708c9124e187836506c60d641b3961f196a14d40758493196a14d4b518c2d18ee33bcab98d068a7f12acb38449382a211a4235961b0986338c249969e8a6b0c3c5ef8bb718ee33bc0ca93c70e5e448468396b71a4911462db84a90fa50c3e29a84510bfe32d42a191df29be578488280e117f2338c134806517be0c3c63b930f1a0d14d61d28cca88a332d422885350a7e32d22a1c3a5196a57dc12b80452b9114d62a18cb5074a332c24180ed06ce03841b181c102a20ce419e961b030214d46009693189d150e65a8535190114fe29a910517c9121e07690e8874b32d41d280470cca1954076882308fe113428a809b04ae57842c943a5996a07e41b2836306b20d9cb0f802d074a121a29bc28309cf1b6c93d448798ee2fe402c8d0726721cdc39593c519dd0e960a883a488a314d46874427a1c654fa1fec187034a26421d2c47d063d07e623e81f8863f039488741f9a1fe2f640fc80ed01ca2e6c5e18bcb00b24a845e2819302964d045ee41f9a1fe05441b2836306b20d9c87484c32c362f9424e8bdd063e07e45e392a117962fa45e286eb192d0c7e87f8151098612bcb0d836306ce0ce419e92a1038206040d042c1a6c653ac3a242bd8906130a131cb6d172e2dd20a8c263196a054413d963d057a054468b827f04d10af60f28151063e345c1408bdf02a2098c13d86650caa0d941ac866729a6099415e82c10b26588406f8781226e322c1d284f31822324426d8af2863f590c0a8430f97be0a0c68b42bd8cca195419d833704160834029859084c719140a8827b0cc2195419d8339066e09c4186965482a359241fe815105120d641b2836706c60ff418780e102a2098cb0f8bdf005a0c6418193ed19c6349421382bd074a332c23595ac857b17440a886550cca164c18783fd060640a400a828d88fa113a131c28d07f905462e883fd0cca195419d833904c6164c2c8805302a1098e69283fd061e03841b28359095e0cdc18f826306c6198415e86f108a22cdc584969d15b9114621386eb1a0d0c3e21383fd057a1994330865506c60d64187864523be1bc48c884511a2a164c4118d171a4a0e945988b371666184437f8b01061a2c62228c28b07f90e961d2826882a305441848270861f0d941fe835906c60c3c213833b06ce0ce45fc961f17be12a402c91e30e524384b2b80c0861f11441fe828d07fa0cec19c8781061e09c2228cccb07fa1914228842707fa18ccb518d17185a16dc2be928f19dd11461fe829f04d1109e15e8d1e87fb590415e864687f711dcb2943f788e2594a164c02d059202a21f5d1e321b605721c8c2b90952155a164d2552c010af616494251a2e14d415e82c906b20d941c882650cca195465a8ce307d64804160859304d2)) (q (ReplayFast.packedGroup 6 0x56a41ca89f7085510b61ca96e8802752c45598439002610b41548a5323fe2b6a216c01303ca52c4559843923ee0aa4b348a53030647fc7fa842d1b7e35ec6e48d571ada03cc2518065256510b62168439156e3ccc76490931f16136c3a24ab788d6017c01f8e83186e30ec7778f3d0142128cadf81a50a5a4acc39b91af01ee47d43cd857b2cde152201fc75b1f2a4d8c7664013959a4174a588ab3092e10b4013801b08720a5c90280b5017209dc06f819f07422b6c56b8ab708d636646bd8dc91aae35b401f84a300252ade799901d21262adc7c54adb9ff2376456d90b71db64dec7a74ad7a9622acc00d843915ae36346df8d99223e0a5c90287b3016a35ec87080df2b7e355a56bc01b15e2577456b4af1a22a2aca56dd0a508d6376256bd4b115663ed46cc8f130eb6409a1d4c43920ba375c85083a9218d2b4e9ab891e959b006c8854ac9892e1eba563c01b016a0f4c0594ac58872428255ec497004e006cada4ab9892e0a9451d4ab78afa212a55ac28121c6478a559c43721052a863448590908f003c00490df21c22aca3dec35f236905562e283b10532055413b47af804e09da393c02502fa0f1c0c040518b1a38fc2b980511be2394ca5b85c5295a0e844258e048d8b18fc9ef42518b7e12b43d741d1854255da028c2511a7e0744724805f0d8a163471f80330ae601442f984450f7a1c9c0ee92fd2999014602885850b161634a30879c83a301441288d3f17be161423b81d08d8b01441288d3f0b1a38fc5ef858508d211ac72481d19cb612ac29f8e5303a216fc93686c528fa211c53fc2ab0bf11b1672985271c322f845ef80ef1bbe0a8432095470da61b143f1916f0a91074670c8e5b14fe1184b2981d094ff396c70c804f259a50041b4823524fe577c23190d503a313d4b5a8dde80a338641288d3f0b1a38fc2c2805108d211ac31f8e491ca62a84255853508c2594c02b8e5b09ea53646ef40518c8a38cc2c68e3f04a234fc0198573088a1ee48908be117be014426984eb1ca6530c1da8e0522de4efa028ce191cce1ecc3dc876521be108c028814726b245bc0e840519c3204242c2858b069a3d5c53f805122de03c49a88e5a875f542ca02425184a22f845ef929084a3394c72d81591bbe094470c8e4900ca0d341d7425189c6140c12843af8a4e013c08493390e6e47d43aa8a7f031257149a8425182b2013c5f08bdf03ce396c101820104b2094409394c9024a0dd407880fd01fe060c70294c31c320ebc0d493510dc6437c1f0875f29c92ace0d29514954738647a98e5a820b0cf408294c294a32a8c234804f009600ac2c686d31566394c6f88e3f09b6294472d4ab3954616342b98ab3156a521c2c6802b0da6029c397912127b641da55ac469266241ba559c04f0bd22acc79b94ad03152ace0cb8ab494a3149ca5246c58d8a2942558c23322ca18aa551c04f008a012c015858d0bd21b4c2b98ab315622adc677906f1e6e2a8c846941d1fc12a8e00a85e92d3e12ac5514ab795662adc83b8f250a4e065c95e4ab7a6463cfc29392bd156b063ca568eea9567394c6f88e3f1cb6149c26d94a324ed2ac66e18d3f1b5e4c8c6b44aa7a84249da552c015002e13f4268849108c52a8e4238462954350048a34a8f88d63cba423c6a50d8a211a536d0af20de4d748584a23896a0b5c54f43918c6e0a041c882b9000244aa1d5c2d50b960eac13c493fad6247121cdc39b14d924f60878a9a8fb30e5418e9170868f077414883468faf1a0c2c847d59bce064c717479591f21c1447b410180d20402354c4050806035a2b0c12f07e21e62272c4c5029e1f5427242ff85fe561a182c40306090d0e33c81e906824f2c55042ff8d0a2ddc340851f06860bfc5b143438d0e2d5428f8a230d0a2ddc087832f0d062dec3408b890d524fa43c687950e361f743ec856085ff0bfc5a7868716aa0cbc3418b7b171219dc511810f06fa0d0c3c687950e361f743ec8a8f0ac3142c5118677127a24fc5bc869d098a04c43eb84fb2906158424f852726021562547c7dd0d0e2d541be832f0ca22a3c5be850b16f21a74410825508a6085c2d746a995460714354851316ed1aa68b58b5506fa19fc35493e0954704bc0998a230a1e2de217fd16b08060e64ac3868305fe2bc4182c30508550bfe5bd840316aa08e40f78269041a0bfc2154aa185c254aa542ca8515352a7e92c80d895370df4a934a9382220434441478f8f1e062c5498e10952f19f40f79666952706146ff4a91a2c620cc9f94a8f8d36088412a4a85aa5e1e32119c62b046618ba541c56f0b5e10f40144a81aa12156253fce051eae37c253ec3ef04360e049a24a75a5160ae425493668e6b1cd4a264a73a3864f5a538c047089929b6113863c94d70a642fc4a69807252a2531c47b0b4e5372530c2992a91297e87085b70ed2002c88845b18b62456411a90d694bb0a448f546a38d4a1a8c2304a5ba952438c888418b832e062c7c74a5984fa53ba320c64127bd295e1af835b038129560888342829b05340914a53833e47da528c539298529361c683950421291e24b82af147728042fc4a37878609da518ca0105565b62516c2ab2cc528ae1bf919494031b8c372912693fb18fc2fc49fb8a4e1b6c2a249f983be0b3caa449f786d20d6c13249f58bf217dc36985732715277e1e395ae8ac3) (q (ReplayFast.packedGroup 6 0x1b3411c801b07764824ae98daf097650aa588c9f708061d1416e835d08552c3e24b8027053209da579c68b09e527de14c8b0d15e61b3446c82ef13ee219a2d9c43d087218842d94b0d8e8a10dc81f4b0b802610e40b3916d124a1154285892095e71d1421b8af3207d0c4e189893a95e72bcc0094b09892e10f421b85f90bea0aac5594b0587b65892581c51112912b6e4ba86fb12e5291e009892b12521bdca36892c91d30f041ea82768d9b004c36688e915b6291c20b8399072a2bc64fe8af111a1291e0098167148e2334461870711a127f64668395124d23a621b8ccb199a280447482992db227f455bd50b156d27f60098745086e40fc3668b0313fa0e3c57989290dee24b48b083e095e710dc5794b03886e24ac579c4231f9523a6366839509822172366c43719963334500849714d62bcc31f843721021b343a28437207e332c6668013092e125421d8fcb084623a421583690802097c36894c3146123a60098437125a1bac83b46cd886e42043a2903f00261b347e587d9084623a415c8eb9228e47ec13046cd9e1a155436694b69603125c013829904e52bce3a28437207e004c7e58423118610ac0b6956e95e31c0c4674adb886e332c6668a0095af187c2d54acd887a10e44ad919b1191291e1ce8a46958b1a843609126957b043c7834ab9877652da3cac79511d127f64fe88d0956f10f421b802700365014559c6830b2d0ebe013801b075d23e647a88f70e0623e2523c49722ae464434185f494770d6432a91908e8b10dc666874491b7236c4b447458c8a1d124fec8c30e0a233a46dc9670e0a2492438c9690ff3255c22a90648e8b0b7c2e08ab88e4f0ea44b8896d0dfe249a0b3c16712de25b438289268dbb00fc43946719152228438188a687530ea4380870912e9182e30587010e0e25ea305c9710df625ba1d4c92d0dfa24a2189c07f1121059e0b3892b0e0624a20b3c7090e0e25ca08ec013007f21d43818876802710dc84180131cce0ea40a881670626417421c9635007e2b1408e8ff51bae34a486393b525c63d2c3fc8268875300fc08e84971a4a34a451d90c6862710e40b39635007e047424b843d0042123c863808b0c8a17e407290292cba1b7443991490b660c4a01fc16708720ea401f8ab32c6a04d2216c1ad26690ea60098e671566059c21c963520ba0a042e887150ae63fd45628167023a009c6eb83a9283a598c7a54167958a2acc21680ed0042006c21b848f0906059c66e8095233e165428a8f4b216658c4af7442d807e047424b8437004e09cc13b82b1074210b43058fd11d7e128c1d895051f01182e24b8027023a09cc158905d0072182c081931d1d3d182e24b8027023a09cc13b83a106720ac482e83b30762182c89386711d1e061ca3f872921be293c76846718072047499b931d04fa0a047b48fa50b162af2305c039180e4cdc629442d8906125c08e802704ee0ce421b801b0042038c91293490ce202548cf81a3190e335c68981472d7630f218cc497140227f2171c395060904760098e67023a182c21d842d08720c640da850105c610f400d802101c6120c436809710d211548cd88708ce333fc681942a8c1719c47fa827b1566519439791211ba2182c5d08dc88c170474338831903463fd413d8ab328ca1cbc3b2801b004a134c6e4819509b635b430581ca8ce30b8c7fa827b1566519439687230072006c012846b283a5234a2a814709a605347a5411d823a3e82305c14702990476171842d1fea09ec55994650e5a1edc01081870ce2134ca57846908d61c9c3a28dc901c6216408e860a8e8b09ec55994651fea061c3979121277d1c9e55982e304f6519439687b70ce2134ca57846b1fea061c216872f2242004c39395f30342236c6b647279fea061c3a246719fea061c55986710e4e1d1246dc0e310b11d16171842d1fea2acc00981a11e7a2164a0e80e31b911c9e00981a1113e136c7a54671803600940a68ab304f651947fa82e300721cb43918147291a051cb4881591ba10b8e21c8ab3085a0b8c2348ce919ce006ca15963485c710e4849843905c64174559803904f6519439687b7088a15cca2a84d319d2339c2168723004e006c01292d71e66053494881471b7e021caad8239203a3d94338442d887210b485042e384f62acca32872921c21d14171442d9dae3fd413d8ab328ca1ca48708039266e4e4c0d18fa1063312543934313885a4322181c065261d0b8e21c80131c9e10dc835801b00420b8c045830308d20c4c18c80972c690b8e07282e310e51d16319843d0042123c21c830301ca435c06991dd0b6651b4853842d90e2181443c4303887210dc83580131c9e123c764808b08d20c0c07684c2860710e47ee8dbf2422426a171c021091e0c0c18c80d4807f399c009cab3092e006c21c94b1002600fc55b8ac701d64174157932707ae5994b1a8745085a2b34462403f80260a6c00994b11566006c21c80b501d600fcb1a82e2897f0f2c13b42e3a0ba346425f88db04c20bb4462403f803602e40ce80132cf202d4075905d01be52c455984392c9e58d452384bf11b6375c17182ed007e3fd2523cd29148d00fe019803f1d063ccc39a90ec959b574c6eb4ab7802652c45598497003610e496e82af264e2adc1e596652c6a247255bc013055e2b224fbc4c1124d1d168fb82a9079e) (ReplayFast.packedGroup 6 0x222c4a883ef1225175e47688c7128e22244a1891107df0b9c34d807f02620fba2b0c08d2a16146c29083af0c9e1ac2290c94112c611044a744258a422ada1f7c33114f90d1618c8417011a10f421c84250a36175c13d8ab70a260d148b5919b0a3e0fbc1f086d511d622cc49a88ff110e1a6c110837903e204bc35543ef928a23bc45a895b1206222c1f7869b04420cbc1bc93e9025e43e21a2c4250bae09ec18c8ab70a36105c046851f22d6144c1a283e10ac21b562209161129d158646288eb11fe0e041a14345928a22d444588c91206071409781e90689109618c80130e0e10f421d860b11ea22dc289850b07de25244a9869d0daa2574a858683119a147c8a8838104360b9c4468915038a0cc42b084248dab004c383808d088219fe28d89368baf0c6428d85d70c13130443445d78a260234260886310d6110443785218bde182218cc0130e0a004c20b8318875f104c86943a992ba11044a4411d952624040858888811b19fc1d781830752023408e83e3076222621d4c08d113902ce3408a3b158902368b5811d002602cc046831982ce130443a408d875e175c04680b38cfe02ca143c68d158902ce0598521002502ce0598025075e060c24a85d702fe047418c8013087a10dc21c8929121a1a5c19883a902ce24ac83f88950cda1b5436d88db146e22c45238413050e17fc312892121a61e5432782210b22248c2af91a120ca41dc40184f70ff50ea608e80b30632004c44d8ac50d1a22aa059c025075e060c24a85d702fe0474009843707521e4c49380b30fae22743c747d7802604743c98929125a1bdc3eb892a81670ebc0c1801b098202ca3c9c01311be19fe3eb88aa811b1e4c0c18437087602343458ad709e5175e1d781830632004c00d802522c2175c46f86c7078a51bc09488708baf004c08e916107520ebc0c18319086e006c0128929124e24b437b892b0d8e0f14a3788fd0252247c3398111231e0f242eb89230cfe236251bc90d086e058c7bb48e3892a00948b0817e91bf2b6c38286ff12f522ae44e887091431a843608151224d22761d7818315ad226e21b8151199e249c31d85c090e30ebc0c18437003621c41d78183092a0094a054899886e060c00d8871a9ea1e3a3ebc3c50f27125c01383db04ed02364a581830036009448381290222023233fc1f11e0d023621b8f2103061254012817f0119182621e84370fad148638285208baf248c0f2843d004e006c21c88fd042254948cd8793124a1ff444d43af8cfe0ebc24b811d0c12175c49547f98982219a1d7c3af0c130c64009843720fe1b6c21b906e875f125c1d7867f0baf0f7c01384be875f0ebc29045b38042123c06980d50c4a51b2290c013023a145e0b38505898221da1d7c67f11320ebc1ec85b312121414358843700360094342894d0a2e22440a691988a2f10f421b84390a42143c8cd88711275141648483190b32258433e88d103de147c21b843b1122175c282868509e6255c08481310a2e0c4ca0445d7912210dc00d8025129a053455e4599887a10dc2cc45b3863210f421b87d703ca009c00d916b042210f421b84390d62466c34289690b66148428787f9127516ce4b0855f129a24243048890875f009c00d85b3075e45ac10945b38cfe0c6421e84370bae16cc2ccc6830b31175e24b8027146d16ce44c896111c60c6424b8437004e242433e90cd03e21e4c80887fd0bae25bc13985b312d2226e2af8580913319fc18c8497004e1a0437386c707be09da33fc67f11322284453851f004a006c28981230d3e0cdc343912710760e4a33fc8a1114e047444e8319086e006c21d8025067e0de446f887b02422b1c454868109e61b9c9fa889f0d8e22ac33f919d11364c243c64ac7867e2284453811d113a0c64009843d086e10ec36986fb11560f8c83f91510db61a14790810f113d237e450851f114d228608e889d00261c2445084c110b11f1e4b689710dee25ba3d7c497004e23a23acc8e30dbb238438188de8d9b0ef413c411d892e009c801811d092e009c366830d2c6d1b3618c84370f8e1b345638013092e1ebc4318759204252b41dd83c10db91ebe5638495004a0f341de83d502fe1b7621b801b004a21d443b88590dee1e3c43c8121072e45c208ec11d0782125c36e87ae823b125c36e80271f62004c3e38495004a2c040bf811d12de25b437b916112e104763e386cd02392c0600987c70ce21b3458086cd0036123c01284c3269e123c28884c28dbb1f1c3668ac7002610dc1e983d50ce21b7471f4b01958e10dc3c74ad780360094090851502511f1e3e383d3086e561c34284950d9a2b1c01283bd02fe006c8b581290f1e21623e3d5870d0645ac3668ac70632125c21b80270036084c56b8b0104e60c343acc7c70eb12c0624789f695af1b3443149f78a36130a44ac43d08722b5a3a2c8d112c25a7448446cd886e0c6483f86cd0e8a0c5481f8895052e38fa44ac4371f960c6483f8013297641ba3a2c497086e006c05c8e3f0dba22541408283207e09a418592728dbb10dc7e5819520dd1b3624b802720050c663a289f71602100c36e90fd161e2c3436684371996333411c801b00420c6415584bd2ba602646d746dd961e10dc6658ccd002618fc5008b090db92c3e5808b0f086e332c6668a011622125c13585f913ee10dc6658ccd161a)))) (q (q (ReplayFast.packedGroup 6 0x58c7ac411f807e042c0098703023e1474446411f807e042c0098703152224f4581403f83e225b4009810b097a00fa085c1f1023a046c18c8013087a006c21d80210872047c0998407037224e40f487bd08560e541cb8af1111e026403f810b11ee18a44b38db908aa1582085c1f1023a004c08d8133080e10ac1c68907072e223c18c839515e20ddc4b682e904360d0c12687590eea0f4c8b1810b114d07a608f81b9023a125c01381e904420c54139422183e221d20f4c48f0616130a0dcc11d0026046c0f8811f02660c64247866d0e0624dc09b82df037207a446683890d5a20c43d1822111f207842614221802621cc18a86dd0686453448283bb122907a608e8013023607c409983190cda1c0c49b813705be06e424b8027060a58da0dcc43d08720e5c4fe888d27fe086c10e88f90c52259209bc0130e06047408d81f10266101c18c842b072e0e344fe888d120a45fc9f9875910660f4c8b186710217042c54d413392ea1c0c4b8411f83e2047408d808d092e10f421c815102660e5418e87d923360c14215897512d623ec2028401023e1a5c3368221117a246c09b85210d26242c1bf87a105fd04de18e83950372162c124413383e204741a088950266233c46581e90cda1a5c21b843b22e20d141bb8397071a22fc43e88c104420cbc3568831106609548b188ad153646741d78109118e193c27941338c12225420386a102a20234013802105c20e5c286816d22e208dc16f832106ea04dc43a866d0a2a04cc18687dd04cd0c368c0846b10da216c410886a85c32254170888f070e141424b802722e20d141c688f7120e0d0c36688e085c319b41c4830d04360e9c8b8838d07de4ffc35682e11066458c260886510c62a6c1e9810b10b10fbe2608856874f0b7c19093ff10ad0c3633683a705be0c3444088f1043a4ffa1d3c3890cda45c41c6834511ca2204356917f1066235c8b183d31536042c44b4345a2e20d743128c4b098216ca1a0c11b098221e217fc515112507c628d8513023a046c046843906820d1417f8521129e242ca85916d0a16147c469896b12b2224c1bd81f086830474ac3864f22750c5e4378869088221aa0f4c32110b904ce10d821d11e1047608e8319026623f40f4851b123907a618c81e90a162484289891f011a1104491950b1616230c28f837b110a01fc30141e98a26247c1f7808c823b004c18c811c82cf06c47ac4133863245ac009811d8ff2059a08dc31900261ba408d811d0f8e0c5c37b89290a2e004c37b85050d6a04cc20089070cf2009c00d802508560ef41df8395072e238405c88a7119e082c4478121068207a4085871b1e0a3bc46f28849032a0a04370413380261bdc48386b50d32125c24a8027004a245c1fc850515920f4c453817f0266233c1ca816d04f104ce3de8679065e0dec20188f70436175c215840511720e9c0b187a71eb21e443a181c314aa04cc447894b0a0e25522ebc32f06b60e5c447810b2a4e1e3412a85d688070dec201816d072e223c08595270f1a1e8c1d385d7837a22e22b0c50112a90d061bb8395068207a4467451782360c6400983170dee24a4374811d0f8e125c013838d02da0eec13c4505864221d208fc497092a0db4200811e862f046c00986e9023a14143e3411d8dfa1be44b9411b8dd2004c28b811b0a2604741a2831712120df604684390a16146c28f895712762244220837d12c2542c8b688d103e225a21a2c3370bad0c5e00986f90236144c08e808d08722414285851b0a3e254c49b888d07520df4a85916d119a25940f8c07f08aa180a08ec94d0df2252208dc51b084a046c1a2893a8237054428b86e90236175c28f84251206146c289801b004a049c28989451116043c49984390a16254408e8acd08aa3cba08ec01b004208e404c915e8237146c2b0860b02a2145c37485d70a3e144c4808399023a07940f881ef11ba231c18b811a823b144c2858943003600940938425087a009c21c861f118e466c4a3845504d23cbc109811d07a6227a30fc901004e006c11c82108c17144c49745618d6a1a642b045d78d3e125c24a8687224e0eec3684561811a11042698675084a054434f84370036009428f916b0a16221c47f812712620cbc08784c50ac21f6c32594830af215d49258a3104d1158638d893c8a2f0c64046801312561be42898927123e0fbe212851b1246110448e4319811a004c18c86e90df6237c305851b0a26109449d8381929a11044b0431986320e0400984170a2d0e0618c897b087a10ec21c83ef2a161a0c8b6842511a245444b4896f07020bcc10e89190d36142c28f833107da255c44881310f321dcc126851b06250fbe18c8961011a146c49d84410a262532108c2112d390d168b58961011a009c00d8441129a1a1435882110e890c661a28319011a144c1f785610a36148420886250de915861f780130e0e02341d4867e87df004c383843d087610e4a85868322da147c212860b1292233444689650a16454433b83810d3608744a9891502620cc41f687990f1a46748b58904868b0c64009808d068a144c2b083ef0c16146c212852087df004c383808d092e123c21c850b22c251b41d786b30a3e146c1f7916d084a18b21f7c5ff07de24dc462892f126624c4487861f0cee131419887ff12690fbe1d4861f0bae110447788c912b6) (ReplayFast.packedGroup 6 0x10de0099118885b004c35d4425802632ba203c01323e1100e00991cc87e7004c36143ef8026446a1f6c0130c350f76009849a8053004c01443cf831e3d621ddd2e11fc10ea640992de874f4fdc6be438188860e04222438b89b6151a1c4c9db0e6d08b613b840f04590e1620390e4870319ec2d043358b3a1bac31c84f5102d0cce19983350e1d0dfe94e91c0836306c4253818f26690df6081946486f714ec90d437789c6537c41182672b1e141c23a43458a5a20aa1a0c2970f010cc637d86ff14110c6e2db863714e908d603284a32566000c99b422f802608bc11a802885970da412a86f0857f004c926956b21a509e60de8a9e82c7065c6b4411b830e046a08ec525286d046e96a95be822304440c391ba822346f47ac410d80da12c423d8462816756c413c408d895611c4231967508c101aeae99052807f11dca3e4027825214640904025a40a3d6200dc1950859004e046801300360472010c2971845006e00d85130a22044200dc497004e006c01280210166054c03590030251008608d8013092a006c0128163007e2534010890907760f3c0bf80b9016222a2010c03f00260df4010810c842341348588637215d046e009811a823f48140dd40b3803600948ec4013821a004c010c4bd0221004e15f80b306820b2c08684970036008424784390026047c25e851f0a26142c108831b22da542c2cc862b013207941bb8331118622144938921124a01fc302969a86631a6438083ed122a22344a98965119a0cc41a24377925a246c4ac889311a625ac1f683310d3a0d1603f83830262087487b94068597043425e82cb02210d0619c86c70d3e1a04893431b84222b4c1d487010a410b2e34f96411401044608882cb021a10f421b801302361a241a08727050e0d1418d839508560db45008590868b0b2c00983410e4e044408d8689087a10dc2cb85910be62ae4ad4428786b20d8c143434182220b2c08d868908050c9615c831780724c7218ac06505024c3a088c1110596047c21b801b08760094009811b0e4e1a2c279851507ae4692189c37b152d0446165811b04220b2c2908111092e009c18988e915a50c4e37f8012859708441658315062600fc1c04313862a0b2c08f810d002600fc08e897312c2101c33783170856078416f831b11f2234428a83130f2d0c5e08e803f004e006c1ca838d149a1d1218ac2cb023e1a8424b843708761b0418b83150d1651bc21284f2862b004c18a82cb023e08441d4870902210c5e21e843b07e50c5636082cb042211541c4913b15a50b2e18a845505950c5608f811d092e058c2fc913b087a10dc327859082c700fc0868407062a0f4c1de90fd0f7a22a447189191122058c0de88ba861b4e548988edc85971a245624211823e24dc16589390422250437e80128423047c49b8211059624e408680130e12247418d839522e10b2e1658941007e02cc49d42cb84220e74165915712750b2e08f849704221ba449b86d3061a24cc2fa85d5062d0846108803f127508461088939023e24dc0868497004e004c05989410e0224741cc81e1078209e2108c8c5023e24dc013801b059624cc01f893b00261c2448e83d1042223fa18bc93712820dfc1a089350c0a4312165c11f126e004c01f87090dfa24ec48e89410d12101c5628359050f124c16f842a823f130408641118222252a086c345050e0434435834502a2047c3458ac5074e0c9400942878a260dda088c9390882257a086c4d3011a0434088851f050e0c5a088c10d0222142c165828709a60e9c046801310de148422086ff12710b2e08f843b08721b043794287874e004c1658345023e1a241c54111821a134c1a283770a4504361d3851b0a3a04341c18385111d043608f810d02221a244374111874e0d14009811f087a10dc08886ff2d86257a088c34502a2047c562850512c5043633d83a7023e0fbc0868111021e21ec44783df0d5a21fc4199163219904361f7811f050e241c447810d07ba229a143c3a700261bfc284834502a2047c44182871125142608f810d10b20f7443243ef868a054408f850910ea145c1f78ac48a2f004c1d386ff10f1142643a867b0d5a1c644194505868a047c201c43d2d890d160098345023e219c43984030e1202cc43a445586c64392212d19315ad100e009834510ce21cc380887887e70cdc346866887db0fcc1f6891a87df1a3443243a7868a219a1c5c8a110f10e263458ac486ff10f421c83410b550dde04684250a360c5a1a2c7af023d0c863398320868704a40584341892e006c010848f004a10e41198a830c550cbe1af949286430dfca3c9384863b1024a5b4319844e5a6416e411b807e046c4bd430d892e10f421b830d0d0608042fc8590861b10f421b8ab28617061c4234305806652320dcc70103710bfe01c844485c312c453142cd895614d215fc6812b0d099e23f8a7084ab12c42d4403f8da600fa126c01925b909260c3939c846f00bc3ab42218b6e16e20f8c41718f907a601a91ca838710bc9dc41b98c662dc209dc02f2af504de2528530826710c49bf411f807e21da085c17f016100fe08584bb021607c408e811b002600840998509007e1a5c3818953026e0b7c08f890507760f3c48a867111c60cc428e888d071604c40b188b728da17fc09d80bb23ba0b3418d88f9119a086c15f41638386)) (q (ReplayFast.packedGroup 6 0x1d2e3a586f90dfa2d0a45bcb991f5922d60b3953e916705d4a4246518ca245ca458c72b0eaa57349e24345834a0d12456c6a31153162445448aba5862a94239919691534c3431248a78dd22c1a450c4b300e613fc36b489f8a4e50fa0fec28f03f9227615885d691371434a3e4899a95a225e24c940c908b590414c85c50bae0ec413b802303be078c16e8c4b06da0d6c207882f0dca21142fd48958a5a062436041058b8a0a6c22a85f90ae61b4ca14844680270774a5b80450772004c08295c725e501860308ec081ff14f407f84c9024504f641e83b70279224e140825280c3423ca54872921c21cc440d878919b2018484740a9850221e40544891a1c640d2423c847262d21e639888790e5116e62dc8736911f171414c932c911b518c52e454ba94249da0f4c1970db649f40f4872f0916152a445d14711130c74a86406199b60184848479188c6538c3c848138862204a278c35109e1221e01b94d4910b1fe4979488384fa0c92440d3ab015521fe91094f090fb21347ac487b8fc62e821ffc28307fe531a43cc789103643840304255ab8e0952301c5cb0c0502fe0b380be90ef4de49898f5690eb16dc186487386ce0d9403c840290e30624af1925d149d1fa621787e9251521be0c28ce490db544c7ac48138fd221522a7c54f102521ae25386dc90871ca439786bf2242174e2e9954a8dbb00b436e454f9086153c81a4869aba634fa136c26d07b9219e329934c8b531cc408785a890cb052c50848638a4e525a42ec02d293d216e0a58a588e2f542438b43ff801e43620a1c02302850d5e2b4929a80c30a0431b85b7057212a44e283912222210c42a90352a06185410e94bf00c20ffc1ab47e98e7e11423edc47328f91d2e59f86f716791bbe2549360871706241c5874b2b351abe0ca942d22461aba2d1d60722ee51fa2b2c039293d106e36486ef0d960f7211dc82f00461fa20d9c2b90c721294375807d04fa5404ab383170e621ca4120823b0f12206c87082f90fb6185c81a841b0d3615942d181b306ad109e21391e290b3103495a81fc90af287c03f8aec909f51cc423d50919251c16423870490932b9c64d8afa8f3b0a943ce4847a30a1dca419cb3d0dfe2c6a410c5c514fd205e5bf8b830dee2e023fcd1470feb0c74b55449189224cca34bc52b0d2d044605281108fd3197c3fc475781461fd2266c3390999050e00b8142869f162c1a746a18d421d5a2e7d6450fd107c637481f08387027c0e144398b9e10e2409c0a114bd1aaeb1d884e86f30de435547f98cae48ea3fac42f2545088634d82208fd3575451147db8c721fd2228c0a108a11d8e3b194de8d4f1a9c99d47d995963f2a0f8c6ff03e113ae27592f68faf0d841b8826489a35bc426844cd8d9e133c3344143899a050a3e9c38d04191dd63ba89f08287050c280434f869e1a5637286948f8f059c74a81a91d110956258806d0d4a11ec12a95628e0b1c143e387070e1228223e3c9e70e0627a23d7c3c1296d01d625882550d4601d23d1d16b2a1648223d0d4ad03411e5e5018a070dee281203ac07527220dd224dc9e5093628123cac4cb08c51e4e4ce89a70dfe26aa3b9c7730f261c243808a0a8f27280c37f8a068e0b2814501870513c91e4609e80288f1f12c431795a28f031e045458a4505ce29ba3c0c78105d60ba451e478194720bcc5324331941a0cc4b3089e6850b270414289be8827104c15f477593de1bdc4f944f189e20492352c6a518291dce4f289e70dfa27aa3acc1dd052a084a35ad04d1c6640fc35a8eb28c5f104c207862e8eaf1a2c8aa426389d6530a0dccb6d04c62e440dc870316e51d160c986c08e4f052c02c8c9e8e37574c7df47198092066405c46f58ae256ea379c5432789112622495348dc3006422646dd80b2006a36bc7d301a51b5607880288da3488499746cd8ec21d7c3aa90e128791b1e03690308d87010c33646af89b61abc99141fb806e310c0fd84d3247d1b0693b87e907151aee26d8aa68d6b3dcc82986b3831e523ca074535856214d2358d5a509de434c5584439853210e2112c22504bd1abeacc854c8d3b0ea44268003259d059e0d681668d2f1b5c2a446938ae64b42343c4d709be1fea342d659278a3d62339d40d0d5e0ed427886728cff569433f44f38d1659e4279467faba214f432985968cf30f6c2fa40ff81fe03f429e46738ca60d4429e80fd2b4119c6ae883dc8cdb03f4014462981d25a3a312d37107b9182e21189ba820f133c08344ef86d245948c44481a5b24712101c18302b2080c0ac8f570cd5080e24084ef239e182c8df820308c1187e0ca81911e71186e0ca81911e75182e27781590249182607e91b2811f0a548a394b7011e4caa2ebc5c50bad180e8c482bf0c55175e14c94b88bab1ba487945b984f6276a2d9c41321a1117e34e845e8b574484a7385f481670ec405945a98ede00122ccc71f060915862e383dc8a6b0e840fe45318796277a290cecb01c2370a1d4c0650751146629283dc8a2f0aacacb45098b9652b2282c4b5080d126e37d8a06892f0a2c1d894d0892b108c36f448fa40a351a22bc69b0d3a115a195c14b065511d6369951088c3005c9d444558b8a445a21ec0a3276110ee2b989c488730ecc13b410187e614f2009c013020104fe009813e8287004c0a1422580260892114c0130451) (q (ReplayFast.packedGroup 6 0xa0c8d38453134e42a42378cf1094e24fc9d687c30356002403182b521b209043cc49a78506469c8264991a0025a4c7ae46a589b6224a2e9c1ad265d0d1e23c8486827b04f46d7813d1ad204f46c48dc308ee0d1a09ed3e71c7e4f9c6f884791cb63864258897d1ca502f69fb80bd027a36bc2e98dd283d318ec0f445d39ad2372c6d18a690e5e4484394842f1b86065c26d93230ba6273a09ec13d09c5095627184f508f212c47e09055271a413a09ec4ff096201b43528045027a4a6412a49899e364e3477942d5a0a63efcb498f72817b12c416a80bd1312358469b85cb241e48e48fb84071b5a0ac40bb95131ae5262625884771a7e26246c58d6b12fa37324c4cd8908ee12c41a38d671ada551c8fb86db0fc6060c9ed4347896225f46e540bda7ee0b5469f84b11b3e36146e484230b96483c91c840723ee0ac40bb8183017a35d216ac4b1008a01b427186a513120d1c9f384ff17a60b521a3c4b100da1a94271847927ce13fc4c889a712fa2f141a349a789fe12c403686a5008a2f7416a499189fe12c403686a5008a2f2c16a4989896201b435284e3008a4f9c27f8bd905a925f6aa3929285ab095409ec5cb05aa04f48ea497b895a18fc2df84ee84d709ac8b0825092eb1bf45af488d895a18fc2df86b1054a444a439c4ad0c7e16fc315918921c913be55884ef057d1f5e14b944a89a342dcb2c8fa4865f194cb1442d18db64af2149c2a527bd01e62e5804d10e60a4c90781dd247247dc16886cf078647bc109832f0fae161c2c7927900f2133426484cb09a11a7634e8f58868f0d1c4464973abea3bfc4518fea92e336046c3842f27b125be7dc8fd51dee040c414496d81861ca24a0c1a5116225024b5cf93266e424225cc4b907b925a6256840692cf0a649ef496581de26424b1c63f0b7e444c1ef85f492c312b431f85bf12b61ac415593de92bf1a242b4859692bb0a9c9ee410182020f724adcab109de43920e8c4ad0c7e16fc0e889598d6217d24abcab121a612441b4916492ab129c6de86dd212123de84c96852121030e253863f21c21f34061855905621ba447b495399de254210cc5bf095a18fca2882a5043212449ef8689272d25462df84ad0c7e51443128822929f134c133494d9cae252444090909297252c0c481951c11252e6308e56922b12acaa346c3a62a196607e819b283258441d889152a7219640f19175081e1b0a4a4d0b50502395a4a3d59520ed067e0cf94f6928b34bc6a28943834a24f24a0c761265d24f60c485670fca4cba49dd61b281924e67c79693215124de4db89ad05e626ca112d263044a026249ac4230db655f2499cf7105823c6a498c4ad03b30b1c2e596370ade0762497c0bb058523266ac88c91af524b640691210acd24ae018802f1bc924a6242882a924f35fc5ce8b9f1b16360443c837c924b12ac23c806d2b25248e77096931e3524860ca87d491073e0c4418f608b370a642e294df0b36247eaa4891d993a543248dc59b118508b62e282990762175c1168bb492331304b6846c3a4c61b0a48bcc191e4e306c4e280a9072215cc015915d0472474a38bc4a9035a1c5cb5745ef8bde26e248ac0fd03360ec4b0892ed06e60db4b0649138526242a488d42d282635820c0c3cb0301150605281950cd50ed615881a3092d0b0e14583b1281a066c24c961104ee006414580fd281a15041da819b0762126429c82c32c1a54e413b8373220d243eadd969e921b3dec99b90648c4f09dc3138270921714e429d94c32791242693c924e920f4cfc8db4905920a288425e8988920b18cc25d9604920715f42ee40c5a1be533c0624901887a1cdc9db48ff997e3304054903a91fb331c66180a9207923ee2db8c0a8a9f12a42a7487790ee06ea422d4c51089239601b90ca8cbf57844724229809e08a205fc4a7017d0e2e296838a86f7197c1bd48db88e2236a248c499092123e60ef931891ef12b49d248f58a725272385c6390e150dee32b837a91e30fcc37348e39f8a238c7db4497a75e126424b48ef98ca31a47f180a91f7523b62db82830c6a29ca475c27f0ef917866cf8dc517522e9405445358bc241e21abc4ab08e24d7c22783572aa5031687090df018a14d40b548e9aa824a2a472c5c5051e552498c928491c7550442a48e198f231d47f880a91f7d237e7828f0f1826303c05448dd8062016412192f891b712ac2329553002a4d7a1b7c36f0b5a511a46ccb4d15be0bcc5a548d7835a069470143b7883628a2009c83d296e0edc00948758c6e21d2469c46717ad1fe63fc95bc8453077411492088c2b19ec30a48d1a96e451c0ee83c30fea082a467c1a52669233602281dd059e0d1c09f48cba40a3baa464c6db2bc9231e2be854a918b10e41d986ab03be312c1f048c3acc6563ca66454fa1c2153a448c07f12f91d66a3f81a5112101de14d80768e6b48146ba46bd853201da34cc5c505325314339884480ef171400f807704ee4cacaa44619a502072230bd5d305ed102614a94b7228e4bcc3ac89f90812597a172c2e505de1cd48c346158c3252d43cd86170c2a1af42af92ca8c331a6434d8618918315f436048bf8d124c1a45ec7b324ed19ce33983b1289110b608893648697013c8a38759069610b22f2d5950bc922ee11c92688cdb4fdcaca4379809e19b209dc379027522e60d2933f26c1) (ReplayFast.packedGroup 6 0x111411c8573222617d41c282af0c7e02ec6f180ef1bce06b41d78936869f129c08280b3085e00942df863f095a514405082df030a124c6f18ded242206b429387370e721cec3e087f30ab21ba4128862b0b3a15746f5853f0602444c32089db07ba257c48580b085430a8448541058166041401280a500b201ec05d834f01de43ac23492e507750d3e31f834f0b7e12b41ee85252d5a3f821a7c059127e42a415286ae84831b4c1528640820b09040598025020a3d64079834f080e5b947f444078b7e12b41ee80f31fbe22944cc818307420abca25434f9eb2385c05888a4848348142034185895a18fc2df9433054e0a7c23b86b12225041601280b30296061412090eb080e03ac08290a910864132120c03308d211dc3ad832b21150616256863f0b7e1662059c0b3004a06141208d651ace356c0d6852712da50b2120c025095a120c66e834f19564d94394824119564d9439787650e52248c0e88ee91e8a16ae0d2932e869f00941a78efd285a1ca40e88f3e869f0094256848319ba16ac2df83dd0a4a18fca288c251e6a3be478c8f2d035a138c17080c30a06142cadd8729069e540478545ab804a16fc25683dd007218fca2885ab0d263bcc081889d062d1a4e22980250b7e12b41ee85250c7e065495e86d3104225622d5cc251e6a3be478c830304f609f44858f0a830b02cc0c280b31ad11516889895f27bd0616012863f095a120c4db8df08167009431f85bf016606147f08025238a1ca485481d1895a16fc0d685190185061626d93232826065c2b985ab0e5d05a6032893f215102ce01280b303a243ac0b4840701d206146c4810589b600f431f8104830b16fc25683dd0a4a37046e48d851b3e06b421180c30ebe07340c28734880f38647298025095a18fc2df8193080e43843e689a31cb5101e26d87b30fc649dc349854c83a311a424184771b6e360cab98db482d312b4a198cdd1a7a34c469c897d1a7502f6256863f0b7e22340e8895b259102ce0128065095a18fc2df80b308d2120c98287b325ae02f469d40b380ca12b431f85bf21d602cc07483dd0a4a05a487084070a8a3622059c065095a18fc2df87c721c21f340598e5b134638623e3c7e31546394a2a2c4db007a04160c98104880f370499c8d8482d31ecc3f180bd09b649dc3498544817b37044f38d848167394499c8e14804b00947928025017a41dc059802500b224fc7e540bd804a41dc0598025140612b44d39205116a1cdc3aa8a0501761f1c05e80f30a6605a4203899903060e843eb40bd9eb202f47c04a059f6e4df47b54a038e92269a500d06d24223f1a4f8d03b20da3f1c05e9074934f38f470887271c7500960128f47004a02cc85d90af0e4e3fc2453c46b213919b6855904f1fc602f485b4025804a19b479f47ab88d61eaa352d4bb1e8919b601280b300660164253866d1e6e006c77e466d8bfe3cdc3368527094e3c746f88efd242206b439b873b11961d543f989f08cdb190c25687490a4e129c6f19211035a1cec3f988a70ab1009601286a52152136c336905303d242fa336d0a90cda4c8a0f4c28103d11a9601280b321521a947f484db0296064c8298935217d1a9605980252152396ca19846926f63fa22ccd1e90b3100960598059004a24fc9548fe0804b02cc35289a70e4e5b9401249a78e92269a4fed20104d1269e8268fe1108702f485946a58166394c3938e18839f11ac72340bd829606b4908933d039d02ce0598daf0166374c35280b3017a35a401c94a9085e372c4218dc2874f52ec6e840bd8d4a02cc05e83a71ac636dc6c189a71b690e9e6d18065094600e41d389ef9ace093e6ad81ad049e4cd21d3c06513de361426d81972d160e9a4f7c93f1b951a9605980bd1b721a944f749f1a9ae156449e885093df02cc6b446a58d4a02cc6c48dcb00ca279e99c873723ea1d547a9937d0e691a9669f80b381661a9483f49b781d2130a352c0bd016604f47e586a5136e40e483094bb20d526de03296eb136e0a0444081ad20da277ea5d907c936f3c5449f903c8d4b52c471f44878fc657ea059c0bd0d4a02cc77e8487136e3cba4d1c4a7035a149c4d193ac936f3d1c01c891105020c0c79f491180ca128c78c801b1e3502ce35280bd122202cc7eb4843832e210a059cff1090e02944db8a6905020c5c39482b121c24e4c0d189df030602c42e580b293bf26dc534842f1fc23fa4421c4db10864c8a4dbc42f1f763ef40cb84db2646504c421c5271085244605e86a5122226da4dfd4bb214126de8e2872f224242347a990949367422c2e99092934f136cb4249118d4a2444032893f2175244601c933700ca24fc7cb90a9264620a62849594890f02ec0458469090d1a9605e94b11be238647298e4909b60194b5c8e5a83571ef4b2d413d8906121a05ec1ab1b5e06ac6e9813d035602f44148d692b2a1a9414193c28d4b363c3528d90905304f40d58477096220a46ad8d6512221ca4aa38d66905306ac09e80bd134e0a0c2be91a71b8220a480d8d74934f3644aca9322835704f40d5887d89c613d423c8fcb096241dc9c6906e868f40349c6900a8357138c27a8479027a12c40d58ff1056b42ec9c690ae835702f409e834709c613d423c81ab1dfa12c479f938d1e6d090643e8efa835756541348283234e3f849eb87310ede29dc39490e1104a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32f414088812bda3172216c30f26ca1ca4870842d0502338c63b83031a0d16662cc89310d7e41fc36186cd20c91b0e059903b20723edc6cd84a30dba40f235fc59912621b0c83380bb016641c47e682350d7e3df2361c59920ca1b0c2cc86cd81660a040598fcb20de065444081ad20ed1b0e4988599016602ec27886bf81fe00922ccc9310b3219e605980250cf2427405986b180ca128c01c82a08d5f41548278da50dba3f0233cc6790cb11a4e8218fb91b3a21ac8224679894612b418a866b050229a4394872d21c21c8c9c986791b12172c3d5467980ca128c01c801b2d42372c44c806b2c0119ae8298fbf0dba368a2ccc025016624c411285988cb33f5c84689bf208d166605d80ff0b3118be3e690e1139e18ae2da89a28bab3e0cb49908a8b333f5c84a96931f0d0a8685790bb00363fc2112c065094600e405280bb01fe45bc99a96a102ce3fa207fc483095a056402180fd1132066c07f9419054251441124315a09a42a418a8fe08abb3624a168dc28a93134c97d43cf814a19ac2a083ce89e33edc7b58235207513ae0ca83ce891300e405287290ebe4d94a328685022209f4b6e90270206581c7b0443da7aa20941219206885b02ec6958bfe877700e4a54842c875b3e347cd94bb1ee10c067e6907920e21b746d842a1875a18bc0bd41d18306134c3c1415790d238ca057c9bd15aa02bc52040b383a238fc01281572cf2055c31f80b300f602ec15080ef0a7e3864256863f0b7e0f74248859d08790a8670c81570776396c05992110e761fcc25382a111ae055c2448e530baa0c02244c05125910a860598157095a18fc2df807b01760f7415080ef0a7e12442ce8e19087b396c25392110e721f042ae8e488543055c2df84ad07ba1494059863f28a20b7c24982a107760c043748e191cb60dce25381ad15024842180c4ad0c7e16fc128862b06020dca1ddc63f0a7e02f21b9d11312be19020abc1d11c32396c0ab80b324221cdc8fa8e531c0a398c2b38e66869f10bc94141579cb602ec01280ff0336584405992110e6e030c0ab86331ca6398c4048be11cce1b6c33994ad04f617920abc07b017603bc07f8e5324221cec3f987390f8206b425384ad0a4e1564374862b0b3a15747248477127503fe0cd96110932055c9bc81c126260dcc0a084f109d6171a061c0bb05860092059c025016659e40598d3f004a03fc70b863f1c2a149c05d83af02ce030c3f183bb03060d3c2a443bb895a18fc0ac80430b7e0eea07fc483095a337401280ff1c650e160d680c324ad03fe05d83af11ae03fc7018e511cc20624296932f0ec247d41c2854881ff02ec1d788d7095a18fc0ac80430b7e10f429380c30fc6259c36993db030603fa21ec8d7095a18fc0ac80430b7e380472c853301861d7c99781830777259c07fc6e301fe0f721d7c159008612b42df863f28a203f40cd83dd262a0484b0884912b7615a433c9112816702cc0e8c19f004904ae36d863b248902ce01280bb016604ac6a08d311a6a34ec4a285cb1a7634d469880ef1a82066ca5683b11a6654e42be8a57231a351421192511d4e278a095c12b1c3104f60ac819b09e21962095c12b11ae04f472a8e351c0e39742938189094e1b349978e6a827b396c09588d71ca604f4702893d1ccd04f66fe8189109a1f8c2b3905c82570094082c0fd02b2010c05d819b0d8502ce256842f004a190c09e8d411a7a34c469d81ad0a4e02cc3f1892f1a5e159c6a240b3894e1f3435f85590b6a1ba4944402581663c94082812b014a01ec05980250b7e18fc25680bb01a207447e48c5d1f8e4374a098f590e5e44841ee85390a764f6c36982190bea03bc29f895683a3041402c80b3004a12b42df814b030a331483693c70e521cbc87090df0eca122483e8f7907ba14e429d82192bfe40f20c2c14b00b24d02095c0b31e4a041405989a71f9604140598025030a27c43939076820b02cc01284ad0c7e04ac6b08f23090633744db8ef501a23cac0828f14825704ac059802503a236b46c08dab035a149c4b6941283a304ac05984831f9600942568cdd01665bac01a85bf03a20f7429292bd070b18fc1a7c6d312cd0746059802520da40ec83a810583a20412095c0b302560d3c24184771b510d3e09580b3004a12b4875834f01d206146d48dad1b0236ac6d98d9b2a8e064c082412b81660094256863f0b7e128c032838508d2120c0958dad1b0236ac3749339035a149c540438581660094875834f01d206146d68d811b5636cc6cd933903264cf42e9434f804a02cc2568d371c7a38440688e4519ba074471581058ebe174a059c1051e7e02cc1a781050703129c79b86dd1df90d3e0828f3f020a02cc03d80250c7e02ec1a783810a7e03bc1c288b502ce1cec3b28f1d1e6e3bf47a583af1dd50e160b088ca8703129c0198059085e0e1445a81670e6e1ce439d91f50eaa1ed4391876507760e0460e8f2d1dee3c5c6108ee527fa35bc0c4843d088a03dc203c81f27b50e06253803302ce51a445a873b0fe61ce43e087230e6e1ed4256863f0b7e17442ff812b286a1ba410e840722120e02203cef32bc63b821ddc46b1e5a3bdc78b8ee51e660ebe0c4932e870b00cc2df863f095a51441ee853b151e0e1477b8deb1e2e307ca5e824312263c221c2c5bf095a00cc03d863f260a04ac38f87b3289a) (ReplayFast.packedGroup 6 0x4a849028c2283f319b479c40c3804a4a8423e80c3060207e49028e5a83f3009425681f928660866ac884d3035a4b049b487e30fda016403295470ece36fc997944e83f306b401284ad017607e4077825509a61134029826102ae26b44c98175286d07e601284ad0c8607e418b833d0b7e086497f433d9a821c9c6f94317835a0c543af87e303965adc6fb814b1a890c5687087cd0c56227a180c30101fe396a180c02504ce134ca9d80c308fa12b407f82548567011c4bd929912a1095629381ad26d2151c03287e30fda551c3b38e2d265e393a061c0c304aa48147284255804a4a8490282208483484439d8765035a129c2e9890702963c62110c1ad094e37b469d814b120d030e06180ff1ca1030e012826709da13a423e80ff004a254ca9d8bdb17b2030c1bd89090ec503fe0ce925e818706b472c8e2f1c8e4cbc99e9392817b028425396b3069d02ce9c987370eaa4cdc0c3950e804b02cc07f80c3017a029405d802501de11dc875822120f2129c18042218166030c01280bd01fe02ec05280ef044211dc87582550482063e0c78fc8848302cc0618025017a03fc05d80a501de088423b90eb0482095681d8a01156a41c2110cd9b1b0211dc8758dab1b6252ec6d94025818641dc0598221017a030c0128477048312c4b4a8fca844302cc06180251f8e41b40d684a72036150490c4025816603fc06180bd096200940848d811b5a11dc0d68dab032a5a149c695470ebe1f8c0e681cb03f74f6c1c1867709c9030e07f80bd096202cc0528025017611dc0fd80c301de43ac1108241067a07b49b287290e5e43843b288b5062a3faa120c4b10176029407790eb0442090485d80fd0442129cb4a86af0206109c0d1819b2915090602c80392156129c15042219b4a37146c58dcd0a861afa061c0b303f600e40618221062e1a1439490e1116a42ec01c83170d0a1ca487088b50e5e448414786410da632247cb4221818602cc0fd803901fe10a41108c4d04aa373412092bc84ab02cc07f80bd0c86030c11084b104aa1acc7ac4255885e19e2110c3af1b09086629d8539043107ee05e8477016603fc25881fb04420eec394872f21c2448415988b51fd20eec39490e1116a1cbc3b283ad030e095416a42b388520acc7ac8d850746361a159c3af2a8e0ea2110c0bd016607ec012847b044217447df828114d21cc47fa93e5101e18ec44c85e48443016423b84b10a1250b439490e105660882284c059098a4c3c85444c585020a0c2848ffe88f703fc05981fb08f635fc6c28d8d050218ec36d8829276511ee05e8477096202cc6e1942d0e52551c1d38da083f702cc01c80ff017a030c0fd8f591b1201647f081b11fd107ee23b84b1014a07ec8b7831726ca5a543978f972242159c85f41fb8c8612c4217842926ca1ca40fd83af9b825a4c6ba43a99ba23134afd41fb8c5e372a07fc0bd016603fc43e418f93be40f207fc0b3007202f4012818f01fe0c5c342872f0eca1ca486f810d09fa0ea40fd81ed1eb221347f541fb821a13d423d84b1271a065418a81fa875318fc2df84b102024bd49ef85f50a7a0aacad243159f3216ac8614255ad424cbc85f41fb896211ec08684f5271a1b1c07684fd02b2010c12a8f710b7e18fc0808d6f0a064f7c078814c831f02f401280b301fe043427a847b096202ec0c783af21764e347f8418f81760ebc85740ff817a12c401280b3031e0c5407f8a690e520c5c0fd8f5907463fa20fdca690e52437c398876f050211ecaa38f971ade0c2c07881fa862f24e47f040ff8d8e13040368043080603fa0fdc1590086065441e959503f609a218ac025017a1b1c260818f004a02cc05d80a50d6a32d407fc0bb01fd08867df954720a5063e05e802501da1b1a05ec0bd0c8618fc110907f016640fc8378fcb2976420a001c18f00ca06c400183a8844302f43218221016618fc32c909c844302f418b80b30c86019401c863f0c6617fc3588315085a1afc110872908d643841598d8888af00e47f893371f390cf67ba8fc12d26415218bc0bd01660094319863f0c86056403284a300720a84216828129520c543988729101e43849c982b31fd24f940b38f570bc90acea5d9339217d088603284a3007210bc05082812952515438a83170e5219ec2ba82b30f7e0ccc22b9475286a13148d08221100647443b486b90ff508967e5906f278e36ba05ec33d016608940528025017602f407790eb0a3a1444278c5bf12c2444c2fa89632bb502f605e833c844b12b411283650cca16bc3014225867a120c2568cdd0166009411284f1207241847e2906b20c606542118527070913c601280b3017613c42cc81031f920ebc1e7869c8b3302cc2cc8025017608d42dc83af1ef116e60ca8065094610c405081ad0a4e4ce42dc88808b3313c403280b3004a02ec8368fc720ea06b499c873b0eca4cbc1d783ce89e312b42418cdd0166009405d83af09e1089624184ad19ba02ec2178599044a1b0c35f87290e5e1d943668fd507460ebc7ac46cd895a02ec0ca862f21364cbc0d283af1f091b0e05d8fd3075e1752112c4ad0906337411246bfa85a0df22ccc42f0b323ee482290430cf318bcab84599807210b603284a31f7e413400d9052867b1664665833d0b32124c16f8678867b02cc2cc8337067a00940218159061e04840c1842d199e)) (q (ReplayFast.packedGroup 6 0x10fc01280632179109e2378442862710fc0128063213d045e03191c50e52438421f802521da427a031d1c50e52438442a96af0eb2018c140827d212e405ca628f8480c74714398872921c240d48888063000e215415c928b0e5a1d1c3c4843f004a02ec2138191006a018426d9323022e045418981c505e9109e8e2872921c21d64b57885505be10fc0128109017621147c244098c6a499a1ddd365266a1ca40d190e107734a7c24b43af8b6e0a0c9ea857d09b6135c26f85df0bc6181c31a86b903ae1b7a1d6c527035a227c61593ac8753064401a88ce874712aca718a608477193c32e83b904750e1600190bc870711ac96b437fa09632b486e8f6f06fe413c3bb82551ffd0dfe656800301761a621bdc0f3243a485c389434b80a6465c484433d800642c218ac8ff20e50c0608480bb1089077eb2082990b8a13a416881df25864dbc2b881e31239077e14c85c509da1b8c21c88c503be1f241aa42d185321714aa486ab0dc10ace2f080031b8d0a4e0018dd484ab493c029883b0b0e4b0c226420fac2e2152105c573041e082a110d0c10c72430a10cc5250b4a315a0d2c04f069601bc20440c3a86e030c0d2811c80f350dc25693f700a6172cb11923900f21b3c23886a326be132448441f9832607c60a58934834b43bc0f1929a823b47941d983b124b504362e5945d29664752061d437089a112c00c914310ce47941d8853c8167069405940038186029401292a11846030c01292a108fa07c40fc80031df63fbc7ef8035021a099c269811c821b029405d80ef21d608847f5400383f2030c01292a1043209541bf8255004a4a8406181f103f23d6410c810d000625ba12ac2190a4e030c0fc80bb004a02940f892a108fa095407790eb1fe20b4401693e52579095610c81f9004a030c0f892a11046099c159857309a6149c12a94391dfd095612a8f031de6040c3be4255a8261cbc89093e52a9508667f081f9804a030c0f892a103f2086412a83150526504c08e872f09a61d94133833d06f50a4e78d89411dd10476012811d2871095610c81f9018607c40528025254211f425680bb052603bc87584c302a209547a090c31b9a4154170c14b084648ba12ad2a104aa1a9478d425588fa12b4a09872f22420954226844b00a615cc1708dd120ba216c81742e1a976414a149c025254212b441182670566134c27484ed05263d046868d0b0b8e1464a1c4293804a4a84149941301560a0478d4293804a099c269872f22424e1c85f4219a15207e606181f1004a11f425684a703f221acb4284d304ce1134015801b278a0194394872f2a8e1d94a2785d31b7d07e601280c303e24a840fc8218821b099c281810c8433086479e8ee706023c6210cc035127e4714003872f29361d947b785d31f2907e60f880c3014a0094950847d0176086414980ef21d607e46e242938432029401292a108fa12b44118267056613a42768f39209e42dc67b8cf50b8e00d42e983dd0ec214ec39589091b2a02b210cc1ad094e0094262921901562204394872f21c21d9499c805704320a4c6e485d31b3d0a4e256847d0d46099c98f84e909da0b84add921a843326cc82141f181860094950953b0c8607c410c901b1eb214b41bf8efb1fde361c01a92bd0da61b6c149897286ff3d642538167109a486439494131ab50886110802485a3356c6c6803505a108667f081f1804a11f4321953b0186029495080bb203606ec0d081f104320c5418b93c70e5e1d94890837f067a3ba21bfc1a51912582c519433dad4253c218bcd67068a35da18acf9b068a3d120f8d01b004a54ec95081f11f1a3cd46e081a5029624a445c41f1a0360094321953b2542129c0d681f1146648642538d651b9235d46e28c970a661c041c242c18b7e5144312425589a613a42768547270e1494689856084431b6c08e92bc8433009432184ad2d0a0c542698729089a00ac9e241f18ba2009423e86432a764a8425381ad243235946e491c5127e1ca4397805700ca1f343b28db5039a236c2d391a909ea140c285855b089a112c0f8805326b5030e01280c303065a0410c40c3818608647f4802508fa4a84902837f1eb208846c688a31e05088601292a1240a3d6423e837f0442059c12a87e32b2213a426984ad13f60b0419e88a31dfd0b0619e8d8a84ab438486f92b728e6356a110cfdf1df2228c6c242199c32030e01280c3043208840c1968084434a84058421981860094950847d095a088418b82552b220dfc26984e904320dec4998383067a0e8c7a082c11f310e8e49a814b12863ba21c1cf9b05823d121bdcd671ba236846bb8423034a1d4c95b4219804a11f41bf84ad04310cf62df863f055e04049ef421988fa086212ac02508fa4a840618221062e02ec0dd88d703420cf412a8e031c6237bc73086d1256d0cf605d896484ab009423e84ad04ce134c12a4317817606ec01284ad2a76190ca1988d7034228cc18b8e031bde155c69e4317894e149c18b833d070a0dec90887270e7637846fb87f30e02578a1bdcd451a5a34bc3808c968443030c01292a108fa08841bd837f070637047c682c11e690e0e1c182411e7a0b047ca43839b92367c1808d7486ff0134256862901d24804b3f867106fd0dee7288e2f1c023964180c5d3109a1d7a110c025254211f4a9d943304423942061c0c3004a) (ReplayFast.packedGroup 6 0x137c8c043b980c201b42558109077201149358790877356544e2932320990ede03083af8176166a1d4c37f062e018423b83150956372c4be8dc286ff0c540e091c50e52018423b84ab06f6551c83b437b838241ba1a5d37308c50c5e0e08315062e01642548191006a471490c893f0e525a84870928b0776414a18bc059127e41da180c3d3077e09c20e0c061011a140c030808d06ee13fc27e84f508ee0c5405d844d250e005416691df259a44bc1b481c1062e052c02c806108ee11340298191268242a402c819102964d0425483a9006a4f14396872301020c04035431780c211dc2268053250e12ac351810906f637041a588a9062d0dee03084ab271a370a1a5cdcd1b82364c4728dd0862b0c547f88109014a3fa47f08c2328261cbc89096b71fe90c5603084ab08ee1a8c08480bb062a31dc7e5808d106a0ddc27e8fe91b1243747ac88ad250e06bc0ef431580c23f8419685252d590c4e1db807f15f5045e01a819725b501860018061022e3fca150c0251f9d045e03081171fc106c68a38fa8822f045c03094130e5243849458fbf00c2045ca098729095243848c382b1006a01640cb93350346028405d8fd70b263f2c0d88ff1273e14b424b8f58836311f463d82d082ab11f41a5411780c2362408b882300c23f2c7f496891fc1045e08b8061000605547f98573000606c41508fc704763efa150d32328263f3c91b8fb68477040c19241b18906000c01a82670d1e06c411d88ef1fc908ee03284a3086200d4050819728264cd4394872d0346438486f90ed056208ec42a8fc10b6e54f47de423b84ce13a40018065086200d40508c811906488c1bd8f5904760c4a0d8c0031fc2504c39490e121da0ac40d88c8305a106c641a8003021202ec42a8c5903bd055624181170ae60184076815504ce011c26981b10a2a58ac04d809504b601a47f094390a4e31cc32f41b180063f840cb94130e5e44840d88ffb1fda5adc7fb41b1a8261cc44078065094600d415081698bba3fd20aac00300c23fcc0768483022e01942518061006a042418a86452c3605a4b758fc71f9206c499a8f59034605520b4c57300c205a218acff10ae600d408483152dd63f447e380a721b6177218ac57302d34c8c7f041178ae6018408b8fc526463f4a08bc0611faa01847e9806384ce134cab64061822e12a40308063032200d40b4837f278a0d14394872d21c21d1c1d68f85075e068c1dc847d00ae001c02c8314875f018c23e8117095201840c88035266a486402b8007062b0c546db43ad8f9a438425483ac86ff05a484581ad00c611f408b84a900c2064401a91c5127e48643968057000e36d43a3831581da099c02392b9012905a601a8169278a1ca487090ed0562045c0c8806509524cd40d1801b266e0184180c4971f2d045e08b806500060c0449f90ac860300d403281c38946006c85e411780c6000c213406380c2018c08b80650946064401a91c5266a1ca40d190e121da0ac424b890c822f018c832406180c600d41808061022e418481c93c50e524384b579062822f018418081c30006018c01a81090176045c18a884520e1045e0328035278a1ca48709111207d01860308065060212a40e18191006a0dfc08b93c500364cd439481a321c244448768cb519620ac411d83ae822f019408b893f20950dfe0308065060210b408b847d196a412c6cf933921c60dfa216c06100ca0c042548035278a006c39490e12222414a030c301006a01849e2842d0e521a4c870928b2d5e36da030c0030602064401a80bb2086422c03096af106a1cdc80a872b29a910b613384d3104615cc001830108fa042405d9685208a337c4e29097106a077a180c00300c60c048348427a13223dc4a7895486030c0401a84a300ca006c1c243af84ce0c4e96183b122e90c060e18003032202948288301129a06b485641c3800600d40e1896b0386000c1a28f9e838700d425481c3278a0d1439490e106263db4032801b1ee10c4e42a96af1f09070e0318191006a070c6238f6f1f0631147bb80a910aa11f47c8873723461caca6a8f608387064401a933701e6410c15c8ce52115045e15c848080c7045c21380630626471439490e121da1efc2518065087206440e18731101e1ccc21f8025014209a421690b1215e0ebc9cf442d84d2471439490e12726068c87682b109b64f5424b84568627109c03191c50e5243849c981a321da0ac401a93370626125c7c743138176018c0458469084e019449f941d09b64c8c2b983131b95018e031904d238a1ca48708427006a4cdc08b8063264610b4aca9058885b43b4158926b1ee5109e0319047022e423499184272b2a4272213c43f004a427c08b80bb011611a484684db264615cc18991c50e5a1d1cac687b70e461ccc01a842700b2052c04088bb0c45109e2178dbb1746114421385750af614a4295879e862703b4ab48257268e026c19f8778822f045c031831321524c8c2b98035035e10b2189c11700c6422c9918573035e411208bd1c50e5e448439490e1035a3d4c9d693930562175c2ea4063a38a1cbc3b2872921c210fc012819100c6045c26d90ad035a4cbc9c990a6822f4714031872921c210fc0128117035a4e4c47b41178626045c031843f004a00d447b9337087e00941588f9f0bae430221cc69b08bd0c4e18982810606))) (q (q (ReplayFast.packedGroup 6 0x6c04c84a9014a09cc0b3916f243104ce00d81d700da02ec149886b02650a4e0368f9704e702ec16181d684ab0ed48db41d78036004c1c08f3e836701b400d802d013217fc05d82df25161cdc39581d704aa09cc0d980a6851753148054273802609cc771883511d23b7a139d2a11ef5095602c802d14b6004c12a8f7d25423bb212ad28b0e6e1cac02c802d14b609549508cd1199e478c13d82b284ab4a2c39b872b00b200b452d82df00263c9c6198c3108fa540412a88de83af09cc00d809925161cdc3958059005a296c03691e32a020a2c14981d711320ad613d8ca519420ace44b867283af026400d829325161cdc39581d68463451c0ee831d005208c416e42938132006c0368059005a296c7ce8099003601b4139828b2516438416f85ff01761fe4244428ba5161cdc395950123c610bc39c87c10e7a206c3da8059005a296c15c82df095217fc00980a101760a2c76f8eed1812451c444831d05ba08c41668ee508d6116427b82ff295e0b9430a428ba5161cdc3959365030601640168a5b0bfe004c05d8f4705be08b2139c01b01324a2c39b872b00b200b452d82df00da17fc00980bb051609cca8082df05263e643fc8f6285274d940c1950105be2264116902a8517006c036809900b200b452d82df0bfe02ec14592a120f23de46648cc50d310a2e009801b00da026402c802d14b60b7c2ff80bb04e73ba44228f4082c34a84836406d8036026400982930e524384a3986ef1df60acc00d809909520a4c39490e1230e0ac437794730e6605849508fc918e231b47ef842f2cee01b4145852d08a216d47ea82731fd611dc255832d003e19143ce879502010ace00d809905261ca487086ef28e64a2c7de42938526006c016965901320acc15a947f23c64d9413d8fdf18d6060c16f8493085e0584016805928e64f6439b85b50b6e1ed40f68d05035e23e4322879d0ae64d0ca8d8c8e856b0acc950801b005a596483742b3803600b4b2c80131e6d0a4e00d802d2cb2058404c85ff014a02ec07781bb05264a84159947f030e59ac47f9071207609f43fc900a85673f1c1be8fba8527058400980a51df206841fe421f80263c72109c527284d075e16f85ff01764d940d9c1830459006e04c81d7043e084c0d98baf1766373400d8da10b8a0a646c386730eb235da00dc21f0366373400d8db703ae00e43228d871b820654196828f043106ce109821f03ae00e404c80bb03665a4c0308d751b8a0a4c1618d9e85272e9c5d585ff01760b7c34c41b3843e075c01c80991b1636146c682931afe5a1c0d985c51eb252b46be42938176361410981d700720a4a127d50d0599087e0eb80390132004c1278d67043e356a127c0990b6e075c01c80bb049e2eb45d880a91b42361c6e09265058635da127c09903ae093c2e8843f124e00e405d8d8505275a1c099424f8ba200e405d969300c20acc1618d74843f01846b24217a54235aa00dc01b03af084c9508dae8037019404c84a9002600e44f78dcb0132075c2db80bb042e10fc032801b12e204ce1618f588037075c01c8065013212a405080bb266e4ce40d6830300361cdc99a82830266060c6bc8525228221dc6c841d78072075c0328099095237346c5801b1b89085e01c843f03ae019404c84a9124e085c6e6801b0565085e21f81d70132249c01c8065086212a405085b714b6368499c93a30a4e0aca0ebc21703ae1cdc395855c83af075c6d742178132215410b8da10c8a075c03284a901820ac497781af0f3a451c45f421780ca4ce46c44213802635a20ebc065013212a400992a11ace004c95088351aba00dc1274099800602648584117850210f204cc293070a000c02c84a7005a006c7f9406d805a596439687230e52438400984a3060a08d410f960080c34f141d687288027000c00983a90026018423b806d00060c5425580351b8e1bcc6e7406d80060c5c00190bd0006016449f83148027000c04c801306f6045a009c01304d202648588315238a1cc440787330132075c8578cf119da01b20ebc0610afe0eda04cc061062a138c27a847909564e3485e831500c20ddc04c857f075d026601a93c50e62203c03084790956138c27a938d0026075c04c834683af4c8caca90ba838312a482583b920b9026683c82830a6901b6217806129be167403d84530b6e114414193d50afa20942f181d708de1ae434387c48027000c030806d00260ddc04c411780c20ddc18a84e309ea11e4255907b02274e348394099a18a420485e92a9216101b603094150176537c23c91a3004a222a009c5ff00c20c548e2872d0e8e01140368479042e004c0a3809900c2537c2b6941508f212ac05d94e305224cb2009c04500c2085ca6f856900da11dc25594e3062a064401a801304f6084c19f86d50225004e01a806109560c540c88477042e505433294e303821a8c056872921c2045c15a83452a8e3de447e801320fd0ad683696af2075045e022806100da0ad436a8116856b064401a80ad0e52438415a96af21510ad603094152099085e18a806108ee12ac1a583a929be433c10b837f09ea0edc15a43b9835a323215ac06109560ad21bfc06108ee03b4286809a842f01841d494df0b5a085ca0090cf00da0dfc255847706960c5c0e08315032217441dc82df01da43d404d95950b2a143c3c189bd13fe) (ReplayFast.packedGroup 6 0xcf4000c02501da004c0008061211a1b1c79b40618002026400980bb1fc23cdc8378039266e04f47c740018132004c0008f3f00023fa483b8483004a03b48cf806900ae05645c6962b032a12a401c806d266a068c16f830f1f2e34244d08bb88003048c01280ed0026044c0a180610002046a0a1cefd0d8e3f5a091c02501da120c00980bb00ca044c08d8fcb1dfa31ec0458159233e0a749de962b00d2096c32f8ff0823712a40d693392a12084a089d0831fea00e4030409980264a8477e92a104ce134c0098f3f2d0a3cda047d381042501b601c88ce804b023c036843f004a004c04c81130236087c0918f011e2209f41818f42824710fc0128013017608ec192875904fa211476f411b8226004c797806d011e10fc01283ae8227044c047806d007210fc0128123023641247dc904300c2411208dc08f00da10fc012812300da044c7eb80bb027a046c3ac8f868247079ca6f832d124a5744867411b887e009484f4113811e17140ac8043013201b421f80bb053204f4089811126ca1ca487090ed0562552413a80230e9e1d32089c4530072044c99b811b041e13ac441411b8072044c99b843f004a3e7a089c43f004a08ec7f941058242074409340bf817e4c3433486e30be902fe1a886948133023c036843f004a02ec24180450b8a08c40ee8885228e52dc14a888f0b16161418e8e2524120b7458283711042133425c408f80da10fc01280bb011e056424180bf04f6026408295bd03ba569c99685cd0b2244f41a986830286148a082d4df0956538c46140998176023c05f8105027a0a0c04c806d13223e9a082d059013302fc04c808f02b201b421f802504fa0a040818759020a3d9cad381ed04e6083c7c441059eae0ad205fc4830132023c03680bf05720c94a3287310e521e248709111206a015c8a7823907220bdc31c90a50906453c11c8391087e009449281671f321d647f540bfa0b20264036803911c202fc047806d087e009449282d4817f023c04c806d095216dc0828039017e4cdc7b940bfa08659dc7b64099811e01b421f8025013202a405f8039087e009413e8281206e2264ad38fa304e64cdc85140bf80da10fc012905a8153040c7e1409980da10fc0128ff3015201b404c808f007210fc012909f04d24cdc44c8f9e815301b421f8025011e249421f8025217a5a4c7cf409980da10fc01280990afa431204cc08f02b2010c036843f004a0264054946504a64364398872909a60c2c3b78005067e049c07e8f9e81530264036843f004a023c0ac80431f863fdca80889321b21cc439484d300121dbc8708005067e049c07e80bf1fd90266036843f004a08e47f9808f03ce0564021806d087e0094a3282530e521cb426990e10f6e0bfc234914f08c2007c02b8123024e4c3c84c90ed056205341e18270811f01b421f80250026120c04784ab09c613d404c8f011e864e3479d409980da023ca6f859d09c613d42558483002602644c48f18813312a401c8013057202647a08eff00c23ce204cca69103a23ea047c06d087e0094009808f1e9200e400980991e62307461080a8813300e4032820f0476296c30f408f8072004c77989111e2d01b6009806d011e4a8478d808f104615cc950809900da004c4e28f41011e099c24194312542000c00980bb185e077a047c0131e4a023c81f40b39f96108c841408f8906023c8a780570132444439b872b02b21184021806d1f9202cc83f82812a0e0582059c00301765404118900c811f0264001806d017608e481e907d0166044c31c827320f2559c047900c822708e404c8391207d02ce00180bb20da3f246628cc920c6063c11a90790d323de204cc00300da41ec001806d00264a847a1406d800601ec009806d026606b404c92a1208202cc0ca968500c20eb4000875f0fc653649a081fb039902ce950903a80db01b4059811325423f3495081590086120c00180bb030e3ea408d81b0830f4a8415082b90206238ca8081e70e6208e47e887890c720bda089c0131df902ce03680b3022609f40018013030e099c26996851e7250c47854187835a004c7948f271e423c1cb5794c50e6e22c47714113803601b4059800300263cdcb42950709a61ca413383ad1e5102ce00192a1022642149508483000641cc0c3827d0165061e0ca81ad01562204394891520d1044eb5787370e564a840d6800301765404089827b030e334466782b31efa22c483841878e565404059411b84621fd423040b3a542000c05d859b0ff204f48048f5f0a6602ca089c0a50156541c0c18187040640441168f5e80db129c00d807b00da0a040d981ad282e203c3c4881b03ae044c15c863707222714953854f11f6540c33a8729043a157c9eb824b0fde1602089d2a10906000c08d90690956138c27a81128237000c05d811b027a3dfa139c1e72b1e537a0ebc5d10006004c0eb89171e51075e0d685d10006006c05283771046099c2b984d3138a5a1430d894c8367000c00981b31dea3c0421d88228367010c95082a118b6317c43c8391138a4f5c11c857323a63ea2036c01300da04ce77992a11f6d01b60018099254201b482085b724ca40ea04cc0131e2a099c26996851e3101b600192a120763dac82080612d0a00dc26993591ff9006e00d8099036612a4335904c8037075c03680bb0266006c1618f8c8037)) (q (ReplayFast.packedGroup 6 0x23494587390f821c8c39e87d10f121cdc404831b0ef618dc15c806501f2108c2ee870d05f6157c33782450d5a20c441c88010fba1ff4a5f8581102611641828529026213e208fc08d02260ae403280f9000601848618221084654847cc811f1b9a4a2c39e873b0f121d94b3e82fb04f6090c815804b0172060c0cc95ff02963d0208fc08d02260ae407c806129a64f9c13d9443212d046e6d1903f0eb63c7208ac14b0229044e82980f98236417408d8061022603a403281ad0a4e023425486eb04260dcc3f887f70eaa1cfc07c95f08237018408980e900ca06b404684a9000602ec15c90350e761d943f9821302fe047c0cf9205031e06ac7778161023506ae03287272a2635ea08dc297033e03a47a78d6d02360c647898243155213041788aaa831f01940e6952103263bba0bfc08d00ca12a40d68113206a1cec3f982130eca1cfc15c806101d2149c05d84c1031e0734a908193035611440bf9679240a3bba0d5c8af0356239a0c7c08d00ca12a40d690350e761fcc10982b900c202ec0d8818f11e618dc178817f055e23520d8d669055206ec55682f11575063e0468065035a40d439f852708a212a439d87f304261cdc15c806102fe59e40c78d6d2a2648146bd418f811a019403082af2cf2149c25480a10e4e3c4c46e81c713b505fe03280611bb21c9c0cf8f4e823f103c9c782dc822701940d6808d0006018405d8113057240d439d87650286480408f8319052e481405b81bb030626bc4d682ed0399047e08f89b0828752c40304113811a0184a589137240a0d0408981431abe3b84427905c828701940d68727283e35c2089c0651b361c9c78a40c188c60054993408d818202340018065217a1c9c7a440c180060184a588dd4811b067c030406d91a24ca2032c00300c2044c0c78065009a1134281808c80cb03040a1806d00ca36247df8fcb02fe1fa20d7c46b1f95063e060814300da3efc7eb881302ff149c7f441138182050c036806508d211f47e58061022636247df87e90a5a59a47ac41139f7e03169308268818301b40a185b709520184b5180c108d211f477e8fcb0eae0a8c7ac40c180c20a7cb5180eb028617440368065018a044c0608fcb009a0d5a060c061053e5a8c2db85d1085e10fc56580c082270184075829f0ba25a8c06285b702fe10bc08989cf117a3bf20bfc06101d60a7c2e896a3018a16dc0508fd71f963fd4aa880f482d743fc03041439fe2000c03080bb028601de255847729c612ac23b8169053617143d68077193a093a0b4c6450aa1050e7eb814302d23efc03096a325a6257477e81831f9611ac9c48fe882d33fa403682b91fe20184b3c920510da3bf20a7c6eb15f613044e1414380ca3622060c9cf100e1ecc2ee80c0822710bc2db857d139e35f47d58ef10f660e0a062cfaf1fd63fbc77d85b70db618d4463928d1f9103067e892771e0502662e284ab00ee118c27e810080db000c7f9406580ca3fc4aae806080cb018403284830ae61dfc2e880e924021f62032c06127ce000c030925f0306534c13d8ff300ca10c47ea89cd1fb9019605085b71fd254f4403816880c301b40308065000600047318e651c7e396c95083770a4e044a036c0011cb610bc0328003000202842538527028606b47328e631cce16dc980821280c3000405080c5029e01840368059013212a42db8e3f1cb610bc1a793d90e7e381412a80c080c3000469f814f018a018400180011cb6149c73280010fd238ca062c0c5029f01940008e62818b000400180c51cc9044e00080a11c92308c733939f090d03de41d8154818b03140a140f58fc6201c2ee89cb13f503160008e5b254200046f883ad0fc600040c987272d6e3512055c52d26da159a032c0030002396c0bf81ad0a4e02ac25480c5000202ecb20806520ba2fb45f38beb05725abc38b86990e6e1cf439d8e0b0eaa1fcc0c4937d1ade05aca9095610ab237dc007800701ea03dcabc83f9083e1fe43d38e290ea21f843a1814f09f608f42cf822280cb590414c817f035a171429380ab0952031400080bb0dd6084c1b987f10fee1d5439f96af17a234d434c859b1bfa38b40c48d6f02d60194089417f8156031400080bb17962f3470782b90d3206ca0b3c63924250316062809880d301a412d865e8287000470c40c58c8a1e74369828f0b8a06bc34495e1095200040c78527036207f413b82b10046078c0628143179a3874487882f0dd6384c0d185592a1251620a1c0230a4e12a40d681670286084a0b3c00101422fb448795bb1c9e05fc218945903060e22062c527095200040b381c30286084c7058189018a4d520a1c1430fed070e00081b39c3a211c7ac41b18c8a1e741e583b101760a3c0dd818f02ce17fc42c80011cce1bac8b78a34831f000472d41878b6e10220b2c46925ad05860b2800b095205840b2c52d0b6e12a44808451000e1d746b7416180224aca0a1c73f275904f623584448247000c05d811b855a44d4994804b0b8a4834a5b88d107860c1c8f74113874205949c140ab8002399204cc00100063992036c0011a7d01860008e3e804b02ac86d92a680374f1c009d177265d000600d802501da120c00180130002018403686c70956138c7a196971e0101b6000800300263d2403080010132009407684830006467c02b9081213e3fcc01c81c280c3) (q (ReplayFast.packedGroup 6 0x3140d5431d8f9a214a18dc68b11e106360c686ba86334ab457985f4802318fc9e6400d80220034af54317832a088a18aca0f151a01fc522430fad062e82185c46918810c1e9be81a910fd0006000848e860700041f442ff800251aa178c00117e90b960008e8e85bb00046a942d580023552166c0011d890b0e0008eba857b000474e42b98002352215ac00117e50ab60008e828553000473f42a1800239ea14ec0011cdd0a4e0008e70851f000473a427380023b1a12dc0011d1109660008e8684ab00046a3425380023a12127c0011d19092e0008e8a848b00045fe4241800239e211dc0011a9908d60008ea084630004739422d80023a7a114c0011d25088e0008e948443000473b421f800239f210ec0011d01083e0008e988407000475f41fd80023af20fdc0011a95079e0008eae83c700046a741d780023ada0e8c0011d61070e0008ec28383000474b41bb80023b220d9c0011db106c60008ed4835b00046a841ab80023ae20ccc0011d55063e0008ea883170004748418580023ab20bfc0011d4505be0008eb482d70004752416980022fea0b0c001180905160008bf6828700045fc413f8002300a098c0011801048e0008bee82430a642eb8bb50196265208fc4a10ee10456aea96450f96173a089c01d002a0482083c4d509b21c7207cc02f022903ce51386f7144903c60008ed6804b0a0401240dd8002377a06dc0011d3502ee0008ed281430004767408d80023aca001c003209a000429040658002000c2908d9e80c3007c87d40039b86000c030805923f648942128cf31199018600085d10bfe3b2c6798cef00ca09a48378a6d24c220442348733285629a40208e528007370c0468003215e01643d485c5053227e40308e53095e0f747f080e3244a028405d40c182ea068205dc52503463cdc611882b132a05d47c740a181c6019c16f804309064402046c08d0c6612bc07182bc811b000431c8ecc80cb33cc923403d81be44d2001c003007a36142118dc8807b09ec02c803d00b209ec06d8e5300b209f403090270846040a030c83b298a011403381dd0052171425783dd099e14f202cc0011d95000e0008dc31d9609ec001803da9a648948fd8d95084a00f41408cf7119900f613d94d31b2a10948fd922517b62332001c00304fa019c13d84af01c6489401e8059008a024c09c85c503ba52dc11483dd005205e40834059a44a068c03384af01c6597413d9643192a491c4fc85c5201630fc1ee924d204e3c2c29280591ec2062c68e92b080b305d480f88b70ac500f68fd82b100ce12bc071965d000609f413d82df0472089c17d85c52c7a1e141ee8755007a4c6c926902713d61bac80f403d895e17141ee852523f6089c91281a3008a09640ee94b7028a04fc1d0817901e205bc624400384f6036c7294001823e00040cf80f90002000c032803d00b2052c9a081832a8500f60008003220a00f2001c061209a030400080650006018415c808d01421dec05d82688183018419e40bbacd23e3a050c0a1000201940308d9f0572023439a40a1a9620002046c0f310dd01960308f36807b01846e14003800601846e1808d2aba0002001c00301f2047c05d803100c2048c01e846906563cda01ec12300ca03e408f92110e761fcc0508113011a000403080dd0262417401e8241095607040c184f5018104c6046800112ba060c0c2403d80c240ec01e90428247019400080612d46413206ecf191e4203ac15386450a7e176479e80dd1e59019607c811f0142023400080bb00c22374032814b2cf23cf208fc0612151044e07c80bb00c2044c08f88dd02964a8479a411f8002023496980612095044e05d81e500c2000404692d300f65aa407c805924221ce439181f50296044c9508f18822703e402c80bb03ca0184000808d25a601ecb5492110e721c8c0fa814b00ca4a8479e40f980c23f82073c8a720fd0376375846b13e502f671f846b1c910196b5782b900c902ee134800102460232050c0612161023603090ae80ef12ac23b86a280cb18e439d87f30e7a206c25486eb035a31fc933400180c20004729403d807a11ac195406180c201dc14f826900c201dc075928d011a019405d90ba811b01940308077053e5a8c04685b7128e3cfc85f90770c6a1b6c2a540658176018403b96a3011a0194050872701ba3d1c2db80bc8143028406ec16b00ed028603281ad0176018403b96a3011a12a405080dd220a149c6b58d610b6e10bc3cd87f1042635b206ec0dd00ca064c29380bb028637644608db281bb01940c981ad0a4e02ec03b808d0952018410987f123ea3d4cafd91051b6102ee03080772d46023425480a101ce4b4c153895d0c8a060c07c85f90b6a02ec29380bd1ad227746d740bd8a4e018403b96a3011a01943938373017a1bac79540bb80ca018403b80eb054e03e4b5186452b1205a428e84690bfa4b4c14f80dd0d06000c2fc86c901763cfc0a5937b131a262c4c786f720f903e6030807701d64ddc00c895d054e171425f40bb80c201dc0738dca80ef044c046806500ee215439d8765057203e403090bf084618e4a9094431f2e09ec38c94d31e7e372c0c9948080ef047c07c800300c202ec03b9094823f019407c808d00c2047c0b08131240a52c46bb413181f20234089806502c201843bd81311f3659a481741318226) (ReplayFast.packedGroup 6 0x221c39487cd094a0c8c41f81a30426375a191c31f00ca1bb46d1830d110e1ca413e84af0bfe106c04f85b1053227444ec88610c1a54f218fc0c91ba90c360ca8d8885e3108c6eb406181ca018488142d5847634fa160c4a504250ad626089ea855f375c31c8dd4819308ec0648d3e83c70034a2884ef0922169cad5803e819306b421b863f0b7e03246d781e30f1e49343d842a387e644720f1cd89095a16fc31f84ef0bea1b4c6e1942d0e5e44840ca93db0aca078c2928255895e0f7211dc23b1b4645f411d82b90e92095211dc1ad01be27f4151823b01320a9e16b91c70b960a5c9cd42a3807a374c1a0913704fe36246d7857d054611a488f87bb101e4aac6b68895240a2322151cdaf226e06b46c481310c660a8c26d8d68854715f413f9395061a1eec245880f0e8a4aac6b6429d8c7e1ec416b956f24990a6e01c802d1b5d0a3634086e6850f1b4c2b2426b8336267a12dc5a50f39095612a800105a9095602582dc84a701cc41f947d2cba05040de424d9b961bac6eb423588ce160c897836f0b5a477c86a83690c4a06f2064c63f086e032411a847128fa132c29e86cb0f6108d621b863f12f61244889856f04d64c0a0a8c5bf0c7e12bc23e897b0bea112c2748100819316fc31f84af02a208d400a807300e2032431691650519092e6e588631b8508d631f84af041e0034160420f851a10dc00c82d7285e490a0a8c437095e0542105c5bf0c7e12bc16b92eb0532151431641fb85620cd20a8c2d7238e035c00f806f27d650bc0de414393e612ec503413f895e106a098c4af01be130a07ac527273e03d2091d50722464f6a057d2550d7d0036006833b06724c0c0a1400d86c61984378815106b202bc1788131024604fc375800d056a0e9416f810f884610ac0b340af821e0d8c33086f11a0e02bc692415f813e06549b28733069d02be0a886610caa0d941b1835906ce02bc2e08c6719021bac31c96410dce261c36d8b94815f16f40a8836506c60d641b3833705be108c215816719a633e4293815f015e136c61a8323177607ec5f285a3245e31440a3967283f712bc06f89f70ee502be67c8cd308460544330865516d22d945b386f90dce15940578be482bf33e466981510cc2199c28981b90da651bc2b284f317c9043e25783630cc21bc40a883590cb6491c950847d074a130c18f80df0856043c6758c6f185234445d782e117b9043e1d2810f19fe32145f48bbf187255b40a584d3089a112c029857314b2329a087c35906ce057c0a8833703f6319c6408c0d1796149c3758639287228a40878b5683f70544211816717ca2eec67c8c3503bf052c917400d82a2124c14384230019075e23592e0831b11cc2c188ab26dd05be31c964c807b012c01e804d01be4b72079c411057d00f605785c300960abc37185fb007a5692075c0f31451031657d8af70dee2be2057c5c5015e194c331804b007a037c157932525ba00642cb853104ed02be02584af07ba012c06f9325033a14f204cc0031b8d012e02584ad0b7e0f7431f80eb02120abc9ef91130da61b8c2b9818d015e075c04c40af831a02bc07580c502dd0636025863f055e4f7c3729113095a16fc1ee94512c2a56ec2b4887282df012c31f82af27be1b8c2df84ad07ba06340b781d7a4b6075a0c6c0af009618fc15793df0dc616fc25683dd01d6496c0c681d780960abc889804d26be25ea04cc20f0132088a0c6c25b060e075a0b5c19309b63d4c3f387230e8e00ea025c04b036103aeb3c821e8097012c15380eb26ee257432280190b8a12fc3ce40c580b20e2c127404ba40a012a04ccf590a5a0632025c0590b8a02bc025808d053617fc04c9133016a02dc1268049265a09dc1d083bf0a6215cc06295d30c1605aa04cc5c5009602bc019829b0bfe59e426084bd096e11542fc83ef0ae61b4c292818d0e8a0a740c489f508d60264120418d852606347ac416b855a225417240c58526212c7ac40af8536534c0d6404b80964a840d5406d8b8a538c48f84648097012c2ff81ab08fa09140ef959080970a6c2ff804b00d9003631c8b6e8013007c1059230800352c40d685d102d6079406d800d018a02bc0048000815f15cc3bf82fe8013090c018827f0c6e4e9c0ae4001801a036c0b5827f00b2090c018800105be52c40f28261018a18dc2db85d1015e56443bf84d30ae60574403880b101a20443e787230eda44843c591c9000a07dc17e800903aa107c20c8081029215342a39527090a1e343098798815f0bfc2ca80ae8003003416f94b102d60794130827f0c6e036c02c85b70ba2064c00082ff0b2a4a3c0fd8243015d00060b5805901b6064c0f2800d018a09fca5895910efe134c2b9815d101620343918747224200ecab28000807700ec121814b273203e2006c08d001a43fc0d5400d854608d4b5180db00b20a740c9800c846b016406d816b0afa5a8c44a82ad125a240a006d6a301b60164a58829d09b60034125416b82d6481411a94b1035a06ac12780db00b20e2c529821e846b48140b580db00b2174411a825304aa0bfc44a4255833e08c20b5d20501b652c402c832b04aa0314ac884d3033e094c0c4800d02d5095602c80db296259a48fb8a530306028464c800da5821f8c3f390df001a1d1c9a8825501f20a72195d0ff0119031623480c4864b4b9c17f40c588fa))))) (q (q (q (ReplayFast.packedGroup 6 0x11f401b816f09a602e40c280dd286608a414780e9005648f49028258830b0614a9d956d051d0616293802b005a06b205cc47d09a602e407fc0ff2ada0ab207fc52701fe50e414982a910c6468c13e823081ff52ec0f482928173134c06e804b2aaa15cc074802b01720aa415688eb00f208c2074c4ad01ba5554025847d01d2534c28a809b040259fc8a183dd01fe496a05cc0b9045a48f490282e4817301ec2b9804d009602ec3be88eb04f601e405c818b030607c201bc16f006e037402c800b01d20d0201bc4d3006e036c02c84310a4e0614a1c821c830b2e843f18527013e57aca1c82a882ff027c0bf8199031e062caf5887a806f11f40c2844f09a6163402c80372ada08c201bc4d3006e076629381ad861e50e41494185808e06120b7c26702de0616005805882df05bc22982a108fa0ab42259591089a037400c897b055258b414994bb051d05be133847d0896564406e802b08a625ec06d80590a4e064401792bd01e21b6c05d416181425a2410f4135857e06e208fc20329760b0a08ac2e715dd002e00580a0821f14a4219802d013e1c3c26394968193107c3a0806d829253ea005c02b0362032406e806d021e002c0d594132542087a005c0dd021e037400582030e5e448418b96b680171cbc89080dd0a4e4a8400582ad2c120a4a005c47d01ba027c2db87292a7a10cc00584350e5e4484293939f0e621dbc40781972d6e045426984dd089611342b98053030a0a0cac285e30db20584116871d25ca04763e1846c822b03740cb92c0821f16dc252809f069e1ccc9e380da80db02ec01581b101920374050806d048a149c016883501e209a423e92a105a2087c158819702de0234322825a80db06ac08781c301b60cb414c84ab005a065410c864508ee1af4036410f8b26023497181d704d21fe410f41058c1e180489640c98362012c056c001017500ae01581ac81331ca439790df0eca0922032d343024900ae11d8d3f1b860c3408280652c1e00ac6d7842f0536027c05687290192364caf580992d123572064c0c9020a00ac14d80652c1e02b439687b70e62203c6d7857d26ba560495580991ad90326082802b05360194b0780ad0e5a1edc3948daf085e027c0648da11b1e57acac08d5f0133041406480991b420e9c6c4409980ca00ac6d78105019202646d38d8f03b215f493d86db20b90266293802b053636bc082811d050202b439490df0132172c16b8d89021e35e41d8819b01fa4c0c41b856b00324e840db8114821f0b5c2e581a9149e5a448f383a1028e4c0c13a801902990266082802b05360a04056872f22425adc6ed4065805636bc082811d2b6e0774148809900ca4d6446195a7189a0fec2b98d791baa10bc04f80c9021e36846db8281023d043e2db84a52ced0196adb8287013200ac6d7842f0536041404f80c900ca084c26d8d5f1ace0a04af592ce80cb56dc6ea402b820a019404c802b021e0a1c6ea811d026a0a5413480532a9d0a562db809f110e1ca46dc95511b9504d609a92868057047401580152a9d00ae03280c9013236240ca84af01b2068c14a802b014e1cbc3b281cd05e2368a14ac11d2a9d019603295b704970b5c23e80c2842f0b5c25791c701ae007c037930307560ec40de4163a4820f24981411d847634fc08e80990496134c6c481630502218c6e5416382c636bc08e809909a601946e685272872085a0b1c11d1baa01946e9811d0132134c0b182d50427084c6e54163852a047404c823b02c634b40c98d8882c7058c04c4295823a026412584d310ea08ec14a8d331b12062444c8d2e852b0474143c30d0131092e08e84d30192019411d8da11a6a36946d38099049636bc1868212849703246d08527047634d495094391abd084e29384a50b6e027c2178039069e57ac24687330f6602b42ed844683b30324032827b03b20b746d291ed04fa365a0ecc27b01920a0414195f90571047608e81ac82f318ec65d411d85aa134c08e801f1b12490c16b85cb095a141420986310ade00fc27f816d04ea09ec125416d881605e40de411d85ae172c08e8254821b0b5c00684ad08fa13a4276943702da493c2c3810c82db0b5c0614135a25e0fda087c0c91b4504160328dd2819301940648dd281eb0394b1c40c9835a039440c81ad0192375432184af03b103266e582d5019236e404f847d000603d46eb40c9800636bc16a8135277a375a055c4a10155019603281ad258a05b40d68065228e0b4c6d180c9050e3624082836117822ef40878bb282db01948a38da301920a1c6c4810506c22f045de8bb302da108c37582b4820b03240828099047634f46c48d450192350c37584a500ca52dc1d08871298a34ba082c065052a58f40d688351b5e3624a5b914705a627e42e2825501920abc10985730b0a162c26695bb1af2026444a8d67009e0d349a18104855f019441a8daf0426019414a963d035a20d46d794b7074236242e28255019216142c595bb013235e4214942d2356293a109c065052a17140d680c904260262143c065081a52da126c5c304a9019603282688427362412a85fb0a4a0a1a032c23b1a7e06b4257831f0bfe106c3768da304fa019426085ff1b460abc14c824d1681019618f80650dda368c18688870e5e448425785c507ba14946e582130532572c2fc4213863e01943768da3061a) (ReplayFast.packedGroup 6 0x3fa20b4c6db2bd61bac4bc4161a2ca057ea76800082bb00bc7df415784f605ca0a8d249000104fe0178cb8826f00bcae99058826b0e7c31e410d800201c411390d681cb00bc71940c3805e0d741b4842a814f42dc0788e6a8143000420980f301ad0276920800080c3000423e844b00c20434000806108fa112c227801501fe083c0a8406181861304017847d249e208c130800108fa029c09f844b09d213b4269924f2aaa4a840068823005603b46118269013a039409a930b07be0f6c53c80610e02028209acbe119e631ec0788d0881cb00bc1ea83d707a24c2c53c8cb90c723482053c00108fa112c27684d321de55549508823005612bc0728513027e23c405380ed184601bc18081b8814f0004017847d089612bc27680e511e204fc07f851309a65554950800d104600ac1698c232bfa03b409a806f085606841b080a681db399c85f8ff501e242ca074cff1215e398c43190ba81cb130406140e1805e1c6a06dc02f07ca309c1f340c3800200bc23e84af0986191c000802f08fa112c28a84af089e0054069924f2aaa4a84411802b04c2308c06d88b3034102e601787d51c1d02ae0178e6c814f13b437a922680c311f45438a890896134c92795552542208c017802b04d2098451e95d300fe5aa40f781570c463c72023c001008e019c07182670a2a025202cc02f1f6e040c708402580020a049b2872f0eca1cc43c4880f0e5210bc04f84a502ba18dc01281370ed215d42bd86190a5e1252017c00100c2029405c80e1005612bc07280a3005e02b423e92a121d2106c2d880b1034226944d580590c22265c18480db02721454b4686d680b30004070802b00c202e405280b1005a027c05387292162030c84f9551217900be055805900c200bc00080b9015603940518fd70002038401581af0157000405c80e50146016403080a5017245bc05587290e5a1cbc39187b7224203a483b907f21065adc83740e980c203a485d80ed212903a60008061085e1f343df80e1005600b404f80b901d2017c076846b093e504410a9295066642bc7ce90c72662116c27b84d92bc61a5c37587fe81d3427484696b7214102ae0008061014a02e48b780e126ca0892037c6a72d8e07ac54e4061800245f4000806f095e018473140a38002228401f406f8002028c162800101ca12bc05c80e12052035c03796cd037a0ca419382891725028e00080e5103203a472980e91cce190c05c8e191cca381472485b7014610c4055414584f20002097c0010a3a226a08fc35f26a50466293885c81ff000428892be81eb205c07a8b890dfa2e1207ac6f90e062e1a078c02d061d03be9e981ca81db000407084e1005503a68be800081bb0d24b3940db933e22444c940c3800216d407a408f84d2565451f89470fb2023c14181228177060ca228c228173000407284af2206007ca4c40ad800212bc23e84c28143292c54c81ef14f5023e7e581951c7d0236000806f036a034a045ce5b1fd241dc84a941d1e7d01e6000853b049901a6252808f27b5018e7338ff52166567484140598dda0002025c58d04c100de08c9595215d00d6a798000805f44947e5400b955e2c5c0e28a1280130a041f540018012000495081ab00b200e401780bb001606c431f85bf006a036c05081950a4e11d495e403581b6023401a802b00024a840d5805901e200bc05d800b0362028431f8039014a108c18780ef245e134c29f814709e100d600092a10356023402c80f1014200e4021815901b6168c1878549049d002e01780bb01e2000495081ab02d2051402c81090bfe002c03d80db032a00d4046863908464d94398872f0f121d94aff932f025e00dc13e87f904d100de17c82fd04360adc1c3915a806b01642ff800b090600040ac802f01760914076809b2c5601a48cf402f80b203c436d8001254206ac01c80db014206544da40098002067c06e4001805e06ac02c800102c20372000c00100b200bc050821f0386149c025800924be060c19286c0801300ac235957301b5000623b8059000200bc0049433006a0372004c00901ba0164017803582c206aa004c059005e012c9f3802b0356023410f80bb01b603c426d81f880030164050802f0002087c0d5800b0a4e00d406e80090c8a065c04f848319ba127415289dc801300d406e8197001603b4293808b08d200dc022825721ea026c0a3800904f6406201bc19709b610bc293817f2d160af417f8744806b002c293804b24be0a7c0c182ff0d810006050802f006a00dc110821d0552129400085b70526057c06e4037806e07f40f382230586000408f80dc806f002c293968901ba497c0c186c1015a002c0d9857d25ce066201ac04b01ba0284017803502c2088201ac1ab0096037401a84db03b100be0508059006e00bc005837704e6018c06e804b00020b32031c24100c6002a017c037005e00ac23e826709a601e4120956d01d101e613384d327ce030c06e402f805e11c403c80b900a64d7c26980c381fe061205cc079095a02e416f8643030a134c9af8019058e59ec58340b988e201ec05288db01de555c8758621018501e606e804b08e256441fa80792536169c46d407980f601e2017c0370482070423e8193029606ec01780dd00965644a1982cd09a624d40e8402f8376064c01785272ada4af426986db089625ec166403780b2)) (q (ReplayFast.packedGroup 6 0x16cae9804b00c215cc0b782691be2399c724814b051e017427e8e5b006208dc0bc8e051152398a035d2a1009a011c015805b2ba6012c02980610ae6114c0358e6304d237c4733827f04a501ae4bd806080bb11c414f804d00a6016c134806102de09fc73185c5290a08d4054404d80b611f402680df01c2113202dc03500a62f845ef80f680a74a840528c2300b6014c030805b0b1a012c10e8f371e8e52ec7a5405380a611f422684d3001a01842c685870b1e012c023802b0ae6052c02e90af03a233cc8548281001205548eb90b11f1e1724add825480bb012c023802b014a03c412490bb126a03b202dc04b008e00ac016805b2ba6017407c8729043a0a94124813f0b82012c023802b013e01840b78307047601e4312818d0b6a55440e0405d8096011c015805b2ba604dc0a0872f2242087402d8047005609a409b82a30096064402d80470056574c03596b70541016e02e804b008e00ac016805b01f34f140e8405b80b601740e8405b808e4a8402e804b005610fc15081950e5e1d943968723005a097c12e821d029643c40ef808701020fc4210805f00b6047202ed2a100b901b611a896880bb018402e858d0096011c01580a50ae605bc611826910b6221c6178c2d0e5e1d947a585c5265e189479f81a91dd501760258047005600b407c92a1215e3d1c9e2814b0e5a0174391909d00be020202ec04b01f24a8430f8047005600b4030857314b20b9478790232056328c9e285270e5a1cbc95e81df0e461d1c3b2806d010243c4003805d02750b9602980ff26bd03e69508047005646b439687470e46012c14082df00c215cc016847d1e9606440a5885b0102001c07c84d3089a014c13442dfa35a44a40bc4253829600c40bc400184a6000210bc2170001082e1058000853b0fec000425584aa00020f1c1e3000104c60988000846b0a74000416382c60002054c235000100be01780a8823700bc08d4121824200020d2c1a500010b76017918c85b700bc49042d9a2a6000216bc8d300010b56981800085a716cc00042d18f1e0002167c6d700010b368ff8000858f00bc88042c5ab6e000201fc03f000104460178110854f0a9c000406b805e01aa161c02f2de90af601790fc842300bc10842b9a486000215bc02f0fa90ad601787bc855f27e400042ad953e0002154c6a9000102460178090854b00bcb5442a3805e5a9a150c02f20b904e609c8000853f594c000429bacba000214ad1f900010a4eb018000851f51f40004289a38e0002143d0d5000109e69f6800084eb53fc0004273a3da0002136c83f0001099e3d8800084cb20dc00040d581aa00020dbc1b700010986017905e84bf00bc65b425d805e32ca06cc0d90001096e0178c5880e301c40004259896a000212bc02f209d093e0179058849b00bc7e0424b805e4152124c02f20a5091e017904a848b00bc7de4241805e416a11dc02f1ee508c60178cb0845b00bc6564229805e4142112c02f1c5d088e0178f18844300bc7dd421f805e415a10ec02f1e39086e0178ef2842700bc78d420f805e305a101c02f1e3d07f60178fc283f300bc7ba41f1805e37f20f7c2db000107ae1678000819f033c00041e985ae00020f3c02f08550766017903e83a300bc82641cb85a600020e1c02f1e2d07060179046837700bc12f41b5805e09920d9c02f04b9038e071800080cf019c00041b1805e09820d7c02f200906b60179000835700bc7ff4199805e401a06bc0d70001034e0698000831f435c00040c7818e0002065c0cb000103360668000831700bc7184185805e38da0bfc02f1bcd05de0178e0e81bf037c0004173896600020b7c4af000101ce0398000806300c43c287870ed64dd20b0c02f200e38dc8288283032a139a0a0c02f27ae47147824133805e38bc82788ed1ffd03a64c289e100fe26ea056c02f0c8d012e00080470056012c05680df1c3102b623e80470056012c056804d1c3102b60749201015903a622680470056012c70c80e18002018434784af0986091c12a84c9007a44fc94d914301c214f4000802f227e00f4030868f048e09540bb88370c8d03860ba95d0815b011c015804b1c31011e23f8046809700bc025847d00c215cc21f80ad00a611342698fe101c204ccab68fbc81c33f8405280ed0206478c398880f255603a2056c04b254201842b980ad0206038477f8fe31fd63ecc0cb94130a4e090c52c85a929290386056810300964a840308573235a0024398880f0ede038485f8fe71e063ed4293824314b2548c00240e1800201842b992ab04963f92056c02f009601842b9843f026641747d38fc11f76065c29b404b805e02b403d80a500c220d402580e102ba040c2608001095e01840a0897b0836536c950800d18f60584454862509d223d42f585e90a162b743a58ff482c306840588a43149629143028ff28283000403085890b0612bc23e92a1001a119cb2987db09fa0634456930d054606840588255046a2924365863f1496291437c8ff4815b00bc7df8001005e02b423e807b00c212bc08181610a06113400a805321ae034c13090330282594c0b785011372132c1364161800212bc05080ad00c200fc0b0816f82de20d4ae94161805e040c03d8161009617ba0b0c02f0002191c16c816082df040c056863325420294030857318463f847fa8ff10fd6) (q (ReplayFast.packedGroup 6 0x49400a813902b602a20dfc021008608ec006816f0eea0cc415480c3046a02fc9a181bf0509010e0c48042842f07fc05f8397013506de0b780670536062404d82bd015a06e2010c16f014206dc010823b02de0cc40ff80bf072e097c148821684bf062404d4217804206dc0b78331017e0a14ae980ec837f01fc0df898e836f008411d829702de1a7c06b821704be08f40ac83c70342098c0db81cb0829098e0b7829703420234006807106e9097e0b780d7004208ec14b80b103060ec48b583e2842f0e7c1ce816f01ae008411d823d0a36026c076825d0532085c056425d84ba097a06bc39903fd00860b783f304760f5406b82610be20a341ef80210f2509860aa851b0ee5097e24d89c105e627a212ec49b0e0e1be44f5425395d2212437e8aec829b007400a814c849b193432b86e681af547487380d682b326ac4ce86fb1351042e0c1810a80870564021802a84930ad40ce96cc83b72c7441941bb821a003434f839d03b606040dd423b847a276412489c70e021bec37f89d313ae27548c5851f097608ea124c23d13b205bc0ff80bf072e0e6411d89d50dfa12ec4e9423d82de028211dc9811372272403f809a846f027400f8288846b0d841b681e6846701ac54a8e4104fa4042116c2670457104c8b08264837f03b405f81ff07320f341ea897f1316260c4c68243037d089e07682ed130a0e641c6898b22fe260a111c103025d088605f8704843b201408f802b013601142aa421b806238fa10cd5d305090806113819683ff0aa40f341fd9e96399c9da90a0817f0aa405f41fb85ee476c1588057031d07c67348e4b04f20a740fd803e83d708e40a3947680e301c40f5818e83c718dc31d90c883b704340cb41d986b20d8c0f341c38c76494a0c0c16f00ce038c06a8189008a025c069417d830205f20e0cb51104e2daa0dac38f03fe06320d9c1031c3106c61008094822b23640d8811516b906c617482eb15c106be115839d032d069e50e807f15d5066612a805b0c3a02b208dc3791eae076c9a140b98172046c11040d582de019c07180d4828711ac0a14097812e0e6c015407b8522246a02ac07b00a9065e03d81b4831b01ec0d9409580f606c2015c0950055025e04b802a8127024c015409b813600aa0c4c483005505660ac802a808301040154043808600aa071c0e300550116022802a80cf019c015417984b2078a088c195022101be48c806e8247065409140b3816601aa07ec949045102ae07e80aa826b1a7c09a417382e60dba028c03d00a1058612c823282bf05cca71415582de130a04ac0670129025e03380968127019c049415384b2057a0a8c1e9246905260e5956e828301dc674413f81be02d209dc09d077a0b52097c1771c3609fc70640bf872a079a03ac13b02ba03b406f807900ee01ac019843f0b820904072863f12d216fc0ca852505a25ab410e803f053a11dc27e80750b4e03fc097850b04320aac06e867f017d04ee0ae80ed01be01e407293c70e521f3401f824909ea0aec1504137976a032c2eb412da6b2141c7ab411d856e0b6c0c88222800305bc00040fb81f601aa076c07905b201e4051920501d9046e0cb821a81db01e405180ed08ee02b4b0d940d014903eeaca82c3035d03de03581fd04c206642be816081230a8403482c10db602443f89489049903b603c829d007e13fc23b826d02de016ca71816d0532189a052c06b043a0744124968901c901e60528079226e046a055c01d01f60b3a052c0e5014a08740e080ab03a207040ae806b278e1cb439196010472065405280f7054101e6076807902360704055c1d102ba01ac9e3872d0e460c14b00846b032a4cc4ac184d3028e08e42b993c70e5a1edc035846b2bae02aa08dc0a500f601ac21f811a80f301ac052807b087e01e408dc1c30436088c235811a82234f1c39791210e52027c203955080f3074403c823902ba01ac07693c70e5a1c8cb0081c080f301ac0768079038211ac10a87210e5607449e3815c81f317145354079838203b403d80f900f206540ae4079822201e42e0822d054a145c131935881f30a8407680a502ba074407bc06b08d6560c26a93650e5a1c8c18283870e5e44843b293310cf615cc394805f00fa174404f8033085e1a5c0a4851704be04b4134870f047a15e43fd864b0e821c4420e81a7039903b606f80e4814b02940e840e1a8da4ad406b40ab80d609a488f824e815305440c740a580d602a40e0846b014902a60e0806b24e20912052c06b25ae1ee48908f5302b901ae01881d880c3068c15c405d822208940c481f080b7171412a404d833e01347244053894a1dc2026c04d0056019c021840301c60794241829306e20b1a026c03120ca3f5c84693c7032a1cbc3b295ff2c66556a025c15b02a60542018c04d0062014c072404781be0a9a018c06102de003423e803100ba011c03b829f031a170c0544047809a014c724804b008e00ac029805b009a4a846f8814b1cce24acae9805f01021c943b28c232bfd017602580470056014c02d804d254200c402e8df10296574c030857304d239247328e6300be09fc0fa936b0e41017602d8061228600c4950847d009a011c01595d30362014c025829f0ad249d42d6912f26b60d74b0982cb050e0b7405681b91bee02ac432403180a6013403582d7254211f400680470056) (ReplayFast.packedGroup 6 0x38c1e9814d02f602c418a8a4b0df22922010c013098212f4071816f0a3e142c20d8020805f3d3486090852d1239a2014c01301c601e406f80310c7209a48408e6525c6427a010c28f00f20084014802f0df60c4c5c1402f944e2e0403f8af880531c1c179870115f9008600984c1097a038c010802910ae1be40d3402996c21be45b140218112286c03f8ae6802f0e640f34013804209ec00980b7033a0084017801704f6004c05b816f027e005406980490492063c08f802907260f8413783b304aa14f432991908053004c010827b027e05bc00a80d3005e02dc12480a080270084017801704f600c400980590052010c010801300d209ec11b8021002e03b4111804b04fa0a0481585a31ecd012e00b802101da3654111804b0a5a023413f893d0352388a046c16f01c203b47348e5d03e218e437581428097381c13f8dfa8053004c0d080b1004209ec11b802f02de0384b6880d702b1004e0348071004209ec11b802f02de02a414a83b10396038406d819b002609dc24c80292466034a014c021002e02a41d8827b00e201a414a81cb046e05bc070802f01b6066c009800d0062033c0b8808d005201540c4809b026a06da009c021002e00bc0b7801f0032034c0d1808d009607fc06b8397012603b41118d9500260a14113824302963792025c021005e005c0ab83930095023604680bf02ae0e3cb2f864d06a902a6010816f0b8a02ac069829b015102ae13d801f295502a6017802104f6016c0b7808d02da05d406d4069804200bc00b827b006205bc11985c500b6052403483b104ee036c00f817501a501a60188021002e08cc017827b00b317142fd867f00b5005e00b802104f600bc0b78059047a0cc40ff80bf0fa5016600b802104f606ec8b5820c802f008413d802f001a05bc11b823d002e01a400a8045040a063c06980ed04ba0cc434f8683015a01640cc85852b76047a034c02104f601a400b81dd047a50140254069802e08f4017950b0661005e0b78017017e05bc010827b24120e340ff4017847a0114102802104f60b340278069072e0e64104801701da08dc017828505de1e5c05d80ad0bce1e84b68406982de07fa02cd19100970cc4017c04b004209ec0178059059a386202cc00d004209ec038802f03ba01a411b804b059a0164054406986d60db41ad827480b301640b7802104f608dc01794c510760a3437386890d1a0834056822080b3008413d82372292108c01782cd02de20ec02c81a10162267403480bf07a252dcb13820c80b300bc41d816f2b7a569c05f918f2a161dca025c0210da605bc02580ed0502040c02c80ab002621740d185250a4e14b4069801d00b605f47cc40ab8042012c076810308460a0413d802f059a08dc0ee80ab017207b4058894b296e28b431c83c10bda279205cd4c51132187a055c04b01da01649b287310f12008413d82370206108c01782cd107601a4a5b920b01fa1b9c15886390d121a348f982fa80b3008402580ed0206108c140802f03ca00c402c9071051652dc1e7806987960f044ce40598042012c076810305021b4c42e85250a4e00c402d90788097008413d802f059a1b4c018816f00ce034c0d1804b00d601640348195265e1d848fa882d199200340c04069800608dc839404b805e012c001800d0312060412690eb19f5012e0178021001a012c081825b0301012e0b7806701a6068c01786d3032a004c6708195001a44842a684db0086083c0c04013832a004a017c02104f605bc11b802f027e02dc01e83f3002a0f5c197828d240a14f40c781990e0900be01780ed01561924010402f805e05bc033829b01a6062406a821d02a900be010827b046e02ac021816f0312085c03380d303460304068804b01aa1b4c006802f023a01a40d682310506025c1d8824b0032508a034c069048100be0178245017201a2068c02104fa040c5cc801380264d92060c021006201ac02c823301a2108c02d80c1133902ae10d8e53004209ec11b8e65004209ec11b80a9015618e411e80952ba603a60a78e5a815705bc03380d30346062402180d5004209ec11b80a90da60034055812f179a378c2e28097283e0064a558f58815705bc03380d30346010c05581931bde1c2c18e82c0815705bc03380d3034601a472d40a98da605bc076818502ee0894033804301a604740d180690315012e0018228804f4c3408040218476009c11e8021009617c4130404b821a0086013823d0042010c076823b02de02fc06b83d505560862013c0e90042010c076823b001a05bc01383d30552030c11a80bf077a0f5406b82972686044c025811b2836574c3488284809708f48b796d0804f03a40548021047605bc08683df049a012c05580268097010c076800d006200540278207031e0254ae989bd009625fc4dd8993038e1f62086c0a90a360282074c23b22d60f341ed80a182de028419840a981520a5c11d40a98152147c010816f008603b405480d7047a02ac11d80e90a2604340928127002a013c06983df2ce601c412e811f03190436010804301da08ec1ed825d021a06d2074c02102de010c07680a901ae18cc0dd80e908463864289916b004205bc055804301da04940938183002a013cb35818f0e620ac43c48616815305bc0508021047600340b781bf07aa1dcc1ef83db0be202ac126831b0252)))) (q (q (ReplayFast.packedGroup 6 0x4c0c180df002e096431f831b02c6587461140298026037c00b8259002200a431f804b06361a3401b81508053004c06f800d002e004402a832f009205441d88267078a1a84014405580da005a025c259002218fc4784037876200a2017c1db163e2d143848b408053060c058961d02c5005e00980e3005201a402a8037002200a40178033002600c4035804b00ea01bc21182fd0f0a1cac00b802f0066015403580130052004401b804b00ea01bc21182fd0f0a1cac03f814f01be396a03fc01301be00c47329465278e41ca037c06f0dd63fca03acafb0be22b72037c01301be38640188fdf1f5e3f2400d912d1faa0ac41d1404b8026037c0d9806b00aa00a401780330026037c02580e900221b4c009827d00de1bac2608afa80df407c42e852500b5012e00886d300ea108c13d802f0066004c02580df001a00c400886d31cae390c7138e5f02d637d41598e09129606a40e687e527b501ae02a80370052004401780330026037c369863900de01ac732807584fa40b408c902480df18e47f9406b802618e406f803100221b4c211806b00de390c839812320f501be31980110dca01bc5678add0dfa561c56c406f80220f542f9825315ca144c2208ae280d72b841ea8ad080ab00a4ae98068806f12f40094029802612f405680490062004401780330026012c06f800d02de00a414f828f02e616b4a00835d06d2030c0a282ad0a061434478868d2ce60154611822f02e21e040494029815a00c40088ea70026037c36980790052574c57a8aef006e023c073404b80261a7c03b823500f2574c01484c110910126328801080674614008402f812a020a010c01301be020c00886d300423f6c726885d0a4e4262010c013097a037c018808300423864721842308d62d744ba8b62804300c404180110da6006c7e7885d0a4e41ea00dc0af2c01005eb359465030604dc1e74011802208d40618017072a0ad40ec808300920632008c01b0026037c0178e630042004c0718011002d0086017801b0026038c01980790142108c010804b01be038c01880bc805f004c071803300f20284211812b005d008600d801301c600cc03c80a10846037c018808d1cd218e4044401b8026038c01980790142108c0178017047202449e382e10e621cb43c487230042580400d806f1e62428c31c82fd05f609ec5c782b12416569c206950b00d501be00980e302de005c03a806e8037008400980e30066028401780170472004400980e3278e1cb439180790036068c04882b900ae229c8ed40218026038c00b8021014200cc03c8239012200c483f8075802e542c1ce869f005e004c07180a1278e1cc43c4803300f2006c0d18239084600340b7807f0bfa09ec15582f5031a0ac403a406f80de01aa008c01103621b12050c0311f9600bc00980e301be386401980790206478c39487cd0e621e2404f800d02de005c11c82c91faa0c0c050806b073a06bc0a98fdb0c7205a416082f71fb2068c15881490559028600980e3002e05bc037402f8026038c019807901be00c400b8239005e38640818fd305923f1a019c01301c605bc00b8073006601ac20d82d3057d00ce0d7829c805f004c25e801301c601e4211802f00fe012c06f803116ba070c31c90b5006609ec1398d9480ff1304009404b8026130400980e3002e012ca8585fd05560252025c013097a02245b0870316bd00be018801301c601e400b823901be01fc048804b02de025401782bf00d60e74100914681230a0416f407f839e38ea03ac369055901be15f802f86d20d6c0cb4017805e005c010c06b02de0082035c013098206e2017c013098203e4017406980ea0742017c069005e0ae400f813a80bb4f1c39687b701e200b426a92e3022204f2017c01301be105c0348083002e579c017806b00f2057414382b100ba060c037807f030a08a410f9689040501fe035842f0122028403f824e814305740c581df04250246035822504ae091c9b2881d030d01be00b80692bce00bc041815d002601e4143805d03060ac403580df2b7a066c07b806f0356095c2be813280df01ac217806f00fe062c47281ac80ff1b6c2db86eb094a061c2938977102901be0ae81f9049606a4048405d8026037c037811d2b160172017d5e70026037c018801700fe18ec31c90c11fee421473490b50b4606540178fa3033601ba03fc0ad0106005caf380c52ba6579c00982b50186076411a84bd01ea01fc07583970091020e071801280d3004c06580d50026130400b80690106031416e8397071a101400980cb03460ad406f81bd0142094404986391cca42c400d8ff28143004c06f80930c76398c857801b1fe1024e03c80a501fe59ca046ce4108d6392a00dc1950035020e03480170026020c03f84bd01e9020e03482dd072e004c06580eb01060ba403c815d0026037c03582dd072e10140d182b5037a03fc06e811d01de05fc0c596bb0449020e50a8a170dee2862034c013019a104a024c1dd052209d2010c22b0835005e00980e302de12f4260916b0a26147c285822d051e008420d80790732005c16e81e10802561c06c8683003e4d1c13895d300910166169924c8067423c8388e551fc6017ca0e803328aa519497182c926221ca4396823f0cf61efc39185a108b6020c22e849f0fbd012e847846b20e1012600e801301be) (ReplayFast.packedGroup 6 0x3cca019c011028100b60088e28804f0044789401f8022321a00ec16f01a5006e00890c68017000404a95d313750026a32872d0f6e1c8c016846b060a0b2494a81eb26210006008801d002600bc0cf80010012013c1a6800b00ee0a7401f84fd025a42fc01c802d0036029c2688fa509a6026200dc00d02de006c372802680370aac362807a801700740cf8025002200740098009069a0a840178031005a00149e2872d0e461edc007800b2105003e00890a0801700b400d813d060a07ac94a4009802200c48418269002200e400e802f0026000400382a125c64282003c011033e003403b829d000e39ac036805b05320acc15795d10b59001e00890bf007e13d4150802f006200140039013210e09f4004806d21110026008802d278a1ca43e6819529c23e040cd8120800f00bc002802d278a1ca41348011085e42fc01f84f5054200bc1218007001201b4863400980224322003c7cd0a4e027ca9e84a5020a154a002c011216500060088009217e00fc009801d005e00e4000800700820a848d687310ede0a0401885d10832042485982690b2a0254b188123032a290456a8a59000a2a141e3850b14562d62004c0110026007401780390002001c02082a1235a1cc43b78281006241ac849901d009a15f49ea8147038a00141ff84d3067e59cc7c5400780220a8401782c52b4e01ec2b9829d0012429a000c01100020a8400e802f007246b439791210e5a1c8c39490df005a00c402f846b000e404c00595e90101002e008801d00260d34027803120ea051c0e28f571f0250ec8fe93c0800f0044009803900620074017800108d641d40ca8cd5086200b415091ad0e52027c02f83330e5e4484396872321be1cc43b782810832107c084824303ea071400f8007001e074c0ea943b01923e043d2819b281a0ec4a9c91b9285e032c4cd4007805a004c08781f703e619f42bb8448800300440008633054200740178039235a1cb439187310f120a0400382e7098207ea003c0110c660a8401791ad0e621e2414082f7047256f4020400180220a8400e802f007246b43968723050200b4009816f082e00ec0218037010a021c02b8007038e000406c90bf0826526c01982eb001500ce017810916422a341ec819b00660a747c3400b80222d3457f8a67169e18dc1e38851169100060088013003a00bc150803b008600dc01c91ad0e5a1c8c04381c5038e051c398878905020ac417b8637001609ac00090a080170044009816f082e032c0058a2f01e60f1c5618851157d00de01d8043003a00bc020834d006d010e00884772141010600895d3054100ee00882a1003a00bc01c91ad0e5200b404f8031002610c402f833325e200ec85f9013204e32a402e403b802200740178039054246b439687232bd2085201bc01105420bcc11c8417006e045201cc011003a067c73340378022004c00e810913da2d4c0658a2b15822dfc0e2851f120900ce08a8b53035e2dfc008832103ca0252017c0e30085007e36c8310803b007c00e8029802e009200ec011003e007421782a1005237dc79e80df052e00d401e90bf1e263d3c153852704fe15f47a8885f00a500a600880130542007c0a5816f004a037c14b8035016a48140388015059e0d7c09c818d13020bb4b2340258022399a00fc011003e42fa011c0111e950086008800d187a060200fc011003a004c1508021004642dc79e8cfd1a02064400f90b9000616dc0a5941d004a424a00fc0111e7a06440f482c5003e0352011c0112d123d2a010c011003a00e415080130ba201f40119689285a149c1878c3b0e521cbc2b284d9224201b40108f510d6e16ec08388412b71008e008801d002600c4011820b2171008e0088f3d238a1ca486f937d1f2a064400194c5003d0086008809f085e3d4ca9e8f50803f004415093650e5a1d1c3918f3d204e052c01d885b0882556a00ec031016500660089082802f038c020921e80273fd4008c0170522006400b801100261a3400f4013803a004c0088019002e20ec1468023058a00cc25e95a701be038c018820d04720124260802f005201e40458021084606ca010c01301c601e400e8019002e07940e0816700420842014c2c5219e0a7a011c019002e0044344801f90761b9a00ec0190092004400b83d107aa05bc018801d15424fe410682e301b10076009801107820f5400b80cb2415006600b80110f5e006400b82ab0022016c00e8a510f4600442f685250066004c07180690da600bc028810310ba108c85881672151007602d8499002e0aac00984c10bed006600b82ab00221b94371863f12d216fc0bc9112802f006400b80130982099a00cc0170032007c0f4801c803f020c0348022803b006400b80830022025400f801d07aa0f040a8401f802e00441f68059003e058a011c01301be004436980fb04d2093c0e880e5050649ea00ec78107be0f2c0a840198062005c008818300520f6c1e48037003225a42df801d09920c6401180590a2a044a011c1830026037c12880cb2a7245ba00ec037002e00644b49453005200442df83c907b6004c06f801d004609440b081ef1846060c0068064804701644b4401d8306037c00e8015018e05ec1a14019806e004401483c907b6060c00980df001a005c197804902c6099c011801f00321a8402c8129021500de008802907b6)) (q (ReplayFast.packedGroup 4 0x3e005800100b201e2005c009000201e4003800b005a086c94b803a80170024000807901be0a5c902813f002a01a415a800a8013000400880190012003c00281d7004500261a6800100f2001c0088281001e002400c4011806a0092000c0650026000400387610e5646b42e8802508ee037c1538010800300040038281004a037c90280a28003006c0008477000e17440128011815a04c2000c001000a0044003401b80020014003801b002346b40ca87310f12012c158805b050d000600280070c6e00040c181950326004400dc0470049004673294f71e91000600381e300e601840004007803200f40128065007a006c003845308d64b8c009804d006209a4008857300d5001e0038004806744a40244007801e004c03680650d7e1cbc3b281952d1203c42698001034606a414380430066008c0278007007e13fc039860906f2017c0af405b8346000202cc00500b2016c009805d00d900f601e801a802300440fe400d801a025a018c0110062018a036c011217d01ae00681a480d305bc167406580220a8202fc00d28c5000600081cc80b7004469140598022349a02bc011217101560088f0280a700040e440518022429a027c0111f4100660188018809b0044694404b80020be2024c00105e900ee0088e4e8073004480e40378022) (q (ReplayFast.packedGroup 3 0x3c0008007002207a4001801900ca011400281950d7e1cb439787b70eca014c0a3802102ca00aa002c00700120004002801103d2000c00c8065003e040c02a830b001900460008028801700240f48011002e009400380010006019413e8013028e026c11c800b00ca00cc00a40038002000c02b401380ca09f4009800f002a06548bc40178002005a00ad465003100460008188801f068c002400b85620022002c005000e0072004c00101a9001e00080e2800b019c000c019000201e4003800b235a1cb43db87310ede203c1408009000a003c01c80410afa436452c935d2b02074c0a38051006e027416a83c7022d) (ReplayFast.packedGroup 0 0x1005e0024008800b03d2000c00c8005004e5a2403640058012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33351 : (runProg 6 (evenMask 217) (s33351,get4 s33351 0) p33351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h85 h94 h102 h104 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u104 Z2466 104) 108) 112)
  have u110 := (R u112 (R u108 (R u104 Z2472 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2478 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2479 104) 108) 112)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33351 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,(R Z7507 u111 111),(R u1 Z3 1)⟩,⟨Z922,(R Z4892 u8 8),Z922,Z922⟩,⟨(R u91 Z1580 91),Z6162,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2808,(R Z6926 u110 110),Z2808,Z2808⟩⟩,⟨⟨(R Z162 u8 8),Z4068,(R (R Z7764 u52 52) u116 116),(R Z162 u8 8)⟩,⟨Z1111,Z5135,Z1111,Z1111⟩,⟨(R u108 Z1859 108),(R Z6342 u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2973 121),Z7051,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4436,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1230,Z5425,Z1230,Z1230⟩,⟨(R Z2222 u111 111),(R (R Z6671 u110 110) u128 128),(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨Z3273,(R Z7200 u80 80),Z3273,Z3273⟩⟩,⟨⟨(R Z670 u69 69),(R Z4736 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1399 27),Z5784,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2565 u52 52),(R Z6783 u80 80),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3540,(R Z7361 u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R (R (R Z7553 u52 52) u110 110) u116 116),(R u65 Z27 65)⟩,⟨(R u27 Z954 27),Z5017,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1625,Z6199,Z1625,Z1625⟩,⟨Z2839,(R Z6953 u110 110),Z2839,Z2839⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4176,(R (R (R Z7793 u52 52) u116 116) u128 128),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1134,Z5189,Z1134,Z1134⟩,⟨(R u37 Z1970 37),Z6390,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7085,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z506,Z4524,Z506,Z506⟩,⟨Z1247,Z5469,Z1247,Z1247⟩,⟨(R u108 Z2269 108),(R (R Z6696 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3352,(R Z7251 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z4759 u8 8),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1447,Z5981,Z1447,Z1447⟩,⟨(R Z2616 u52 52),(R Z6824 u111 111),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3579,(R (R (R Z7394 u52 52) u116 116) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,Z7650,(R u65 Z62 65)⟩,⟨Z1000,Z5082,Z1000,Z1000⟩,⟨Z1726,Z6237,Z1726,Z1726⟩,⟨Z2889,Z6998,Z2889,Z2889⟩⟩,⟨⟨(R Z323 u8 8),Z4264,(R Z7846 u111 111),(R Z323 u8 8)⟩,⟨(R u85 Z1175 85),Z5273,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 (R u104 Z2057 104) 112),(R Z6547 u110 110),(R u112 (R u104 Z2057 104) 112),(R u112 (R u104 Z2057 104) 112)⟩,⟨(R u121 Z3132 121),(R Z7139 u110 110),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4588,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1329 u30 30),Z5505,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2336,Z6728,Z2336,Z2336⟩,⟨Z3401,(R Z7284 u111 111),Z3401,Z3401⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4797 u8 8),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u94 Z1530 94),(R Z6028 u128 128),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u101 Z2732 101),(R (R Z6869 u110 110) u111 111),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3645,(R Z7431 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3991 u8 8),(R Z7735 u110 110),(R u1 Z99 1)⟩,⟨(R Z1038 u116 116),Z5101,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1812,(R Z6313 u80 80),Z1812,Z1812⟩,⟨(R u121 Z2941 121),(R (R Z7030 u111 111) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z385,Z4360,Z385,Z385⟩,⟨Z1202,Z5363,Z1202,Z1202⟩,⟨(R Z2138 u44 44),(R (R Z6585 u52 52) u116 116),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R Z3183 u30 30),Z7176,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z618,Z4688,Z618,Z618⟩,⟨(R u91 Z1382 91),Z5715,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u57 Z2493 57),Z6754,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3470,(R Z7314 u110 110),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z872 65),(R Z4849 u8 8),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u94 Z1548 94),(R (R Z6088 u52 52) u116 116),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R Z2777 u38 38),Z6901,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3719,(R (R (R (R Z7475 u52 52) u80 80) u110 110) u116 116),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3811,Z7522,(R u1 Z10 1)⟩,⟨Z929,(R Z4901 u8 8),Z929,Z929⟩,⟨(R u91 Z1590 91),Z6169,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2815,Z6930,Z2815,Z2815⟩⟩,⟨⟨(R Z167 u8 8),Z4088,(R Z7768 u128 128),(R Z167 u8 8)⟩,⟨(R u85 Z1122 85),Z5142,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1881 37),Z6353,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2977 121),Z7058,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z459,Z4464,Z459,Z459⟩,⟨Z1234,Z5442,Z1234,Z1234⟩,⟨(R u112 (R u108 Z2254 108) 112),(R (R (R Z6676 u52 52) u111 111) u116 116),(R u112 (R u108 Z2254 108) 112),(R u112 (R u108 Z2254 108) 112)⟩,⟨Z3282,Z7206,Z3282,Z3282⟩⟩,⟨⟨Z675,(R Z4747 u8 8),Z675,Z675⟩,⟨(R u27 Z1403 27),Z5788,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2584,(R (R (R Z6789 u52 52) u80 80) u116 116),Z2584,Z2584⟩,⟨Z3550,Z7367,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3839,(R (R (R Z7557 u52 52) u111 111) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z970 91),Z5053,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u94 Z1643 94),(R Z6214 u111 111),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2850,(R Z6958 u128 128),Z2850,Z2850⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4184,(R (R (R (R Z7833 u52 52) u110 110) u111 111) u116 116),(R (R Z270 u8 8) u38 38)⟩,⟨(R u94 Z1138 94),Z5193,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u37 Z1974 37),(R Z6399 u128 128),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7092,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z510,Z4544,Z510,Z510⟩,⟨Z1252,Z5479,Z1252,Z1252⟩,⟨(R u37 Z2281 37),(R (R (R Z6700 u52 52) u116 116) u128 128),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3372,Z7255,Z3372,Z3372⟩⟩,⟨⟨Z728,(R Z4766 u8 8),Z728,Z728⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z6007 u110 110),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2639,Z6839,Z2639,Z2639⟩,⟨Z3594,(R Z7401 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,Z7658,(R u65 Z66 65)⟩,⟨(R Z1012 u52 52),Z5086,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1754,(R Z6272 u110 110),Z1754,Z1754⟩,⟨(R u57 Z2926 57),(R (R Z7005 u52 52) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z332,Z4292,(R (R (R Z7851 u52 52) u116 116) u128 128),Z332⟩,⟨Z1180,Z5308,Z1180,Z1180⟩,⟨(R u121 Z2096 121),(R Z6552 u111 111),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z3142 121),(R Z7144 u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z570,Z4608,Z570,Z570⟩,⟨(R u94 Z1345 94),Z5522,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R (R Z2353 u38 38) u48 48),Z6736,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨Z3417,(R (R Z7288 u52 52) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z798 u8 8),(R Z4803 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u94 Z1535 94),Z6040,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u101 Z2740 101),(R (R Z6873 u110 110) u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3661,(R (R Z7448 u80 80) u111 111),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4012 u8 8),Z7739,(R u65 Z116 65)⟩,⟨(R u85 Z1069 85),Z5106,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1818,(R (R Z6327 u80 80) u110 110),Z1818,Z1818⟩,⟨(R u121 Z2945 121),Z7034,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u104 Z392 104),Z4380,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1208,Z5370,Z1208,Z1208⟩,⟨(R u108 Z2145 108),(R Z6600 u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3211,(R Z7183 u111 111),Z3211,Z3211⟩⟩,⟨⟨Z640,Z4704,Z640,Z640⟩,⟨(R u91 Z1387 91),Z5724,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2516 121),(R (R Z6760 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3483,(R Z7319 u128 128),Z3483,Z3483⟩⟩,⟨⟨Z894,(R Z4857 u8 8),Z894,Z894⟩,⟨(R u94 Z1552 94),(R Z6098 u128 128),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2784,Z6907,Z2784,Z2784⟩,⟨Z3746,(R (R (R (R Z7479 u52 52) u80 80) u111 111) u116 116),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3817,Z7528,(R u1 Z16 1)⟩,⟨Z933,Z4948,Z933,Z933⟩,⟨(R u91 Z1597 91),Z6178,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2824,(R Z6936 u80 80),Z2824,Z2824⟩⟩,⟨⟨Z184,Z4116,(R Z7785 u110 110),Z184⟩,⟨(R u94 (R u85 Z1126 85) 94),Z5162,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u101 Z1895 101),(R Z6378 u110 110),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2981 121),(R Z7068 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z478,Z4480,Z478,Z478⟩,⟨Z1238,Z5451,Z1238,Z1238⟩,⟨(R u112 (R u108 Z2260 108) 112),(R (R Z6686 u111 111) u128 128),(R u112 (R u108 Z2260 108) 112),(R u112 (R u108 Z2260 108) 112)⟩,⟨Z3319,Z7213,Z3319,Z3319⟩⟩,⟨⟨Z682,(R Z4751 u8 8),Z682,Z682⟩,⟨(R u91 Z1423 91),Z5869,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2588 u116 116),(R Z6800 u110 110),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3566,(R Z7385 u110 110),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R (R Z7561 u52 52) u116 116),(R u1 Z38 1)⟩,⟨(R u91 Z979 91),Z5067,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6222,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2858,(R Z6977 u111 111),Z2858,Z2858⟩⟩,⟨⟨(R Z294 u69 69),Z4212,(R (R (R Z7838 u52 52) u110 110) u116 116),(R Z294 u69 69)⟩,⟨Z1148,Z5213,Z1148,Z1148⟩,⟨(R u101 Z1996 101),(R Z6476 u111 111),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z3100 u116 116) u128 128),Z7109,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u27 Z522 27),Z4560,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5494,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2290 37),(R Z6716 u80 80),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3378,Z7262,Z3378,Z3378⟩⟩,⟨⟨Z739,(R Z4770 u8 8),Z739,Z739⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z6011 u111 111),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R Z2645 u116 116),Z6845,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3620,(R (R (R Z7407 u52 52) u80 80) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R Z7676 u110 110),(R u65 Z70 65)⟩,⟨Z1018,Z5090,Z1018,Z1018⟩,⟨Z1762,Z6288,Z1762,Z1762⟩,⟨(R u121 Z2932 121),(R (R Z7022 u110 110) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z347 u69 69),Z4308,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1187 85),Z5317,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2112,Z6560,Z2112,Z2112⟩,⟨Z3155,(R (R Z7166 u111 111) u128 128),Z3155,Z3155⟩⟩,⟨⟨Z593,Z4628,Z593,Z593⟩,⟨(R u94 Z1352 94),Z5604,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2401,(R (R Z6744 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3434,(R Z7292 u128 128),Z3434,Z3434⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R Z4808 u8 8),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R u94 Z1539 94),Z6056,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2753,(R (R Z6877 u111 111) u128 128),Z2753,Z2753⟩,⟨Z3668,(R (R Z7452 u80 80) u128 128),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4032 u8 8),(R Z7756 u110 110),(R u65 Z126 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5112,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u104 Z1845 104),(R (R Z6331 u80 80) u111 111),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2949 57),(R Z7038 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z406,Z4404,Z406,Z406⟩,⟨Z1216,Z5381,Z1216,Z1216⟩,⟨(R u108 Z2159 108),(R (R (R Z6659 u52 52) u110 110) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R Z3259 u128 128),(R Z7188 u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z645,Z4720,Z645,Z645⟩,⟨(R u91 Z1391 91),Z5750,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2537,Z6767,Z2537,Z2537⟩,⟨Z3505,(R Z7338 u111 111),Z3505,Z3505⟩⟩,⟨⟨Z901,(R Z4866 u8 8),Z901,Z901⟩,⟨(R u27 Z1559 27),(R Z6112 u80 80),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2794,(R (R Z6913 u52 52) u116 116),Z2794,Z2794⟩,⟨Z3752,(R (R (R Z7483 u52 52) u80 80) u116 116),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R (R Z7535 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R u27 Z938 27),Z4978,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1614,Z6193,Z1614,Z1614⟩,⟨Z2831,(R (R (R Z6942 u52 52) u80 80) u116 116),Z2831,Z2831⟩⟩,⟨⟨Z191,Z4140,(R Z7789 u111 111),Z191⟩,⟨(R u94 (R u85 Z1130 85) 94),Z5182,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u101 Z1901 101),(R (R Z6385 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7076 u80 80) u110 110),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z485,Z4508,Z485,Z485⟩,⟨Z1243,Z5458,Z1243,Z1243⟩,⟨(R u108 Z2264 108),(R (R Z6691 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3331,(R Z7232 u110 110),Z3331,Z3331⟩⟩,⟨⟨Z702,(R Z4755 u8 8),Z702,Z702⟩,⟨(R u91 Z1427 91),(R (R Z5938 u52 52) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2592,(R Z6805 u128 128),Z2592,Z2592⟩,⟨Z3572,(R Z7389 u111 111),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,Z7643,(R u1 Z42 1)⟩,⟨Z989,Z5074,Z989,Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6230 u128 128),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2868,(R Z6981 u128 128),Z2868,Z2868⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4244,(R (R Z7842 u110 110) u128 128),(R (R Z298 u69 69) u102 102)⟩,⟨Z1158,Z5221,Z1158,Z1158⟩,⟨(R u104 Z2047 104),(R (R Z6480 u52 52) u116 116),(R u104 Z2047 104),(R u104 Z2047 104)⟩,⟨(R u57 Z3111 57),(R (R Z7133 u52 52) u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4580,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5500,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2320 101),Z6722,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3385,(R Z7280 u110 110),Z3385,Z3385⟩⟩,⟨⟨(R Z771 u80 80),(R Z4784 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u85 Z1493 85),(R (R Z6016 u52 52) u116 116),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u37 Z2708 37),(R (R Z6852 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3637,(R Z7425 u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3980 u8 8),(R (R Z7682 u52 52) u116 116),(R u1 Z89 1)⟩,⟨Z1029,Z5096,Z1029,Z1029⟩,⟨Z1787,(R Z6304 u80 80),Z1787,Z1787⟩,⟨(R u121 Z2936 121),(R (R Z7026 u110 110) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z352 u69 69),Z4328,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1193,Z5324,Z1193,Z1193⟩,⟨Z2134,(R Z6577 u110 110),Z2134,Z2134⟩,⟨Z3166,Z7170,Z3166,Z3166⟩⟩,⟨⟨(R u108 Z606 108),Z4648,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1378 91),Z5695,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2406 u48 48),Z6748,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3446,(R (R (R Z7303 u52 52) u80 80) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R Z852 u21 21),(R Z4812 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u94 Z1543 94),(R Z6078 u110 110),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2768,(R Z6882 u128 128),Z2768,Z2768⟩,⟨Z3713,(R Z7458 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z139,(R Z4048 u8 8),(R Z7760 u111 111),Z139⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5123,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u104 Z1851 104),(R (R (R Z6335 u52 52) u80 80) u116 116),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2953 57),Z7044,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z429,Z4416,Z429,Z429⟩,⟨(R Z1225 u8 8),Z5413,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2193 u44 44),(R Z6666 u110 110),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3266,(R (R Z7196 u80 80) u110 110),Z3266,Z3266⟩⟩,⟨⟨Z660,Z4731,Z660,Z660⟩,⟨(R u27 Z1395 27),Z5767,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2551,(R (R Z6775 u52 52) u116 116),Z2551,Z2551⟩,⟨Z3512,(R Z7357 u111 111),Z3512,Z3512⟩⟩,⟨⟨Z907,(R Z4874 u8 8),Z907,Z907⟩,⟨(R u27 Z1566 27),(R (R Z6154 u52 52) u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2803 u102 102),(R Z6917 u80 80),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3763,(R (R Z7487 u80 80) u128 128),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R (R Z7508 u52 52) u116 116),(R u1 Z5 1)⟩,⟨Z924,(R Z4898 u8 8),Z924,Z924⟩,⟨(R u91 Z1584 91),(R Z6166 u128 128),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2810,(R Z6927 u111 111),Z2810,Z2810⟩⟩,⟨⟨(R Z163 u8 8),Z4072,(R (R (R Z7765 u52 52) u116 116) u128 128),(R Z163 u8 8)⟩,⟨Z1114,Z5136,Z1114,Z1114⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z6344 u80 80),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u121 Z2974 121),(R Z7052 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4448,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1231,Z5428,Z1231,Z1231⟩,⟨(R u112 (R u108 Z2250 108) 112),(R (R Z6672 u110 110) u128 128),(R u112 (R u108 Z2250 108) 112),(R u112 (R u108 Z2250 108) 112)⟩,⟨Z3275,(R (R Z7201 u80 80) u128 128),Z3275,Z3275⟩⟩,⟨⟨Z671,(R Z4738 u8 8),Z671,Z671⟩,⟨(R u27 Z1400 27),Z5785,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2573,(R Z6784 u80 80),Z2573,Z2573⟩,⟨Z3545,(R Z7364 u110 110),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R Z7554 u110 110),(R u65 Z31 65)⟩,⟨Z959,Z5020,Z959,Z959⟩,⟨Z1626,(R Z6209 u110 110),Z1626,Z1626⟩,⟨Z2840,(R Z6954 u111 111),Z2840,Z2840⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4177,Z7794,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u94 Z1135 94),Z5190,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z1971 37),Z6391,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7089 u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z507,Z4532,Z507,Z507⟩,⟨Z1248,Z5471,Z1248,Z1248⟩,⟨(R u108 Z2273 108),(R (R (R Z6697 u52 52) u116 116) u128 128),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3353,(R Z7252 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z724,(R Z4762 u8 8),Z724,Z724⟩,⟨Z1463,Z5995,Z1463,Z1463⟩,⟨(R Z2618 u52 52),(R (R Z6825 u52 52) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3589,Z7395,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R Z7654 u110 110),(R u65 Z63 65)⟩,⟨Z1001,Z5083,Z1001,Z1001⟩,⟨(R Z1734 u38 38),Z6245,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u104 Z2895 104),Z6999,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R Z324 u8 8),Z4272,(R (R Z7847 u111 111) u128 128),(R Z324 u8 8)⟩,⟨(R u85 Z1176 85),Z5276,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u104 (R Z2060 u102 102) 104),(R Z6549 u111 111),(R u104 (R Z2060 u102 102) 104),(R u104 (R Z2060 u102 102) 104)⟩,⟨(R u121 Z3136 121),(R (R Z7141 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4592,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1330 u30 30),Z5506,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2348,Z6729,Z2348,Z2348⟩,⟨Z3410,(R Z7285 u111 111),Z3410,Z3410⟩⟩,⟨⟨Z778,(R Z4798 u8 8),Z778,Z778⟩,⟨(R u94 Z1532 94),Z6030,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u101 Z2734 101),(R (R (R Z6870 u52 52) u110 110) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3652,(R Z7432 u80 80),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3992 u8 8),(R Z7736 u111 111),(R u1 Z100 1)⟩,⟨(R Z1039 u116 116),Z5103,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1813,(R Z6316 u80 80),Z1813,Z1813⟩,⟨(R u121 Z2942 121),(R (R Z7031 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u104 Z386 104),Z4364,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1203,Z5364,Z1203,Z1203⟩,⟨(R Z2140 u44 44),(R (R Z6586 u52 52) u116 116),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u94 Z3193 94),Z7178,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z621,Z4692,Z621,Z621⟩,⟨(R u91 Z1383 91),Z5716,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u57 Z2497 57),Z6755,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3471,(R Z7315 u111 111),Z3471,Z3471⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4853 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u94 Z1549 94),Z6092,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R Z2778 u38 38),(R Z6902 u80 80),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3742,(R (R Z7476 u80 80) u110 110),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3813,(R Z7525 u110 110),(R u1 Z11 1)⟩,⟨Z930,(R Z4902 u8 8),Z930,Z930⟩,⟨(R u91 Z1591 91),(R Z6173 u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2816,(R Z6931 u128 128),Z2816,Z2816⟩⟩,⟨⟨Z176,Z4100,(R (R Z7782 u110 110) u111 111),Z176⟩,⟨(R u94 (R u85 Z1123 85) 94),Z5144,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u37 Z1885 37),Z6362,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2978 121),(R Z7063 u111 111),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z471,Z4468,Z471,Z471⟩,⟨Z1235,Z5445,Z1235,Z1235⟩,⟨(R u112 (R u108 Z2255 108) 112),(R Z6678 u111 111),(R u112 (R u108 Z2255 108) 112),(R u112 (R u108 Z2255 108) 112)⟩,⟨(R Z3288 u48 48),(R Z7209 u110 110),(R Z3288 u48 48),(R Z3288 u48 48)⟩⟩,⟨⟨Z676,(R Z4748 u8 8),Z676,Z676⟩,⟨(R u27 Z1404 27),Z5812,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2585,(R Z6790 u80 80),Z2585,Z2585⟩,⟨Z3551,(R Z7369 u128 128),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z35,Z3840,(R Z7558 u111 111),Z35⟩,⟨(R u91 Z971 91),Z5058,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z6217 u52 52) u116 116),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2853,Z6972,Z2853,Z2853⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4188,(R (R Z7834 u110 110) u111 111),(R (R Z271 u8 8) u38 38)⟩,⟨(R u94 Z1139 94),Z5204,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z6469 u110 110),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R Z3074 u52 52),Z7093,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z511,Z4548,Z511,Z511⟩,⟨Z1253,Z5480,Z1253,Z1253⟩,⟨(R u37 Z2284 37),Z6702,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3373,(R Z7256 u128 128),Z3373,Z3373⟩⟩,⟨⟨Z729,(R Z4767 u8 8),Z729,Z729⟩,⟨(R u94 (R u85 Z1475 85) 94),(R Z6008 u110 110),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R Z2641 u116 116),(R Z6842 u110 110),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3596,(R Z7402 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R (R Z7673 u110 110) u111 111),(R u65 Z67 65)⟩,⟨(R Z1013 u52 52),Z5087,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1759 u102 102),(R Z6273 u111 111),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2929 57),Z7006,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z334,Z4296,Z334,Z334⟩,⟨Z1181,Z5312,Z1181,Z1181⟩,⟨(R u121 Z2102 121),(R (R Z6554 u52 52) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z3143 121),(R (R (R Z7159 u52 52) u110 110) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z576,Z4612,Z576,Z576⟩,⟨Z1347,Z5532,Z1347,Z1347⟩,⟨(R Z2354 u38 38),Z6738,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3420,(R (R (R Z7289 u52 52) u116 116) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z4804 u8 8),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u94 Z1536 94),(R Z6042 u80 80),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R (R Z6874 u52 52) u111 111) u116 116),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3663,(R (R (R Z7449 u52 52) u80 80) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4016 u8 8),(R Z7740 u128 128),(R u65 Z117 65)⟩,⟨(R u85 Z1070 85),Z5107,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1822,(R (R Z6328 u80 80) u110 110),Z1822,Z1822⟩,⟨Z2946,(R Z7035 u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u104 Z395 104),Z4384,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1210,Z5371,Z1210,Z1210⟩,⟨(R u108 Z2147 108),(R (R Z6654 u110 110) u111 111),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z3219,(R (R Z7184 u52 52) u116 116),Z3219,Z3219⟩⟩,⟨⟨Z642,Z4708,Z642,Z642⟩,⟨(R u91 Z1388 91),Z5747,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2519 121),Z6761,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3489,Z7333,Z3489,Z3489⟩⟩,⟨⟨Z895,(R Z4858 u8 8),Z895,Z895⟩,⟨Z1553,(R Z6099 u128 128),Z1553,Z1553⟩,⟨Z2786,Z6908,Z2786,Z2786⟩,⟨Z3747,(R (R Z7480 u80 80) u111 111),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R Z7530 u128 128),(R u1 Z18 1)⟩,⟨Z934,Z4956,Z934,Z934⟩,⟨(R u91 Z1598 91),Z6179,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2827,(R Z6937 u80 80),Z2827,Z2827⟩⟩,⟨⟨Z188,Z4120,(R (R Z7786 u110 110) u128 128),Z188⟩,⟨(R u85 Z1127 85),Z5163,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1896 101),(R Z6379 u110 110),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2982 121),(R Z7070 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z480,Z4492,Z480,Z480⟩,⟨Z1240,Z5452,Z1240,Z1240⟩,⟨(R u112 (R u108 Z2261 108) 112),(R (R Z6688 u111 111) u128 128),(R u112 (R u108 Z2261 108) 112),(R u112 (R u108 Z2261 108) 112)⟩,⟨Z3321,(R Z7214 u128 128),Z3321,Z3321⟩⟩,⟨⟨Z684,(R Z4752 u8 8),Z684,Z684⟩,⟨(R u91 Z1424 91),Z5870,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2589 u116 116),(R Z6801 u111 111),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3568,(R Z7386 u110 110),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R (R Z7562 u52 52) u116 116),(R u1 Z39 1)⟩,⟨(R u91 Z980 91),Z5069,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6224,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2859,(R (R Z6978 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z4216,(R (R (R (R Z7839 u52 52) u110 110) u116 116) u128 128),(R (R Z295 u69 69) u102 102)⟩,⟨Z1154,Z5218,Z1154,Z1154⟩,⟨(R u101 Z1997 101),(R (R Z6477 u52 52) u116 116),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z3105,(R (R Z7114 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R u27 Z531 27),Z4568,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5496,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2291 37),Z6717,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3380,(R Z7264 u128 128),Z3380,Z3380⟩⟩,⟨⟨Z742,(R Z4773 u8 8),Z742,Z742⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z6012 u111 111),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2646,(R Z6847 u128 128),Z2646,Z2646⟩,⟨Z3632,(R Z7408 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3887,(R (R (R Z7678 u52 52) u111 111) u116 116),(R u65 Z71 65)⟩,⟨Z1021,Z5092,Z1021,Z1021⟩,⟨Z1765,(R Z6292 u128 128),Z1765,Z1765⟩,⟨(R u121 Z2933 121),(R (R (R Z7023 u52 52) u110 110) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z348 u69 69),Z4312,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1188 85),Z5318,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2117,Z6562,Z2117,Z2117⟩,⟨Z3158,(R (R Z7167 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u108 Z595 108),Z4636,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1353,Z5613,Z1353,Z1353⟩,⟨(R Z2403 u48 48),Z6745,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3441,(R Z7293 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z830,(R Z4809 u8 8),Z830,Z830⟩,⟨(R u94 Z1540 94),Z6062,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2758,(R (R Z6878 u52 52) u116 116),Z2758,Z2758⟩,⟨Z3670,(R (R Z7455 u80 80) u110 110),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4036 u8 8),(R Z7757 u110 110),(R u65 Z127 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5113,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u108 Z1846 108),(R (R Z6332 u80 80) u111 111),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2950 57),Z7039,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4407,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1219,Z5384,Z1219,Z1219⟩,⟨(R Z2168 u110 110),(R (R (R Z6660 u52 52) u110 110) u116 116),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7190 u80 80),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z647,Z4724,Z647,Z647⟩,⟨(R u91 Z1392 91),Z5751,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2541,Z6769,Z2541,Z2541⟩,⟨Z3508,(R (R Z7339 u52 52) u116 116),Z3508,Z3508⟩⟩,⟨⟨Z904,(R Z4867 u8 8),Z904,Z904⟩,⟨(R u27 Z1560 27),Z6130,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2797,Z6914,Z2797,Z2797⟩,⟨Z3754,(R (R (R Z7484 u52 52) u80 80) u116 116),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,Z7536,(R u65 Z23 65)⟩,⟨(R u27 Z941 27),Z5008,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1615,Z6195,Z1615,Z1615⟩,⟨Z2834,(R Z6943 u80 80),Z2834,Z2834⟩⟩,⟨⟨Z192,Z4144,(R (R Z7790 u111 111) u128 128),Z192⟩,⟨(R u85 Z1131 85),Z5185,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R Z6386 u52 52) u116 116),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7078 u52 52) u80 80) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z488,Z4512,Z488,Z488⟩,⟨Z1244,Z5460,Z1244,Z1244⟩,⟨(R u112 (R u108 Z2266 108) 112),(R (R Z6692 u52 52) u116 116),(R u112 (R u108 Z2266 108) 112),(R u112 (R u108 Z2266 108) 112)⟩,⟨Z3339,(R Z7233 u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u94 Z703 94),(R Z4756 u8 8),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1428 91),Z5954,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2593 u116 116),Z6819,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3574,(R (R Z7391 u111 111) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R Z7646 u110 110),(R u1 Z43 1)⟩,⟨Z990,Z5076,Z990,Z990⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6231 u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2874,(R Z6995 u110 110),Z2874,Z2874⟩⟩,⟨⟨Z300,Z4248,(R (R (R Z7843 u52 52) u111 111) u116 116),Z300⟩,⟨Z1167,Z5231,Z1167,Z1167⟩,⟨(R u112 (R u104 Z2054 104) 112),Z6485,(R u112 (R u104 Z2054 104) 112),(R u112 (R u104 Z2054 104) 112)⟩,⟨(R u57 Z3112 57),Z7134,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4584,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5501,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2322 101),(R Z6725 u110 110),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3386,(R Z7281 u110 110),Z3386,Z3386⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4788 u8 8),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u94 Z1527 94),Z6022,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u37 Z2712 37),Z6853,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3639,(R (R Z7428 u80 80) u110 110),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3984 u8 8),(R (R Z7683 u52 52) u116 116),(R u1 Z90 1)⟩,⟨Z1032,Z5098,Z1032,Z1032⟩,⟨Z1788,(R Z6309 u80 80),Z1788,Z1788⟩,⟨(R u121 Z2938 121),(R (R (R Z7027 u52 52) u111 111) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z380,Z4332,Z380,Z380⟩,⟨Z1194,Z5325,Z1194,Z1194⟩,⟨Z2135,(R Z6579 u110 110),Z2135,Z2135⟩,⟨Z3172,(R Z7171 u128 128),Z3172,Z3172⟩⟩,⟨⟨(R u108 Z607 108),Z4676,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1379 91),Z5696,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2407 u48 48),(R Z6749 u80 80),(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨Z3447,(R Z7304 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z859 65),(R Z4839 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1544 94),(R Z6080 u110 110),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2771,(R Z6883 u128 128),Z2771,Z2771⟩,⟨Z3715,(R Z7459 u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,Z4052,(R Z7761 u111 111),Z141⟩,⟨Z1095,Z5126,Z1095,Z1095⟩,⟨(R u108 Z1853 108),(R (R (R Z6336 u52 52) u80 80) u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2954 57),(R Z7047 u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z434 65),Z4420,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1226 u8 8),Z5414,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2194 u44 44),(R Z6668 u110 110),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3268,(R (R Z7197 u80 80) u111 111),Z3268,Z3268⟩⟩,⟨⟨(R Z665 u69 69),Z4732,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1396 27),Z5778,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2558,(R Z6778 u128 128),Z2558,Z2558⟩,⟨Z3531,(R (R Z7358 u52 52) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z908,(R Z4875 u8 8),Z908,Z908⟩,⟨(R u27 Z1570 27),(R (R Z6155 u52 52) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2804 u102 102),Z6918,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3774,(R (R Z7488 u80 80) u128 128),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,Z7509,(R u1 Z6 1)⟩,⟨Z925,(R Z4899 u8 8),Z925,Z925⟩,⟨(R u91 Z1585 91),(R Z6167 u128 128),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2811,(R (R Z6928 u52 52) u116 116),Z2811,Z2811⟩⟩,⟨⟨(R Z164 u8 8),Z4080,Z7766,(R Z164 u8 8)⟩,⟨(R (R Z1117 u21 21) u30 30),Z5137,(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,⟨(R u37 Z1879 37),(R (R Z6346 u80 80) u128 128),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2975 121),Z7054,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4456,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1232,Z5429,Z1232,Z1232⟩,⟨(R u108 Z2252 108),(R (R (R Z6673 u52 52) u111 111) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3277,Z7203,Z3277,Z3277⟩⟩,⟨⟨Z672,(R Z4740 u8 8),Z672,Z672⟩,⟨(R u27 Z1401 27),Z5786,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2574,(R (R Z6787 u80 80) u110 110),Z2574,Z2574⟩,⟨Z3546,(R Z7365 u111 111),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R Z7555 u110 110),(R u65 Z32 65)⟩,⟨(R u91 Z964 91),Z5051,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1627 u30 30),(R Z6210 u110 110),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2841,(R (R Z6955 u52 52) u116 116),Z2841,Z2841⟩⟩,⟨⟨Z247,Z4179,(R Z7795 u128 128),Z247⟩,⟨(R u94 Z1136 94),Z5191,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1972 37),Z6392,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7090 u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z508,Z4536,Z508,Z508⟩,⟨Z1250,Z5473,Z1250,Z1250⟩,⟨Z2276,(R (R (R Z6698 u52 52) u116 116) u128 128),Z2276,Z2276⟩,⟨Z3355,(R (R Z7253 u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z726,(R Z4763 u8 8),Z726,Z726⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z6005 u110 110),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R Z2619 u52 52),Z6826,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3591,(R Z7396 u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R Z7655 u111 111),(R u65 Z64 65)⟩,⟨Z1006,Z5084,Z1006,Z1006⟩,⟨(R Z1735 u38 38),(R Z6269 u110 110),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u104 Z2901 104),(R Z7000 u128 128),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z326,Z4276,(R (R Z7849 u52 52) u116 116),Z326⟩,⟨(R u85 Z1177 85),Z5301,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u57 Z2067 57),(R Z6550 u111 111),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3137 121),Z7142,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z560,Z4600,Z560,Z560⟩,⟨Z1331,Z5507,Z1331,Z1331⟩,⟨(R (R Z2350 u38 38) u48 48),(R Z6730 u128 128),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨Z3412,(R (R Z7286 u111 111) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z783,(R Z4801 u8 8),Z783,Z783⟩,⟨(R u94 Z1533 94),Z6034,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6871 u110 110),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3653,(R Z7444 u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4000 u8 8),(R (R Z7737 u52 52) u116 116),(R u1 Z101 1)⟩,⟨(R Z1040 u116 116),Z5104,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1814,(R (R Z6325 u80 80) u110 110),Z1814,Z1814⟩,⟨(R u121 Z2943 121),(R (R Z7032 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u104 Z389 104),Z4372,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1205,Z5367,Z1205,Z1205⟩,⟨(R Z2141 u44 44),Z6590,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u94 Z3202 94),Z7179,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z630,Z4696,Z630,Z630⟩,⟨(R u91 Z1384 91),Z5721,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 Z2499 57),(R Z6758 u110 110),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3472,(R (R Z7316 u52 52) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z883,(R Z4855 u8 8),Z883,Z883⟩,⟨(R u94 Z1550 94),Z6094,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R Z2779 u38 38),Z6903,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3743,(R (R Z7477 u80 80) u110 110),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3814,(R Z7526 u111 111),(R u1 Z12 1)⟩,⟨Z931,(R Z4903 u8 8),Z931,Z931⟩,⟨(R u91 Z1592 91),(R Z6174 u80 80),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2817,(R Z6932 u80 80),Z2817,Z2817⟩⟩,⟨⟨Z178,Z4108,(R (R (R Z7783 u52 52) u110 110) u116 116),Z178⟩,⟨(R u85 Z1124 85),Z5153,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6365,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2979 121),(R (R Z7064 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z472,Z4472,Z472,Z472⟩,⟨Z1236,Z5446,Z1236,Z1236⟩,⟨(R u112 (R u108 Z2256 108) 112),(R Z6680 u111 111),(R u112 (R u108 Z2256 108) 112),(R u112 (R u108 Z2256 108) 112)⟩,⟨(R Z3290 u48 48),(R (R Z7211 u52 52) u116 116),(R Z3290 u48 48),(R Z3290 u48 48)⟩⟩,⟨⟨Z678,(R Z4749 u8 8),Z678,Z678⟩,⟨(R u91 Z1421 91),Z5813,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2586,(R (R Z6792 u80 80) u128 128),Z2586,Z2586⟩,⟨Z3563,(R (R Z7383 u110 110) u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3841,(R Z7559 u111 111),(R u1 Z36 1)⟩,⟨(R u91 Z973 91),Z5059,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1659,(R (R Z6218 u52 52) u116 116),Z1659,Z1659⟩,⟨Z2855,Z6973,Z2855,Z2855⟩⟩,⟨⟨(R Z272 u38 38),Z4192,(R (R Z7835 u110 110) u111 111),(R Z272 u38 38)⟩,⟨Z1140,Z5208,Z1140,Z1140⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z6472 u110 110),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7094 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u27 Z515 27),Z4552,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1254,Z5485,Z1254,Z1254⟩,⟨(R u37 Z2285 37),Z6714,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3375,(R Z7259 u110 110),Z3375,Z3375⟩⟩,⟨⟨Z733,(R Z4768 u8 8),Z733,Z733⟩,⟨(R u94 Z1476 94),(R Z6009 u111 111),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2642 u116 116),(R Z6843 u111 111),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3613,(R (R Z7405 u80 80) u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R (R (R Z7674 u52 52) u110 110) u116 116),(R u65 Z68 65)⟩,⟨(R Z1014 u52 52),Z5088,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1760 u102 102),(R (R Z6277 u52 52) u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2930 121),Z7007,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z335,Z4300,Z335,Z335⟩,⟨Z1184,Z5315,Z1184,Z1184⟩,⟨(R u121 Z2106 121),(R (R Z6556 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3144 121),(R (R Z7162 u110 110) u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4616,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 Z1350 94),Z5547,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R (R Z2355 u38 38) u48 48),(R Z6742 u110 110),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨Z3432,Z7290,Z3432,Z3432⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R Z4805 u8 8),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R u94 Z1537 94),(R Z6044 u80 80),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6875 u111 111),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3665,(R Z7450 u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4020 u8 8),(R (R Z7754 u110 110) u111 111),(R u65 Z118 65)⟩,⟨(R u85 Z1072 85),Z5110,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R Z6329 u80 80) u111 111),(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u57 Z2947 57),(R Z7036 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u104 Z398 104),Z4388,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1212,Z5372,Z1212,Z1212⟩,⟨(R u108 Z2157 108),(R (R (R Z6657 u52 52) u110 110) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3233,Z7185,Z3233,Z3233⟩⟩,⟨⟨Z643,Z4712,Z643,Z643⟩,⟨(R u91 Z1389 91),Z5748,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2525 121),(R Z6763 u128 128),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3491,Z7334,Z3491,Z3491⟩⟩,⟨⟨Z896,(R Z4864 u8 8),Z896,Z896⟩,⟨(R u27 Z1554 27),(R Z6100 u128 128),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2790,(R Z6911 u110 110),Z2790,Z2790⟩,⟨Z3749,(R (R Z7481 u80 80) u111 111),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R Z7533 u110 110),(R u65 Z19 65)⟩,⟨Z935,Z4976,Z935,Z935⟩,⟨Z1603,Z6185,Z1603,Z1603⟩,⟨Z2829,(R (R Z6940 u80 80) u110 110),Z2829,Z2829⟩⟩,⟨⟨Z189,Z4132,(R (R (R Z7787 u52 52) u111 111) u116 116),Z189⟩,⟨(R u85 Z1128 85),Z5179,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1898 101),(R Z6380 u110 110),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2998,(R Z7072 u80 80),Z2998,Z2998⟩⟩,⟨⟨Z481,Z4500,Z481,Z481⟩,⟨Z1241,Z5453,Z1241,Z1241⟩,⟨(R u112 (R u108 Z2262 108) 112),(R (R Z6689 u52 52) u116 116),(R u112 (R u108 Z2262 108) 112),(R u112 (R u108 Z2262 108) 112)⟩,⟨Z3322,Z7228,Z3322,Z3322⟩⟩,⟨⟨Z686,(R Z4753 u8 8),Z686,Z686⟩,⟨(R u91 Z1425 91),Z5871,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2590 u116 116),(R (R Z6802 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3569,(R (R Z7387 u110 110) u128 128),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R (R (R Z7563 u52 52) u116 116) u128 128),(R u1 Z40 1)⟩,⟨(R u91 Z982 91),Z5072,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6226,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2861,Z6979,Z2861,Z2861⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z4232,(R Z7840 u110 110),(R (R Z296 u69 69) u102 102)⟩,⟨Z1156,Z5219,Z1156,Z1156⟩,⟨(R u101 Z2000 101),(R (R Z6478 u52 52) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z3106 57),(R Z7131 u110 110),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4572,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5497,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2294 37),Z6719,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3382,(R (R Z7278 u110 110) u111 111),Z3382,Z3382⟩⟩,⟨⟨Z761,(R Z4778 u8 8),Z761,Z761⟩,⟨(R u94 Z1483 94),(R (R Z6013 u52 52) u116 116),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2700,(R Z6850 u110 110),Z2700,Z2700⟩,⟨Z3633,(R (R Z7410 u80 80) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z87,Z3891,(R Z7679 u111 111),Z87⟩,⟨Z1026,Z5093,Z1026,Z1026⟩,⟨Z1773,(R Z6293 u80 80),Z1773,Z1773⟩,⟨(R u121 Z2934 121),(R Z7024 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z349 u69 69),Z4315,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1189 85),Z5321,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2122,(R Z6567 u128 128),Z2122,Z2122⟩,⟨Z3160,(R (R Z7168 u52 52) u116 116),Z3160,Z3160⟩⟩,⟨⟨(R u108 Z600 108),Z4640,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1357,Z5616,Z1357,Z1357⟩,⟨(R Z2404 u48 48),Z6746,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3443,(R Z7297 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z833 1),(R Z4810 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u94 Z1541 94),Z6064,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2764,(R (R Z6879 u52 52) u116 116),Z2764,Z2764⟩,⟨Z3708,(R (R Z7456 u80 80) u111 111),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4040 u8 8),(R (R Z7758 u110 110) u128 128),(R u65 Z129 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5114,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1848,(R (R (R Z6333 u52 52) u80 80) u116 116),Z1848,Z1848⟩,⟨(R u57 Z2951 57),Z7041,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z417 1),Z4408,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1222 u8 8),Z5404,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2170,(R Z6662 u110 110),Z2170,Z2170⟩,⟨(R (R Z3262 u111 111) u128 128),(R Z7192 u80 80),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨Z648,Z4728,Z648,Z648⟩,⟨(R u91 Z1393 91),Z5752,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2547,(R Z6773 u110 110),Z2547,Z2547⟩,⟨Z3509,Z7340,Z3509,Z3509⟩⟩,⟨⟨Z905,(R Z4870 u8 8),Z905,Z905⟩,⟨(R u27 Z1564 27),(R Z6150 u111 111),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2800 u102 102),Z6915,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3756,(R (R (R (R Z7485 u52 52) u80 80) u116 116) u128 128),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R Z7538 u128 128),(R u65 Z25 65)⟩,⟨(R u27 Z945 27),Z5010,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1616,Z6197,Z1616,Z1616⟩,⟨Z2836,(R (R Z6945 u80 80) u128 128),Z2836,Z2836⟩⟩,⟨⟨Z193,Z4148,(R (R Z7791 u52 52) u116 116),Z193⟩,⟨(R u94 Z1132 94),Z5187,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1958,(R (R Z6387 u52 52) u116 116),Z1958,Z1958⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7079 u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z498,Z4516,Z498,Z498⟩,⟨Z1245,Z5461,Z1245,Z1245⟩,⟨(R u112 (R u108 Z2267 108) 112),(R (R Z6693 u52 52) u116 116),(R u112 (R u108 Z2267 108) 112),(R u112 (R u108 Z2267 108) 112)⟩,⟨Z3341,(R (R Z7234 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u94 Z705 94),(R Z4757 u8 8),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1429 91),(R Z5969 u80 80),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2594,Z6820,Z2594,Z2594⟩,⟨Z3575,(R (R Z7392 u52 52) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R Z7647 u111 111),(R u1 Z44 1)⟩,⟨Z992,Z5077,Z992,Z992⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6232 u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2881 u52 52),(R Z6996 u111 111),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R Z321 u8 8),Z4252,(R (R (R Z7844 u52 52) u111 111) u116 116),(R Z321 u8 8)⟩,⟨(R Z1170 u21 21),Z5233,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u112 (R u104 Z2055 104) 112),Z6534,(R u112 (R u104 Z2055 104) 112),(R u112 (R u104 Z2055 104) 112)⟩,⟨(R u57 Z3117 57),Z7135,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4585,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5503,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2325 u110 110) u111 111),(R Z6726 u111 111),(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,⟨Z3388,(R (R Z7282 u110 110) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4793 u8 8),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u94 Z1528 94),Z6024,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u37 Z2714 37),Z6854,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3641,(R (R Z7429 u80 80) u111 111),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3988 u8 8),(R (R (R Z7684 u52 52) u116 116) u128 128),(R u1 Z91 1)⟩,⟨Z1036,Z5099,Z1036,Z1036⟩,⟨Z1789,(R Z6310 u80 80),Z1789,Z1789⟩,⟨(R u121 Z2939 121),(R Z7028 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z382,Z4336,Z382,Z382⟩,⟨Z1199,Z5326,Z1199,Z1199⟩,⟨Z2136,(R Z6581 u111 111),Z2136,Z2136⟩,⟨(R Z3180 u30 30),(R Z7173 u80 80),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u108 Z611 108),Z4680,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1380 91),Z5713,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2488,Z6750,Z2488,Z2488⟩,⟨Z3449,Z7308,Z3449,Z3449⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4840 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u94 Z1545 94),(R Z6082 u111 111),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R Z2774 u38 38),Z6891,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3716,(R (R Z7460 u80 80) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z151,Z4060,(R (R Z7762 u111 111) u128 128),Z151⟩,⟨Z1107,Z5129,Z1107,Z1107⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z6338 u80 80),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u57 Z2955 57),(R (R Z7049 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4428,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1227 u8 8),Z5417,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2198 108),(R (R Z6669 u110 110) u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3269,(R (R (R Z7198 u52 52) u80 80) u116 116),Z3269,Z3269⟩⟩,⟨⟨(R Z666 u69 69),(R Z4733 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1397 27),Z5782,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2560,(R Z6779 u80 80),Z2560,Z2560⟩,⟨Z3536,Z7359,Z3536,Z3536⟩⟩,⟨⟨Z909,(R Z4877 u8 8),Z909,Z909⟩,⟨(R u27 Z1571 27),(R (R Z6156 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2805 u102 102),Z6920,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3776,Z7502,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3810,Z7510,(R u1 Z9 1)⟩,⟨Z928,(R Z4900 u8 8),Z928,Z928⟩,⟨(R u91 Z1586 91),(R Z6168 u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2813,Z6929,Z2813,Z2813⟩⟩,⟨⟨(R Z166 u8 8),Z4084,(R Z7767 u128 128),(R Z166 u8 8)⟩,⟨(R (R Z1119 u21 21) u30 30),Z5138,(R (R Z1119 u21 21) u30 30),(R (R Z1119 u21 21) u30 30)⟩,⟨(R u37 Z1880 37),(R (R Z6348 u80 80) u128 128),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2976 121),Z7056,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z455,Z4460,Z455,Z455⟩,⟨Z1233,Z5431,Z1233,Z1233⟩,⟨(R u108 Z2253 108),(R (R (R Z6674 u52 52) u111 111) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3279,Z7205,Z3279,Z3279⟩⟩,⟨⟨Z673,(R Z4741 u8 8),Z673,Z673⟩,⟨(R u27 Z1402 27),Z5787,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2577,(R (R Z6788 u80 80) u111 111),Z2577,Z2577⟩,⟨Z3547,(R (R Z7366 u52 52) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R (R Z7556 u110 110) u128 128),(R u65 Z33 65)⟩,⟨(R u91 Z967 91),Z5052,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u94 Z1634 94),(R Z6213 u111 111),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2845,Z6957,Z2845,Z2845⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4180,(R Z7796 u128 128),(R (R Z269 u8 8) u38 38)⟩,⟨Z1137,Z5192,Z1137,Z1137⟩,⟨(R u37 Z1973 37),(R Z6398 u128 128),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z3052,(R (R Z7091 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨Z509,Z4540,Z509,Z509⟩,⟨Z1251,Z5478,Z1251,Z1251⟩,⟨(R u37 Z2278 37),(R (R (R Z6699 u52 52) u116 116) u128 128),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3359,Z7254,Z3359,Z3359⟩⟩,⟨⟨Z727,(R Z4765 u8 8),Z727,Z727⟩,⟨(R Z1470 u30 30),(R Z6006 u110 110),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2632,Z6827,Z2632,Z2632⟩,⟨Z3593,(R Z7399 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R (R Z7656 u52 52) u116 116),(R u65 Z65 65)⟩,⟨(R Z1011 u52 52),Z5085,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1737 u38 38),(R Z6271 u110 110),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2907 u116 116) u128 128),(R Z7003 u110 110),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨Z331,Z4280,(R (R (R Z7850 u52 52) u116 116) u128 128),Z331⟩,⟨(R u85 Z1178 85),Z5305,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u57 Z2074 57),(R Z6551 u111 111),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z3138 121),Z7143,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z565,Z4604,Z565,Z565⟩,⟨(R u94 Z1344 94),Z5508,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R (R Z2351 u38 38) u48 48),Z6732,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨Z3415,(R (R Z7287 u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z789,(R Z4802 u8 8),Z789,Z789⟩,⟨(R u94 Z1534 94),Z6038,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u101 Z2738 101),(R Z6872 u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3656,(R (R Z7447 u80 80) u110 110),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4008 u8 8),Z7738,(R u65 Z115 65)⟩,⟨(R Z1041 u116 116),Z5105,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1817,(R (R Z6326 u80 80) u110 110),Z1817,Z1817⟩,⟨(R u121 Z2944 121),(R (R (R Z7033 u52 52) u116 116) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z391,Z4379,Z391,Z391⟩,⟨Z1206,Z5369,Z1206,Z1206⟩,⟨Z2142,(R Z6598 u128 128),Z2142,Z2142⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7182 u110 110),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z639,Z4700,Z639,Z639⟩,⟨(R u91 Z1385 91),Z5723,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2511,(R Z6759 u111 111),Z2511,Z2511⟩,⟨Z3475,Z7317,Z3475,Z3475⟩⟩,⟨⟨Z887,(R Z4856 u8 8),Z887,Z887⟩,⟨(R u94 Z1551 94),(R Z6097 u128 128),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2780,Z6905,Z2780,Z2780⟩,⟨Z3745,(R (R (R Z7478 u80 80) u110 110) u128 128),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3816,(R (R Z7527 u52 52) u116 116),(R u1 Z15 1)⟩,⟨Z932,Z4917,Z932,Z932⟩,⟨(R u91 Z1596 91),Z6177,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2821,(R Z6934 u80 80),Z2821,Z2821⟩⟩,⟨⟨Z181,Z4112,(R Z7784 u110 110),Z181⟩,⟨(R u85 Z1125 85),Z5159,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1894 101),(R Z6377 u110 110),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2980 121),(R Z7067 u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z475,Z4476,Z475,Z475⟩,⟨Z1237,Z5450,Z1237,Z1237⟩,⟨(R u108 Z2259 108),(R Z6682 u111 111),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3317,Z7212,Z3317,Z3317⟩⟩,⟨⟨Z680,(R Z4750 u8 8),Z680,Z680⟩,⟨(R u91 Z1422 91),Z5816,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2587,Z6794,Z2587,Z2587⟩,⟨Z3564,(R (R (R Z7384 u52 52) u110 110) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R (R Z7560 u111 111) u128 128),(R u1 Z37 1)⟩,⟨(R u91 Z977 91),Z5063,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6220 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2856,(R Z6976 u110 110),Z2856,Z2856⟩⟩,⟨⟨Z287,Z4199,(R (R (R Z7837 u52 52) u110 110) u116 116),Z287⟩,⟨(R u94 Z1141 94),Z5212,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z6473 u111 111),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7108,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u27 Z518 27),Z4556,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5486,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2287 37),Z6715,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3376,(R (R Z7261 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z738,(R Z4769 u8 8),Z738,Z738⟩,⟨(R u94 Z1477 94),(R Z6010 u111 111),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R Z2644 u116 116),(R (R Z6844 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3614,(R (R Z7406 u80 80) u111 111),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R Z7675 u110 110),(R u65 Z69 65)⟩,⟨Z1016,Z5089,Z1016,Z1016⟩,⟨(R Z1761 u102 102),Z6286,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2931 121),(R Z7008 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z343,Z4304,Z343,Z343⟩,⟨(R u85 Z1186 85),Z5316,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2109 121),Z6558,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z3150 121),(R (R (R Z7163 u52 52) u111 111) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4620,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u94 Z1351 94),Z5550,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2398,(R Z6743 u111 111),Z2398,Z2398⟩,⟨Z3433,(R Z7291 u128 128),Z3433,Z3433⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R Z4807 u8 8),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R u94 Z1538 94),Z6048,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6876 u111 111),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3666,(R Z7451 u80 80),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4028 u8 8),(R (R (R Z7755 u52 52) u110 110) u116 116),(R u65 Z125 65)⟩,⟨(R u85 Z1083 85),Z5111,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R Z6330 u80 80) u111 111),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u57 Z2948 57),Z7037,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z400 u80 80),Z4400,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1214,Z5378,Z1214,Z1214⟩,⟨(R u108 Z2158 108),(R (R (R Z6658 u52 52) u110 110) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z7187 u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z644,Z4716,Z644,Z644⟩,⟨(R u91 Z1390 91),Z5749,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2529 121),(R Z6764 u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3495,(R Z7337 u110 110),Z3495,Z3495⟩⟩,⟨⟨Z898,(R Z4865 u8 8),Z898,Z898⟩,⟨(R u27 Z1558 27),(R Z6110 u80 80),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2792,(R Z6912 u111 111),Z2792,Z2792⟩,⟨Z3750,(R (R (R Z7482 u80 80) u111 111) u128 128),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3822,(R Z7534 u111 111),(R u65 Z21 65)⟩,⟨Z936,Z4977,Z936,Z936⟩,⟨Z1606,Z6188,Z1606,Z1606⟩,⟨Z2830,(R (R Z6941 u80 80) u111 111),Z2830,Z2830⟩⟩,⟨⟨Z190,Z4136,(R Z7788 u111 111),Z190⟩,⟨(R u94 (R u85 Z1129 85) 94),Z5181,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u101 Z1899 101),(R Z6381 u111 111),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7073 u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z484,Z4504,Z484,Z484⟩,⟨Z1242,Z5454,Z1242,Z1242⟩,⟨(R u108 Z2263 108),(R (R Z6690 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3327,Z7229,Z3327,Z3327⟩⟩,⟨⟨Z689,(R Z4754 u8 8),Z689,Z689⟩,⟨(R u91 Z1426 91),Z5872,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2591 u116 116),Z6803,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3570,(R (R (R Z7388 u52 52) u111 111) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,Z7564,(R u1 Z41 1)⟩,⟨Z985,Z5073,Z985,Z985⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6229 u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2863,Z6980,Z2863,Z2863⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z4240,(R (R Z7841 u110 110) u128 128),(R (R Z297 u69 69) u102 102)⟩,⟨Z1157,Z5220,Z1157,Z1157⟩,⟨(R u112 (R u104 Z2046 104) 112),(R (R Z6479 u52 52) u116 116),(R u112 (R u104 Z2046 104) 112),(R u112 (R u104 Z2046 104) 112)⟩,⟨(R u57 Z3110 57),(R Z7132 u111 111),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4576,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5498,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2296 37),Z6721,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3384,(R (R (R Z7279 u52 52) u110 110) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z764,(R Z4780 u8 8),Z764,Z764⟩,⟨(R u85 Z1487 85),(R (R Z6014 u52 52) u116 116),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u37 Z2703 37),(R Z6851 u111 111),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3635,(R Z7424 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,(R Z3976 u8 8),(R Z7680 u111 111),Z88⟩,⟨Z1027,Z5094,Z1027,Z1027⟩,⟨Z1786,(R Z6301 u80 80),Z1786,Z1786⟩,⟨(R u121 Z2935 121),(R Z7025 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z350 u69 69),Z4316,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1190 85),Z5323,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2126,(R Z6568 u128 128),Z2126,Z2126⟩,⟨Z3161,(R (R (R Z7169 u52 52) u116 116) u128 128),Z3161,Z3161⟩⟩,⟨⟨Z605,Z4644,Z605,Z605⟩,⟨(R u27 Z1377 27),Z5649,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2405 u48 48),(R Z6747 u128 128),(R Z2405 u48 48),(R Z2405 u48 48)⟩,⟨Z3445,(R (R Z7301 u80 80) u110 110),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z840 1),(R Z4811 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u94 Z1542 94),Z6068,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2766,(R (R (R Z6880 u52 52) u116 116) u128 128),Z2766,Z2766⟩,⟨Z3710,(R (R (R Z7457 u52 52) u80 80) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4044 u8 8),(R (R (R Z7759 u52 52) u111 111) u116 116),(R u65 Z130 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5115,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R (R Z6334 u52 52) u80 80) u116 116),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u57 Z2952 57),Z7043,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z424 1),Z4412,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1224 u8 8),Z5412,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2181,(R Z6664 u110 110),Z2181,Z2181⟩,⟨Z3265,(R Z7193 u80 80),Z3265,Z3265⟩⟩,⟨⟨Z654,Z4729,Z654,Z654⟩,⟨Z1394,Z5760,Z1394,Z1394⟩,⟨Z2548,(R Z6774 u111 111),Z2548,Z2548⟩,⟨Z3510,(R Z7356 u110 110),Z3510,Z3510⟩⟩,⟨⟨Z906,(R Z4873 u8 8),Z906,Z906⟩,⟨(R u27 Z1565 27),(R (R Z6153 u52 52) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2802 u102 102),(R Z6916 u128 128),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3757,(R Z7486 u80 80),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R (R Z7552 u110 110) u111 111),(R u65 Z26 65)⟩,⟨(R u27 Z951 27),Z5011,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1623,Z6198,Z1623,Z1623⟩,⟨Z2837,Z6949,Z2837,Z2837⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4156,(R (R Z7792 u52 52) u116 116),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1133,Z5188,Z1133,Z1133⟩,⟨(R u37 Z1969 37),(R (R Z6388 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7081 u80 80) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z499,Z4520,Z499,Z499⟩,⟨Z1246,Z5463,Z1246,Z1246⟩,⟨(R u112 (R u108 Z2268 108) 112),(R (R Z6694 u52 52) u116 116),(R u112 (R u108 Z2268 108) 112),(R u112 (R u108 Z2268 108) 112)⟩,⟨Z3351,Z7236,Z3351,Z3351⟩⟩,⟨⟨(R u94 Z714 94),(R Z4758 u8 8),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u91 Z1430 91),(R Z5971 u80 80),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2613,(R Z6823 u110 110),Z2613,Z2613⟩,⟨Z3577,(R (R Z7393 u52 52) u116 116),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R (R Z7648 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z995,Z5079,Z995,Z995⟩,⟨Z1712,(R Z6233 u80 80),Z1712,Z1712⟩,⟨(R u104 Z2888 104),(R (R Z6997 u52 52) u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z322 u8 8),Z4260,(R (R (R (R Z7845 u52 52) u111 111) u116 116) u128 128),(R Z322 u8 8)⟩,⟨Z1173,Z5248,Z1173,Z1173⟩,⟨(R u104 Z2056 104),(R Z6545 u110 110),(R u104 Z2056 104),(R u104 Z2056 104)⟩,⟨(R u57 Z3118 57),(R Z7136 u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4587,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1307,Z5504,Z1307,Z1307⟩,⟨Z2335,(R (R Z6727 u52 52) u116 116),Z2335,Z2335⟩,⟨Z3390,(R (R (R Z7283 u52 52) u111 111) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4796 u8 8),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u94 Z1529 94),(R Z6026 u128 128),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u101 Z2729 101),(R Z6855 u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3642,(R (R (R Z7430 u52 52) u80 80) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3989 u8 8),Z7685,(R u1 Z92 1)⟩,⟨(R Z1037 u116 116),Z5100,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1791,(R Z6311 u80 80),Z1791,Z1791⟩,⟨(R u121 Z2940 121),(R Z7029 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u104 Z383 104),Z4356,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1201,Z5330,Z1201,Z1201⟩,⟨Z2137,(R Z6584 u111 111),Z2137,Z2137⟩,⟨(R Z3181 u30 30),Z7174,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R Z612 u80 80),Z4684,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1381 91),Z5714,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 Z2490 57),Z6752,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3469,Z7310,Z3469,Z3469⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4843 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u94 Z1546 94),(R (R Z6086 u52 52) u116 116),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R Z2776 u38 38),(R (R Z6897 u52 52) u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3718,(R (R (R Z7474 u80 80) u110 110) u111 111),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z161,Z4064,(R (R Z7763 u52 52) u116 116),Z161⟩,⟨Z1108,Z5134,Z1108,Z1108⟩,⟨(R u104 Z1857 104),(R Z6340 u80 80),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2956 57),Z7050,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4432,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1229,Z5421,Z1229,Z1229⟩,⟨(R u108 Z2205 108),(R (R Z6670 u110 110) u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3271,(R Z7199 u80 80),Z3271,Z3271⟩⟩,⟨⟨(R Z669 u69 69),(R Z4735 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1398 27),Z5783,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2563 u52 52),(R Z6781 u80 80),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3539,Z7360,Z3539,Z3539⟩⟩,⟨⟨Z920,(R Z4891 u8 8),Z920,Z920⟩,⟨(R u27 Z1572 27),Z6158,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2806,Z6922,Z2806,Z2806⟩,⟨Z3780,(R Z7506 u110 110),Z3780,Z3780⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33351 ok33351)
