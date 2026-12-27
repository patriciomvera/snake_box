import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s20886 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144039662764933220) (lf 57349) (lf 57349)) (node (lf 31338833158153) (lf 974928) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832804051) (lf 1062971565098647622) (lf 14832804051) (lf 14832804051)) (lf 3195149)) (node (node (lf 96217938911367) (lf 6862945485923151052828) (lf 96217938911367) (lf 96217938911367)) (node (lf 483379) (lf 639588118269378572) (lf 483379) (lf 483379)) (lf 9371954918371161129118) (lf 3195205)) (node (node (lf 85232590957989897477251082) (lf 16576462899) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1548349) (lf 990869989521670158) (lf 1548349) (lf 1548349)) (lf 1639378441600868452) (lf 3473785)) (node (node (lf 8191210140627843104910) (lf 1062947929088426016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557171361) (lf 8707709969688055742500) (lf 106115557171361) (lf 106115557171361)) (lf 8523833403) (lf 864783491727163403))) (node (node (node (lf 1597603) (lf 864776900026302492) (lf 1597603) (lf 1597603)) (node (lf 1548453) (lf 792711602964119560) (lf 1548453) (lf 1548453)) (lf 1843353) (lf 3195163)) (node (node (lf 1812127763) (lf 837755300651417628) (lf 1812127763) (lf 1812127763)) (node (lf 466995) (lf 90169349013516) (lf 466995) (lf 466995)) (lf 1843421) (lf 3293521)) (node (node (lf 51129505521677) (lf 135804584968200) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557187741) (lf 87971265249306) (lf 106115557187741) (lf 106115557187741)) (lf 1007699) (lf 138551552344075)) (node (node (lf 106113677910161) (lf 98418102419504) (lf 106113677910161) (lf 106113677910161)) (node (lf 12027664488512300269574) (lf 129753378816036) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 139105067180253) (lf 878304193998700596))) (node (node (node (lf 1543626759) (lf 1080956279210246184) (lf 1543626759) (lf 1543626759)) (node (lf 1360121175547961382) (lf 90164651393032) (lf 1360121175547961382) (lf 1360121175547961382)) (lf 68725987057749) (lf 3457321)) (node (node (lf 954862087519223940) (lf 1026906485001322524) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1466519) (lf 990868890010124300) (lf 1466519) (lf 1466519)) (lf 13134604257418382426148) (lf 3342685)) (node (node (lf 103914654638221) (lf 9396215820) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362592287) (lf 1062934181703188506) (lf 4362592287) (lf 4362592287)) (lf 9224480056518695862450) (lf 138551552508028)) (node (node (lf 1351843) (lf 999902477677985843) (lf 1351843) (lf 1351843)) (node (lf 1794243) (lf 120958090969136) (lf 1794243) (lf 1794243)) (lf 17114833137) (lf 1135014320964337722))) (node (node (node (lf 106507) (lf 1135030261064368224) (lf 106507) (lf 106507)) (node (lf 1369155863667154984) (lf 557064) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 53332690034775) (lf 3522871)) (node (node (lf 31338296188937) (lf 8264979106917989695528) (lf 31338296188937) (lf 31338296188937)) (node (lf 8120639513) (lf 738668408912248846) (lf 8120639513) (lf 8120639513)) (lf 1974441) (lf 3244397)) (node (node (lf 52228882882575) (lf 1062947928685772826) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325167) (lf 87966299504672) (lf 17114325167) (lf 17114325167)) (lf 16443416757) (lf 1026927927893983260)) (node (node (lf 15369412773) (lf 122053777408070) (lf 15369412773) (lf 15369412773)) (node (lf 184725470322766) (lf 129749620408388) (lf 184725470322766) (lf 184725470322766)) (lf 3195139) (lf 1008923977362178134)))) (node (node (node (node (lf 155655) (lf 1144040762276560998) (lf 155655) (lf 155655)) (node (lf 11879653543) (lf 1062970466325332060) (lf 11879653543) (lf 11879653543)) (node (lf 1761367) (lf 1062970465587003472) (lf 1761367) (lf 1761367)) (lf 3326221)) (node (node (lf 927837191354318991) (lf 756690507358601244) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1532083) (lf 693631313126834188) (lf 1532083) (lf 1532083)) (lf 53332690051153) (lf 3342661)) (node (node (lf 981871590655615122) (lf 98417028366344) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33539064504349) (lf 990869989521752078) (lf 33539064504349) (lf 33539064504349)) (lf 9298240007368016167116) (lf 3219847)) (node (node (lf 35736342749209) (lf 846766893926080548) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526449) (lf 11006410788) (lf 12953526449) (lf 12953526449)) (lf 17114816699) (lf 1035935127954047016))) (node (node (node (lf 4630585349) (lf 85771571626012) (lf 4630585349) (lf 4630585349)) (node (lf 1941693) (lf 990869989521211400) (lf 1941693) (lf 1941693)) (lf 6241869851) (lf 3490077)) (node (node (lf 1728659) (lf 8412670146501176623132) (lf 1728659) (lf 1728659)) (node (lf 417831) (lf 8117360102938608271372) (lf 417831) (lf 417831)) (lf 1859683) (lf 3490133)) (node (node (lf 10805813403) (lf 974856) (lf 10805813403) (lf 10805813403)) (node (lf 106115557138589) (lf 792718202181648410) (lf 106115557138589) (lf 106115557138589)) (lf 111830139851395718072385586) (lf 107213659177000)) (node (node (lf 123705863938193) (lf 990888681219186736) (lf 123705863938193) (lf 123705863938193)) (node (lf 745551) (lf 990888681219326000) (lf 745551) (lf 745551)) (lf 16980484317) (lf 1035935128759353396))) (node (node (node (lf 4765048839) (lf 864790094165835828) (lf 4765048839) (lf 4765048839)) (node (lf 105015240155279) (lf 96761587040264) (lf 105015240155279) (lf 105015240155279)) (lf 12839492374438441861204) (lf 3522863)) (node (node (lf 5838675991) (lf 9372026939125384740892) (lf 5838675991) (lf 5838675991)) (node (lf 1368215) (lf 120955675049996) (lf 1368215) (lf 1368215)) (lf 15906676901) (lf 3514795)) (node (node (lf 121508719730829) (lf 738668412200583182) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523341883) (lf 129752707727386) (lf 8523341883) (lf 8523341883)) (lf 8121131093) (lf 1026927927625547800)) (node (node (lf 1351717) (lf 12617932860) (lf 1351717) (lf 1351717)) (node (lf 15906611405) (lf 103358791188540) (lf 15906611405) (lf 15906611405)) (lf 17114734785) (lf 1026927930309902400))) (node (node (node (lf 1206980094170578948) (lf 1135039057157390448) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 106114751783081) (lf 573448) (lf 106114751783081) (lf 106114751783081)) (lf 69825498701855) (lf 3506491)) (node (node (lf 1253527) (lf 864783495485456424) (lf 1253527) (lf 1253527)) (node (lf 12953526441) (lf 792711604306575374) (lf 12953526441) (lf 12953526441)) (lf 8255283307) (lf 3285391)) (node (node (lf 86441664369572064459407374) (lf 846764694902824992) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356162593) (lf 990879885126402080) (lf 35738356162593) (lf 35738356162593)) (lf 974951) (lf 1135014318951071772)) (node (node (lf 6912598055) (lf 129750358917190) (lf 6912598055) (lf 6912598055)) (node (lf 6107603027) (lf 655428) (lf 6107603027) (lf 6107603027)) (lf 3514795) (lf 1135024766928781398)))) (node (node (node (node (lf 1106053) (lf 138551552344184) (lf 1106053) (lf 1106053)) (node (lf 1433763) (lf 15838576691) (lf 1433763) (lf 1433763)) (node (lf 14967038103) (lf 15838576720) (lf 14967038103) (lf 14967038103)) (lf 3260687)) (node (node (lf 97317584773263) (lf 7822203199355556839452) (lf 97317584773263) (lf 97317584773263)) (node (lf 64325255864357) (lf 6936696424625011425292) (lf 64325255864357) (lf 64325255864357)) (lf 1585320401457348688) (lf 3342663)) (node (node (lf 1286173) (lf 103366105989128) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 8707854072781503954958) (lf 68723839311925) (lf 68723839311925)) (lf 202317723467824) (lf 3441021)) (node (node (lf 53328528777241) (lf 990882084149420068) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 11006427172) (lf 1597507) (lf 1597507)) (lf 68727329235005) (lf 107213658980392))) (node (node (node (lf 1155205) (lf 1008893187614048286) (lf 1155205) (lf 1155205)) (node (lf 15906250893) (lf 84667764260872) (lf 15906250893) (lf 15906250893)) (lf 14832853203) (lf 3211553)) (node (node (lf 14295474329) (lf 9371900838335818137628) (lf 14295474329) (lf 14295474329)) (node (lf 93696104730989123072213014) (lf 8117414146134136815628) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 8634112179769926238370) (lf 3473751)) (node (node (lf 10537361549) (lf 1112477078286237708) (lf 10537361549) (lf 10537361549)) (node (lf 139101174472861) (lf 846761397039104026) (lf 139101174472861) (lf 139101174472861)) (lf 2007251) (lf 107215269789760)) (node (node (lf 123708011454609) (lf 12013928496) (lf 123708011454609) (lf 123708011454609)) (node (lf 12175328519692063621130) (lf 999895880608301104) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 139104127525053) (lf 1144021519816441908))) (node (node (node (lf 91269532598407) (lf 1026926277821235264) (lf 91269532598407) (lf 91269532598407)) (node (lf 1450033) (lf 999895880608120840) (lf 1450033) (lf 1450033)) (lf 139103053717661) (lf 3326257)) (node (node (lf 10671546515) (lf 9297915704756752678942) (lf 10671546515) (lf 10671546515)) (node (lf 4362543157) (lf 693632412638461966) (lf 4362543157) (lf 4362543157)) (lf 135255434215590) (lf 3359079)) (node (node (lf 18144022454287) (lf 720660606197432346) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575611) (lf 96767761055776) (lf 12953575611) (lf 12953575611)) (lf 8389566517) (lf 878294296783290396)) (node (node (lf 10773348927599102173218) (lf 120958292295748) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 5436465223) (lf 999902477678067772) (lf 5436465223) (lf 5436465223)) (lf 16980385985) (lf 1135014321366990912))) (node (node (node (lf 10537279629) (lf 7895918118056491204636) (lf 10537279629) (lf 10537279629)) (node (lf 16174686377) (lf 655368) (lf 16174686377) (lf 16174686377)) (lf 105785658228184424664121374) (lf 3309885)) (node (node (lf 1515673) (lf 9298113868637915480104) (lf 1515673) (lf 1515673)) (node (lf 34638710399003) (lf 8191147080333092323342) (lf 34638710399003) (lf 34638710399003)) (lf 1925347) (lf 3359091)) (node (node (lf 105014166282383) (lf 87966299349024) (lf 105014166282383) (lf 105014166282383)) (node (lf 11806208975238779568176) (lf 8707863089876363362336) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 2023639) (lf 1008913529518686238)) (node (node (lf 15503581351) (lf 974918) (lf 15503581351) (lf 15503581351)) (node (lf 51132995625029) (lf 15838576708) (lf 51132995625029) (lf 51132995625029)) (lf 3424519) (lf 1080987068958376032)))) (node (node (node (node (lf 1335431) (lf 756690508969213980) (lf 1335431) (lf 1335431)) (node (lf 1450149) (lf 76970377445384) (lf 1450149) (lf 1450149)) (node (lf 15101255833) (lf 129757271130206) (lf 15101255833) (lf 15101255833)) (lf 3408153)) (node (node (lf 792721505079378060) (lf 783712105122873372) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12416622757) (lf 8117288045344570212364) (lf 12416622757) (lf 12416622757)) (lf 123710025212065) (lf 3178833)) (node (node (lf 33537051025421) (lf 12013142024) (lf 33537051025421) (lf 33537051025421)) (node (lf 11658900736126696767516) (lf 720660607338283034) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 1007733) (lf 3408255)) (node (node (lf 10625756950164884652056) (lf 12013830180) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1859779) (lf 8191345250811324891172) (lf 1859779) (lf 1859779)) (lf 14020088513050675216444) (lf 1026927929101942830))) (node (node (node (lf 1006706695) (lf 783718703803252776) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877964951692) (lf 1062937480237678600) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 14967070875) (lf 3309861)) (node (node (lf 810733705035399300) (lf 8412724189696705167388) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1515671) (lf 9395798028) (lf 1515671) (lf 1515671)) (lf 64328745918533) (lf 3195229)) (node (node (lf 121508719730843) (lf 990890333708189708) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697948) (lf 999883785980395546) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 2056403) (lf 125357412974692)) (node (node (lf 8265006124671624741008) (lf 103362079522876) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1925325) (lf 1062946276331094064) (lf 1925325) (lf 1925325)) (lf 14093884496544902398014) (lf 1026927929907249210))) (node (node (node (lf 1188972292462395396) (lf 1135023663994601556) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 62126769446953) (lf 12616957960) (lf 62126769446953) (lf 62126769446953)) (lf 9298167940976811278492) (lf 3359031)) (node (node (lf 14429642887) (lf 810740299956912168) (lf 14429642887) (lf 14429642887)) (node (lf 4362543129) (lf 720654011073822734) (lf 4362543129) (lf 4362543129)) (lf 1892521) (lf 3506535)) (node (node (lf 52229017165839) (lf 98416626024474) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325103) (lf 87965628399648) (lf 12819325103) (lf 12819325103)) (lf 16980549845) (lf 878307490923020316)) (node (node (lf 12148056227) (lf 2023492) (lf 12148056227) (lf 12148056227)) (node (lf 5302181903) (lf 122058407919676) (lf 5302181903) (lf 5302181903)) (lf 139654889996480) (lf 1035944475614822484))) (node (node (node (lf 9961593097067773902854) (lf 9297870667660967264284) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 132504104607889) (lf 1062971565098647560) (lf 132504104607889) (lf 132504104607889)) (lf 140202699579551) (lf 3440961)) (node (node (lf 32437673631771) (lf 1144006672785539112) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104751532957909018) (lf 78070023749646) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 68727060930661) (lf 3375481)) (node (node (lf 122606218043535) (lf 1112510064977739808) (lf 122606218043535) (lf 122606218043535)) (node (lf 11806208974138999439392) (lf 8707655926492527198244) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 2056315) (lf 1135014319085289502)) (node (node (lf 22542605918217) (lf 129749620490291) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531287650685304900) (lf 655430) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3260681) (lf 1035953271707844708))))) (node (node (node (node (node (lf 155653) (lf 1080990367493259366) (lf 155653) (lf 155653)) (node (lf 31339370061833) (lf 2023504) (lf 31339370061833) (lf 31339370061833)) (node (lf 16443482325) (lf 14898937926) (lf 16443482325) (lf 16443482325)) (lf 3244301)) (node (node (lf 783713206245908614) (lf 7084306414808068325404) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 417827) (lf 78074720927756) (lf 417827) (lf 417827)) (lf 9371954918370892693662) (lf 3227973)) (node (node (lf 85232590957988797898440714) (lf 12013461574) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738222026805) (lf 999877188910628878) (lf 35738222026805) (lf 35738222026805)) (lf 16980484331) (lf 3506553)) (node (node (lf 8191210140627843072142) (lf 1062937480976498720) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953559217) (lf 103365099356196) (lf 12953559217) (lf 12953559217)) (lf 8255266875) (lf 864783491928686632))) (node (node (node (lf 873787397950718084) (lf 954848892573876252) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351821) (lf 78069889089544) (lf 1351821) (lf 1351821)) (lf 123159665344664) (lf 3244315)) (node (node (lf 10109185075051814371347) (lf 9297996768450533867548) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 516153) (lf 792710504794947596) (lf 516153) (lf 516153)) (lf 15101304993) (lf 3342673)) (node (node (lf 51131384602653) (lf 129754385448968) (lf 51131384602653) (lf 51131384602653)) (node (lf 12685107381) (lf 738675005982015514) (lf 12685107381) (lf 12685107381)) (lf 1007667) (lf 107212585435160)) (node (node (lf 88521223381137) (lf 96765009772592) (lf 88521223381137) (lf 88521223381137)) (node (lf 12027736546106338197510) (lf 103365904662576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16980549869) (lf 878307492533633076))) (node (node (node (lf 2617368583) (lf 1134999474738790440) (lf 2617368583) (lf 2617368583)) (node (lf 11142112670088899641358) (lf 90165322481672) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 53332555767837) (lf 3506473)) (node (node (lf 954862087519273092) (lf 9298185919634883772444) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1564839) (lf 999876089399083020) (lf 1564839) (lf 1564839)) (lf 13134604253569890156580) (lf 3162463)) (node (node (lf 121506840682637) (lf 16577036300) (lf 121506840682637) (lf 121506840682637)) (node (lf 8523358271) (lf 10335420442) (lf 8523358271) (lf 8523358271)) (lf 2007157) (lf 139651064135806)) (node (node (lf 15235063971) (lf 1062952878165819452) (lf 15235063971) (lf 15235063971)) (node (lf 1925315) (lf 8707863098672456384560) (lf 1925315) (lf 1925315)) (lf 17114833121) (lf 1144021520219095098))) (node (node (node (lf 122891) (lf 1144037460319125600) (lf 122891) (lf 122891)) (node (lf 11879702697) (lf 5369282568) (lf 11879702697) (lf 11879702697)) (lf 53332690034719) (lf 3359035)) (node (node (lf 1261038684137005078) (lf 837761897721184296) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12953526453) (lf 738668409583337486) (lf 12953526453) (lf 12953526453)) (lf 131956832239784) (lf 3260781)) (node (node (lf 52231030431759) (lf 12013748250) (lf 52231030431759) (lf 52231030431759)) (node (lf 17114325151) (lf 990879885126320160) (lf 17114325151) (lf 17114325151)) (lf 1135041811574325428) (lf 1035935127148740636)) (node (node (lf 8412526037914533249156) (lf 135804584968262) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1513271053890756686) (lf 573508) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 3227907) (lf 1035945575126450262)))) (node (node (node (node (lf 286727) (lf 131954482544752) (lf 286727) (lf 286727)) (node (lf 11879653541) (lf 1112518865097424988) (lf 11879653541) (lf 11879653541)) (node (lf 52232641470535) (lf 14764703824) (lf 52232641470535) (lf 52232641470535)) (lf 3162383)) (node (node (lf 927837191354310790) (lf 9297915703657241051164) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1466531) (lf 693631313797922828) (lf 1466531) (lf 1466531)) (lf 53332690051105) (lf 3162439)) (node (node (lf 981886983952629915) (lf 90163376324616) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723570860085) (lf 1062927584633421838) (lf 68723570860085) (lf 68723570860085)) (lf 1974385) (lf 3375485)) (node (node (lf 53328528793625) (lf 846775147242684452) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953526433) (lf 90165322760228) (lf 12953526433) (lf 12953526433)) (lf 9372081034554964132026) (lf 1080971124227833896))) (node (node (node (lf 2483134469) (lf 1134992877669023772) (lf 2483134469) (lf 2483134469)) (node (lf 1941645) (lf 1062927584632881160) (lf 1941645) (lf 1941645)) (lf 6376087579) (lf 3359007)) (node (node (lf 10403111059) (lf 8855392004271011168284) (lf 10403111059) (lf 10403111059)) (node (lf 417815) (lf 96766418878476) (lf 417815) (lf 417815)) (lf 6913040483) (lf 3359063)) (node (node (lf 88521223397517) (lf 806229005090111500) (lf 88521223397517) (lf 88521223397517)) (node (lf 139101174472885) (lf 8191147086930162090010) (lf 139101174472885) (lf 139101174472885)) (lf 2023669) (lf 107214061830190)) (node (node (lf 123708011454621) (lf 990890336124108848) (lf 123708011454621) (lf 123708011454621)) (node (lf 876623) (lf 1062946276330995760) (lf 876623) (lf 876623)) (lf 16980484285) (lf 1080971125033140276))) (node (node (node (lf 79187223900077411688054791) (lf 1080962876280012852) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11745419407) (lf 96761721257992) (lf 11745419407) (lf 11745419407)) (lf 12839492374438441861148) (lf 3211569)) (node (node (lf 2080563219) (lf 1134992876326813724) (lf 2080563219) (lf 2080563219)) (node (lf 2023591) (lf 122055186694156) (lf 2023591) (lf 2023591)) (lf 1099008066820260004) (lf 3539297)) (node (node (lf 8117414157133615939724) (lf 792711603165724686) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228243487) (lf 738678305187987488) (lf 4228243487) (lf 4228243487)) (lf 8121131061) (lf 1080971123154092056)) (node (node (lf 55528088969251) (lf 12013060164) (lf 55528088969251) (lf 55528088969251)) (node (lf 14832738445) (lf 990895278289092668) (lf 14832738445) (lf 14832738445)) (lf 17114603713) (lf 1035935129564659776))) (node (node (node (lf 147335430619140) (lf 6420178592157042720796) (lf 147335430619140) (lf 147335430619140)) (node (lf 132503030849705) (lf 120952453726216) (lf 132503030849705) (lf 132503030849705)) (lf 52232909938719) (lf 3522875)) (node (node (lf 10805780631) (lf 9298023796645367906344) (lf 10805780631) (lf 10805780631)) (node (lf 12953526425) (lf 792711604440793102) (lf 12953526425) (lf 12953526425)) (lf 15906726115) (lf 3441009)) (node (node (lf 88521357615247) (lf 846775146974248992) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222010417) (lf 1062937480238071840) (lf 35738222010417) (lf 35738222010417)) (lf 974935) (lf 1144021518205829148)) (node (node (lf 11745435815) (lf 135805524607046) (lf 11745435815) (lf 11745435815)) (node (lf 5704933395) (lf 999920069864292420) (lf 5704933395) (lf 5704933395)) (lf 3547567) (lf 1144031966183538774)))) (node (node (node (node (lf 1204357) (lf 139651063988344) (lf 1204357) (lf 1204357)) (node (lf 1532079) (lf 15839158380) (lf 1532079) (lf 1532079)) (node (lf 1108007568553951382) (lf 8707863122861712195676) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326223)) (node (node (lf 97317584773261) (lf 7895990175650529263644) (lf 97317584773261) (lf 97317584773261)) (node (lf 93091568025198314593337380) (lf 720652910756888588) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1585320401457348640) (lf 3162443)) (node (node (lf 18143888236557) (lf 4563820552) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311901) (lf 122055320911886) (lf 68723839311901) (lf 68723839311901)) (lf 1974509) (lf 3539325)) (node (node (lf 53330676293661) (lf 999889283538378788) (lf 53330676293661) (lf 53330676293661)) (node (lf 565315) (lf 999889283538616356) (lf 565315) (lf 565315)) (lf 68726792364093) (lf 1135014319756378152))) (node (node (node (lf 11074117765) (lf 1080950781652107294) (lf 11074117765) (lf 11074117765)) (node (lf 12684927117) (lf 10334978056) (lf 12684927117) (lf 12684927117)) (lf 16846135515) (lf 3277089)) (node (node (lf 12147957893) (lf 8265105201110486532124) (lf 12147957893) (lf 12147957893)) (node (lf 1515699) (lf 103363488743436) (lf 1515699) (lf 1515699)) (lf 1876069) (lf 3490135)) (node (node (lf 12684861595) (lf 806241099718197260) (lf 12684861595) (lf 12684861595)) (node (lf 12685058205) (lf 8117414153830718210074) (lf 12685058205) (lf 12685058205)) (lf 2007219) (lf 116561319952468)) (node (node (lf 8264866511433774596240) (lf 16577331248) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1695949) (lf 1062946276331012144) (lf 1695949) (lf 1695949)) (lf 9335178535360133824700) (lf 878307492936286266))) (node (node (node (lf 22541666164743) (lf 1080969473349779520) (lf 22541666164743) (lf 22541666164743)) (node (lf 35737416622121) (lf 11811553288) (lf 35737416622121) (lf 35737416622121)) (lf 9298167940976811344076) (lf 3391797)) (node (node (lf 14429642899) (lf 6862999535715749363752) (lf 14429642899) (lf 14429642899)) (node (lf 3825639449) (lf 693632413309550606) (lf 3825639449) (lf 3825639449)) (lf 1892581) (lf 3408231)) (node (node (lf 52229017165851) (lf 806232304564568090) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575599) (lf 846764695439769632) (lf 12953575599) (lf 12953575599)) (lf 7852564565) (lf 878297595318222876)) (node (node (lf 10773348921001831055364) (lf 129754385449028) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6376005711) (lf 1062952873400778812) (lf 6376005711) (lf 6376005711)) (lf 16175079617) (lf 1144021520621748288))) (node (node (node (lf 13758603405) (lf 8264852999531353325596) (lf 13758603405) (lf 13758603405)) (node (lf 12953460881) (lf 999920069864292360) (lf 12953460881) (lf 12953460881)) (lf 140202833862815) (lf 3350935)) (node (node (lf 12416458905) (lf 1008898683561574440) (lf 12416458905) (lf 12416458905)) (node (lf 67624059232283) (lf 8707655914397899292686) (lf 67624059232283) (lf 67624059232283)) (lf 1941613) (lf 3391859)) (node (node (lf 122606352326799) (lf 98417028759584) (lf 122606352326799) (lf 122606352326799)) (node (lf 11806208975238779568160) (lf 129753110380576) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 206716307161204) (lf 1026927928028200990)) (node (node (lf 15503515783) (lf 2023494) (lf 15503515783) (lf 15503515783)) (node (lf 64327672045637) (lf 120952453726278) (lf 64327672045637) (lf 64327672045637)) (lf 3178761) (lf 123158389522528)))) (node (node (node (node (lf 1597575) (lf 783712106733486108) (lf 1597575) (lf 1597575)) (node (lf 1548465) (lf 76971182751752) (lf 1548465) (lf 1548465)) (lf 1761433) (lf 3490073)) (node (node (lf 96767761850510) (lf 9371729701549977747484) (lf 96767761850510) (lf 96767761850510)) (node (lf 134702591025317) (lf 8191075021639542636556) (lf 134702591025317) (lf 134702591025317)) (lf 1843423) (lf 3211601)) (node (node (lf 51129237069837) (lf 7986610184) (lf 51129237069837) (lf 51129237069837)) (node (lf 11658900734477227950108) (lf 720660607472500762) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 958547) (lf 3441023)) (node (node (lf 10625756967207516225564) (lf 16577232932) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1459212463387459588) (lf 120957285662756) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16980599021) (lf 1035935128356700206))) (node (node (node (lf 1543577607) (lf 810740301567524904) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 10737680392) (lf 1433647) (lf 1433647)) (lf 16846119067) (lf 3375401)) (node (node (lf 954848893111255172) (lf 1008892086491807772) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 2023609) (lf 999876089399001100) (lf 2023609) (lf 2023609)) (lf 64328745918501) (lf 3244381)) (node (node (lf 10805813389) (lf 1112510063635562508) (lf 10805813389) (lf 10805813389)) (node (lf 1564735) (lf 1062934181703106586) (lf 1564735) (lf 1564735)) (lf 2056371) (lf 126456924602470)) (node (node (lf 8265006124671490523280) (lf 990895278289027123) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1695939) (lf 11811815472) (lf 1695939) (lf 1695939)) (lf 17114816735) (lf 1035935129162006586))) (node (node (node (lf 9740061028098481635332) (lf 1008923973939626070) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1369129474381430824) (lf 4698177544) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 9298154428528259072156) (lf 3408183)) (node (node (lf 7895918115861830975622) (lf 9297969753449839362088) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120705081) (lf 8707583856803861233678) (lf 8120705081) (lf 8120705081)) (lf 1974501) (lf 3539303)) (node (node (lf 17044242358287) (lf 84667764465690) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325087) (lf 990879885126303776) (lf 12819325087) (lf 12819325087)) (lf 16980549813) (lf 954870333855924252)) (node (node (lf 12148088997) (lf 12013142086) (lf 12148088997) (lf 12148088997)) (node (lf 6375989263) (lf 129754989428796) (lf 6375989263) (lf 6375989263)) (lf 139654084690112) (lf 1080980471888609364))) (node (node (node (lf 9961593105863866925062) (lf 9371657643955939688476) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8855301943827497287824) (lf 14898937864) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 9371954918371161194702) (lf 3522881)) (node (node (lf 50029859659795) (lf 9372080988917983051816) (lf 50029859659795) (lf 50029859659795)) (node (lf 12685107355) (lf 1062927584633323534) (lf 12685107355) (lf 12685107355)) (lf 1639371844329750628) (lf 3408249)) (node (node (lf 122608365592719) (lf 999897534305124384) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115691421857) (lf 96768029491236) (lf 106115691421857) (lf 106115691421857)) (lf 8523849851) (lf 1144021518340046878)) (node (node (lf 26940786663433) (lf 129750358917200) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531287651155091524) (lf 999920069864292422) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 3293449) (lf 1080989267981631588))))) (node (node (node (node (node (lf 286725) (lf 126456924405862) (lf 286725) (lf 286725)) (node (lf 10920724719606218145828) (lf 999920075568562268) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1810645) (lf 15838576710) (lf 1810645) (lf 1810645)) (lf 3260685)) (node (node (lf 927828394321764486) (lf 7822176177757792567324) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 417811) (lf 5903651734897633214476) (lf 417811) (lf 417811)) (lf 9371950412022486253726) (lf 3260741)) (node (node (lf 102815008792731) (lf 78068748238856) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026781) (lf 1062927584633339918) (lf 35738222026781) (lf 35738222026781)) (lf 16980517101) (lf 3539321)) (node (node (lf 8191210140077751713934) (lf 12013797408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559201) (lf 90164651655204) (lf 12953559201) (lf 12953559201)) (lf 17114833147) (lf 878307491728326696))) (node (node (node (lf 872488965) (lf 1008892088102420508) (lf 872488965) (lf 872488965)) (node (lf 1941669) (lf 78070023307272) (lf 1941669) (lf 1941669)) (lf 1794139) (lf 3277083)) (node (node (lf 1237139) (lf 9371783744745506291740) (lf 1237139) (lf 1237139)) (node (lf 466983) (lf 792710504929165324) (lf 466983) (lf 466983)) (lf 15101304993) (lf 3391829)) (node (node (lf 51131384569869) (lf 417800) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021021) (lf 8707601877799440515098) (lf 139100906021021) (lf 139100906021021)) (lf 811091) (lf 107212853870620)) (node (node (lf 106113677893785) (lf 96762392371248) (lf 106113677893785) (lf 106113677893785)) (node (lf 12027736550504384708614) (lf 96761721421872) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16980549853) (lf 1008913530995081268))) (node (node (node (lf 4764852231) (lf 864786795630952494) (lf 4764852231) (lf 4764852231)) (node (lf 1360121175480778766) (lf 999889283538255880) (lf 1360121175480778766) (lf 1360121175480778766)) (lf 68725987057693) (lf 3440943)) (node (node (lf 1677910035) (lf 9371972895929856196636) (lf 1677910035) (lf 1677910035)) (node (lf 1564823) (lf 1062926485121794060) (lf 1564823) (lf 1564823)) (lf 15906676963) (lf 3318163)) (node (node (lf 14832345229) (lf 806232303759261710) (lf 14832345229) (lf 14832345229)) (node (lf 4228341807) (lf 8707854079378573721626) (lf 4228341807) (lf 4228341807)) (lf 8389599349) (lf 878287699444989976)) (node (node (lf 1368227) (lf 1062952874139287612) (lf 1368227) (lf 1368227)) (node (lf 1925339) (lf 122057602613296) (lf 1925339) (lf 1925339)) (lf 17114833089) (lf 963877535526600768))) (node (node (node (lf 221195) (lf 1080989264559079524) (lf 221195) (lf 221195)) (node (lf 12953460911) (lf 122052099489800) (lf 12953460911) (lf 12953460911)) (lf 69825498701911) (lf 3391803)) (node (node (lf 1261038683667218440) (lf 9297996775047603634216) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12416622761) (lf 8707601871202370748430) (lf 12416622761) (lf 12416622761)) (lf 1925227) (lf 3309933)) (node (node (lf 86441664369572614550798358) (lf 738678303241830432) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1581121) (lf 999887084515278880) (lf 1581121) (lf 1581121)) (lf 991351) (lf 1080971123422527516)) (node (node (lf 3154452519) (lf 129749620408371) (lf 3154452519) (lf 3154452519)) (node (lf 184725470445649) (lf 120952453726276) (lf 184725470445649) (lf 184725470445649)) (lf 3252619) (lf 1080981571400237142)))) (node (node (node (node (lf 548871) (lf 1135039060579942512) (lf 548871) (lf 548871)) (node (lf 12416589993) (lf 14765416540) (lf 12416589993) (lf 12416589993)) (node (lf 52232641372183) (lf 1062971565098647632) (lf 52232641372183) (lf 52232641372183)) (lf 3211535)) (node (node (lf 88520417992845) (lf 9371702679952213475356) (lf 88520417992845) (lf 88520417992845)) (node (lf 1466515) (lf 8117261023746805940236) (lf 1466515) (lf 1466515)) (lf 53332689952801) (lf 3211591)) (node (node (lf 981886983818403986) (lf 98417296834568) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723570860061) (lf 9530114062) (lf 68723570860061) (lf 68723570860061)) (lf 62129722499121) (lf 3391869)) (node (node (lf 53330676293663) (lf 98417297096740) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953460897) (lf 999889283538534436) (lf 12953460897) (lf 12953460897)) (lf 2072701) (lf 92367030124555))) (node (node (node (lf 4630618117) (lf 1144000076923781148) (lf 4630618117) (lf 4630618117)) (node (lf 12685025445) (lf 9529573384) (lf 12685025445) (lf 12685025445)) (lf 8255135771) (lf 3440927)) (node (node (lf 12147957907) (lf 954848890963263516) (lf 12147957907) (lf 12147957907)) (node (lf 516135) (lf 846753700323491852) (lf 516135) (lf 516135)) (lf 7181475939) (lf 3408215)) (node (node (lf 103914654638235) (lf 1112473779751305228) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953559197) (lf 96767358402586) (lf 12953559197) (lf 12953559197)) (lf 2056437) (lf 107214464483380)) (node (node (lf 106113677861009) (lf 999895880608145456) (lf 106113677861009) (lf 106113677861009)) (node (lf 647179) (lf 11811717168) (lf 647179) (lf 647179)) (lf 16980353213) (lf 107214464286772))) (node (node (node (lf 10134610055) (lf 864793392700719162) (lf 10134610055) (lf 10134610055)) (node (lf 12819226767) (lf 96762392346632) (lf 12819226767) (lf 12819226767)) (lf 12839492372788973043740) (lf 3244337)) (node (node (lf 5838725143) (lf 1144000075715772444) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361316282518) (lf 129751768203276) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1892455) (lf 3391845)) (node (node (lf 1302559) (lf 9529876494) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 90170691190816) (lf 8523341871) (lf 8523341871)) (lf 8389566565) (lf 107212585238552)) (node (node (lf 55528894308389) (lf 12013142084) (lf 55528894308389) (lf 55528894308389)) (node (lf 15906480269) (lf 12617023548) (lf 15906480269) (lf 15906480269)) (lf 16980517089) (lf 1080971125838446656))) (node (node (node (lf 147336437276682) (lf 6862900449926877265948) (lf 147336437276682) (lf 147336437276682)) (node (lf 12953460905) (lf 122052099571720) (lf 12953460905) (lf 12953460905)) (lf 69825364418591) (lf 3178813)) (node (node (lf 12416458905) (lf 9371810772940340330536) (lf 12416458905) (lf 12416458905)) (node (lf 12416524441) (lf 792711605111881742) (lf 12416524441) (lf 12416524441)) (lf 16846266603) (lf 3457393)) (node (node (lf 122606352326811) (lf 1112492472791433248) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222010401) (lf 10738073632) (lf 35738222010401) (lf 35738222010401)) (lf 2089207) (lf 878304192522305566)) (node (node (lf 15503532199) (lf 573491) (lf 15503532199) (lf 15503532199)) (node (lf 14430150867) (lf 14764703812) (lf 14430150867) (lf 14430150867)) (lf 3358983) (lf 1026943873429831776)))) (node (node (node (node (lf 1597573) (lf 1134990678645768216) (lf 1597573) (lf 1597573)) (node (lf 1925295) (lf 15838666860) (lf 1925295) (lf 1925295)) (node (lf 1761493) (lf 122060555403356) (lf 1761493) (lf 1761493)) (lf 3358995)) (node (node (lf 87970662170764) (lf 8264925057125391384604) (lf 87970662170764) (lf 87970662170764)) (node (lf 11363716799950966136882) (lf 720652910891106316) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 15101321437) (lf 3195211)) (node (node (lf 33537319477275) (lf 12013043720) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570810909) (lf 129751902421006) (lf 68723570810909) (lf 68723570810909)) (lf 16175177905) (lf 3359103)) (node (node (lf 53330676293657) (lf 1112518861339328548) (lf 53330676293657) (lf 53330676293657)) (node (lf 581699) (lf 1062939679261327396) (lf 581699) (lf 581699)) (lf 14020088513050675347548) (lf 878307492130979886))) (node (node (node (lf 1351813) (lf 1134993977180651550) (lf 1351813) (lf 1351813)) (node (lf 15906349221) (lf 87965493886984) (lf 15906349221) (lf 15906349221)) (lf 14832853147) (lf 3326241)) (node (node (lf 14295670937) (lf 9298122869240100470812) (lf 14295670937) (lf 14295670937)) (node (lf 1564857) (lf 76970512121868) (lf 1564857) (lf 1564857)) (lf 59930162520133) (lf 3539287)) (node (node (lf 14832345243) (lf 1112492471449255948) (lf 14832345243) (lf 14832345243)) (node (lf 16980091061) (lf 990876586591420442) (lf 16980091061) (lf 16980091061)) (lf 2023651) (lf 117660831580246)) (node (node (lf 8265006124671624773784) (lf 103358656905267) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1679555) (lf 11811733552) (lf 1679555) (lf 1679555)) (lf 1720444884832141374) (lf 963877535123947578))) (node (node (node (lf 9740061028098481635332) (lf 1135012668878323776) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62125695688745) (lf 103358656905224) (lf 62125695688745) (lf 62125695688745)) (lf 8265136760400524181660) (lf 3424565)) (node (node (lf 10671546503) (lf 7084360464600666636328) (lf 10671546503) (lf 10671546503)) (node (lf 8120639541) (lf 6493974567954688507918) (lf 8120639541) (lf 8120639541)) (lf 1974503) (lf 3424615)) (node (node (lf 18144022421519) (lf 738675004706947098) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575583) (lf 846764695573987360) (lf 12953575583) (lf 12953575583)) (lf 7852564533) (lf 878300893853155356)) (node (node (lf 10773348927598900822020) (lf 557107) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436465167) (lf 12617039932) (lf 5436465167) (lf 5436465167)) (lf 139654890127584) (lf 1008922877850550356))) (node (node (node (lf 918820095555379332) (lf 8412426952121298173980) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174686353) (lf 1062970465587003400) (lf 16174686353) (lf 16174686353)) (lf 140202699612375) (lf 3375425)) (node (node (lf 1269787) (lf 9298167911833444024360) (lf 1269787) (lf 1269787)) (node (lf 11585104751533025091634) (lf 96766553096206) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 62129722712165) (lf 3473779)) (node (node (lf 122606218076311) (lf 990879885126164512) (lf 122606218076311) (lf 122606218076311)) (node (lf 11806208975238779502624) (lf 792723699068698660) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 1693419988264583224) (lf 1035935127282958366)) (node (node (lf 8486285992611741450374) (lf 120952453726259) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1531274456545771588) (lf 122052099571782) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 3211529) (lf 1135030264486920288)))) (node (node (node (node (lf 1335443) (lf 810733704497758236) (lf 1335443) (lf 1335443)) (node (lf 1450125) (lf 9395339272) (lf 1450125) (lf 1450125)) (lf 1843413) (lf 3522841)) (node (node (lf 96767761850508) (lf 8264979100320919928860) (lf 96767761850508) (lf 96767761850508)) (node (lf 12685058213) (lf 87970325725196) (lf 12685058213) (lf 12685058213)) (lf 15101321377) (lf 3244369)) (node (node (lf 51131384569883) (lf 16576544776) (lf 51131384569883) (lf 51131384569883)) (node (lf 11658900736126696718364) (lf 8117288053041151606810) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 958515) (lf 3473791)) (node (node (lf 106113677910173) (lf 846773490995847216) (lf 106113677910173) (lf 106113677910173)) (node (lf 1459221259480481796) (lf 8707863092075386617892) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16980599005) (lf 1080971124630487086))) (node (node (node (lf 2617319431) (lf 837761899331797032) (lf 2617319431) (lf 2617319431)) (node (lf 26941189316623) (lf 846766893925957640) (lf 26941189316623) (lf 26941189316623)) (lf 1810525) (lf 3408169)) (node (node (lf 954862087519273106) (lf 9298167905236374257692) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1564851) (lf 1062926485121712140) (lf 1564851) (lf 1564851)) (lf 59930162274341) (lf 3277149)) (node (node (lf 12684894365) (lf 9395658764) (lf 12684894365) (lf 12684894365)) (node (lf 4362592315) (lf 10335338522) (lf 4362592315) (lf 4362592315)) (lf 1859795) (lf 131954482741360)) (node (node (lf 2617548835) (lf 990895284127760444) (lf 2617548835) (lf 2617548835)) (node (lf 1794255) (lf 8191345257408394657840) (lf 1794255) (lf 1794255)) (lf 17114587327) (lf 1080971125435793466))) (node (node (node (lf 1188972293469052934) (lf 1144031962760986710) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1369155862660497448) (lf 120952453627912) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 9298167940976408625308) (lf 3424567)) (node (node (lf 1253401) (lf 9371756729744811786280) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 6493992582353198022670) (lf 3825541145) (lf 3825541145)) (lf 16175112361) (lf 3178861)) (node (node (lf 34636696870927) (lf 990890334647713818) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325179) (lf 1062937480237973536) (lf 17114325179) (lf 17114325179)) (lf 16443547861) (lf 963877533110681628)) (node (node (lf 15369314469) (lf 120958292295750) (lf 15369314469) (lf 15369314469)) (node (lf 14966972559) (lf 120952453644356) (lf 14966972559) (lf 14966972559)) (lf 138554573062336) (lf 1135023667417153620))) (node (node (node (lf 9961593105864873598986) (lf 6420223628153316507676) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1466419) (lf 15838576648) (lf 1466419) (lf 1466419)) (lf 8265145767599913156766) (lf 3547567)) (node (node (lf 85231410240267290920763402) (lf 1035945570093285462) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16845856923) (lf 9530015758) (lf 16845856923) (lf 16845856923)) (lf 1639378441600868458) (lf 3424633)) (node (node (lf 8191075032088930599054) (lf 1112511164489383968) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575601) (lf 846766894463025188) (lf 12953575601) (lf 12953575601)) (lf 8389615707) (lf 878297596123529256)) (node (node (lf 31339370061861) (lf 655411) (lf 31339370061861) (lf 31339370061861)) (node (lf 14832804051) (lf 1062970465587003462) (lf 14832804051) (lf 14832804051)) (lf 3326217) (lf 125357412778084))))) (node (node (node (node (node (lf 548869) (lf 1135033563021803622) (lf 548869) (lf 548869)) (node (lf 10920724719606218145800) (lf 1112511168515915868) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 2007253) (lf 999920069864292432) (lf 2007253) (lf 2007253)) (lf 3293453)) (node (node (lf 927837190414786694) (lf 8264898035527627112476) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1482931) (lf 6936669403027247153164) (lf 1482931) (lf 1482931)) (lf 1843297) (lf 3293509)) (node (node (lf 837756402579759250) (lf 84665818103816) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311931) (lf 9530032142) (lf 68723839311931) (lf 68723839311931)) (lf 16980484325) (lf 3187075)) (node (node (lf 1318945) (lf 792723697793630244) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 1062939679261229092) (lf 106115288670369) (lf 106115288670369)) (lf 16980598971) (lf 1026927928699289640))) (node (node (node (lf 2483101701) (lf 1080949682140479516) (lf 2483101701) (lf 2483101701)) (node (lf 1548429) (lf 78070694395912) (lf 1548429) (lf 1548429)) (lf 6376104027) (lf 3326235)) (node (node (lf 1269907) (lf 8265096193911231774748) (lf 1269907) (lf 1269907)) (node (lf 516147) (lf 792710505600253964) (lf 516147) (lf 516147)) (lf 1843361) (lf 3473749)) (node (node (lf 10478164998020239958042) (lf 1466376) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12953559221) (lf 792718201510559770) (lf 12953559221) (lf 12953559221)) (lf 679987) (lf 107212988088350)) (node (node (lf 106113677893777) (lf 135801497845808) (lf 106113677893777) (lf 106113677893777)) (node (lf 647235) (lf 96762392510512) (lf 647235) (lf 647235)) (lf 16980549821) (lf 1026927929504596020))) (node (node (node (lf 4764917767) (lf 1080959577745129518) (lf 4764917767) (lf 4764917767)) (node (lf 11879702671) (lf 11006148616) (lf 11879702671) (lf 11879702671)) (lf 68725718556701) (lf 3457327)) (node (node (lf 2080579607) (lf 1080949680529866780) (lf 2080579607) (lf 2080579607)) (node (lf 2023615) (lf 9395896332) (lf 2023615) (lf 2023615)) (lf 16443613413) (lf 3490145)) (node (node (lf 14832607389) (lf 738668407637180430) (lf 14832607389) (lf 14832607389)) (node (lf 4228341791) (lf 120956614574106) (lf 4228341791) (lf 4228341791)) (lf 8121131109) (lf 878300893584719896)) (node (node (lf 1859747) (lf 12616958003) (lf 1859747) (lf 1859747)) (node (lf 1053962173398220994) (lf 129754184122416) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 17114734817) (lf 1008913531800387648))) (node (node (node (lf 1155085) (lf 131951059992688) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 129749620408328) (lf 11879702673) (lf 11879702673)) (lf 53332690001951) (lf 3440955)) (node (node (lf 10805780631) (lf 9371783751342576058408) (lf 10805780631) (lf 10805780631)) (node (lf 12416622745) (lf 90169483231246) (lf 12416622745) (lf 12416622745)) (lf 7315742819) (lf 3342701)) (node (node (lf 86441664369572614550765582) (lf 792721498770374688) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738356260913) (lf 10737991712) (lf 35738356260913) (lf 35738356260913)) (lf 1040503) (lf 107212853674012)) (node (node (lf 6912548903) (lf 129754385449030) (lf 6912548903) (lf 6912548903)) (node (lf 5839167571) (lf 129749620490308) (lf 5839167571) (lf 5839167571)) (lf 3326211) (lf 117660831383638)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144046259834699888) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 828759099802173604) (lf 16577708126) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12618104422856248672278) (lf 14898937936) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244303)) (node (node (lf 97316511015053) (lf 6862972507520915324956) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482805) (lf 84671790792716) (lf 1482805) (lf 1482805)) (lf 53332555735073) (lf 3227975)) (node (node (lf 981886983952621714) (lf 103358119960584) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738221977629) (lf 8191345238716696985614) (lf 35738221977629) (lf 35738221977629)) (lf 202317723697200) (lf 3416479)) (node (node (lf 35736342732825) (lf 90165322604580) (lf 35736342732825) (lf 35736342732825)) (node (lf 7121298999747529801888) (lf 1062939679261245476) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 68727732019261) (lf 92367030345768))) (node (node (node (lf 4630814725) (lf 963857191340261406) (lf 4630814725) (lf 4630814725)) (node (lf 11879620749) (lf 738675003700232200) (lf 11879620749) (lf 11879620749)) (lf 14967087323) (lf 3490079)) (node (node (lf 12147990681) (lf 9298113862040845713436) (lf 12147990681) (lf 12147990681)) (node (lf 516119) (lf 846753700457709580) (lf 516119) (lf 516119)) (lf 7181492323) (lf 3424599)) (node (node (lf 121506840682651) (lf 806232303625043980) (lf 121506840682651) (lf 121506840682651)) (node (lf 16980123837) (lf 846761396904886298) (lf 16980123837) (lf 16980123837)) (lf 2007267) (lf 107214867136570)) (node (node (lf 123708011454617) (lf 11811577904) (lf 123708011454617) (lf 123708011454617)) (node (lf 876635) (lf 96762392526896) (lf 876635) (lf 876635)) (lf 139104664527069) (lf 1135014320561684532))) (node (node (node (lf 11208351879) (lf 1080966174814896186) (lf 11208351879) (lf 11208351879)) (node (lf 855780697969049742) (lf 990888681219162120) (lf 855780697969049742) (lf 855780697969049742)) (lf 123709890863261) (lf 3309873)) (node (node (lf 10671562903) (lf 9372080982320913285148) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 6051225688587089690638) (lf 1515577) (lf 1515577)) (lf 1612353544697692198) (lf 3457381)) (node (node (lf 18144022454295) (lf 12013649934) (lf 18144022454295) (lf 18144022454295)) (node (lf 8523341855) (lf 792721500716531744) (lf 8523341855) (lf 8523341855)) (lf 8389566549) (lf 1135014318682636312)) (node (node (lf 10773132748219717271556) (lf 120952453627955) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1695823) (lf 990895278289109052) (lf 1695823) (lf 1695823)) (lf 16980517057) (lf 107215269593152))) (node (node (node (lf 1206980094170578948) (lf 7822131141761518780444) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11879653521) (lf 129749620490248) (lf 11879653521) (lf 11879653521)) (lf 105784551419033653416149022) (lf 3277117)) (node (node (lf 1319065) (lf 8265096200508301541416) (lf 1319065) (lf 1319065)) (node (lf 1531963) (lf 8117360104038119899150) (lf 1531963) (lf 1531963)) (lf 1941739) (lf 3482023)) (node (node (lf 88521357582479) (lf 98417028661280) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738221944865) (lf 8707854082677108604960) (lf 35738221944865) (lf 35738221944865)) (lf 2023655) (lf 963877533244899358)) (node (node (lf 15503515811) (lf 1466438) (lf 15503515811) (lf 15503515811)) (node (lf 1744981) (lf 14898937924) (lf 1744981) (lf 1744981)) (lf 3383707) (lf 1035951072684589152)))) (node (node (node (node (lf 1204359) (lf 711654512695427100) (lf 1204359) (lf 1204359)) (node (lf 128655344124066) (lf 16577822828) (lf 128655344124066) (lf 128655344124066)) (node (lf 1843415) (lf 129757136912476) (lf 1843415) (lf 1843415)) (lf 3375385)) (node (node (lf 96766755192972) (lf 8412499009715336232988) (lf 96766755192972) (lf 96766755192972)) (node (lf 11363716797751741530148) (lf 720652911562194956) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 15101321437) (lf 3342667)) (node (node (lf 51129505521691) (lf 5369126920) (lf 51129505521691) (lf 51129505521691)) (node (lf 11658630518499585720348) (lf 6936696432321592819738) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 1974449) (lf 3383707)) (node (node (lf 10625612834976808796184) (lf 11006271524) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1728707) (lf 11006509092) (lf 1728707) (lf 1728707)) (lf 14020088513050675347516) (lf 1008913530592428078))) (node (node (node (lf 1105927) (lf 1144001176435408926) (lf 1105927) (lf 1105927)) (node (lf 15906152589) (lf 87966299193352) (lf 15906152589) (lf 15906152589)) (lf 16846151899) (lf 3195173)) (node (node (lf 14295670941) (lf 9371909845535072895004) (lf 14295670941) (lf 14295670941)) (node (lf 1515687) (lf 1062926485121695756) (lf 1515687) (lf 1515687)) (lf 55531981545509) (lf 3178845)) (node (node (lf 121506572230797) (lf 98415686582284) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091037) (lf 10335322138) (lf 16980091037) (lf 16980091037)) (lf 2056419) (lf 123158389719136)) (node (node (lf 8265006124671624773776) (lf 103366106054716) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1794253) (lf 990888681219424304) (lf 1794253) (lf 1794253)) (lf 1720444884563509310) (lf 1008913531397734458))) (node (node (node (lf 1188963496369373188) (lf 1008922874427998292) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 62126769446959) (lf 103358791122952) (lf 62126769446959) (lf 62126769446959)) (lf 9298167940976811344028) (lf 3506485)) (node (node (lf 14429708439) (lf 8264952085320225423400) (lf 14429708439) (lf 14429708439)) (node (lf 4362543145) (lf 720654010402734094) (lf 4362543145) (lf 4362543145)) (lf 16175128745) (lf 3457383)) (node (node (lf 34636831121423) (lf 792718200235491354) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114341567) (lf 8117414157129253093408) (lf 17114341567) (lf 17114341567)) (lf 16980549861) (lf 878304192388087836)) (node (node (lf 10773348927599102173188) (lf 1466436) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 6375989319) (lf 12617121852) (lf 6375989319) (lf 6375989319)) (lf 139654890127552) (lf 1026937276360065108))) (node (node (node (lf 1171471) (lf 711654511084814364) (lf 1171471) (lf 1171471)) (node (lf 106114751733905) (lf 14764703752) (lf 106114751733905) (lf 106114751733905)) (lf 140202699612319) (lf 3408193)) (node (node (lf 17044376608787) (lf 1134999473396580392) (lf 17044376608787) (lf 17044376608787)) (node (lf 94905178124558541550665754) (lf 846754799969337358) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 68727060930667) (lf 3252619)) (node (node (lf 122606218076303) (lf 990890335050367008) (lf 122606218076303) (lf 122606218076303)) (node (lf 11806208975238511067168) (lf 792723699739787300) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 206716307161144) (lf 1080971123556745246)) (node (node (lf 1384489) (lf 135804584968272) (lf 1384489) (lf 1384489)) (node (lf 1531287651155091538) (lf 129749620490310) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 3227913) (lf 1144037463741677664)))) (node (node (node (node (lf 1597587) (lf 837755302262030364) (lf 1597587) (lf 1597587)) (node (lf 1941681) (lf 738668406630367240) (lf 1941681) (lf 1941681)) (lf 1745049) (lf 3162395)) (node (node (lf 1204243) (lf 8412553052910864777244) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 738667309266403340) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15101321377) (lf 3260753)) (node (node (lf 33537319477261) (lf 120952453488648) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953559227) (lf 8707583863400931000346) (lf 12953559227) (lf 12953559227)) (lf 1007715) (lf 3539327)) (node (node (lf 88521357598865) (lf 96761721282608) (lf 88521357598865) (lf 88521357598865)) (node (lf 12027736550504854511682) (lf 122056797306916) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16980598973) (lf 1135014320159031342))) (node (node (node (lf 4764803079) (lf 864783497096069160) (lf 4764803079) (lf 4764803079)) (node (lf 34637904994319) (lf 90164517175304) (lf 34637904994319) (lf 34637904994319)) (lf 53332555817045) (lf 3424553)) (node (node (lf 954862087250788484) (lf 9371954881531346681884) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1466535) (lf 9395814412) (lf 1466535) (lf 1466535)) (lf 64328208785445) (lf 3293533)) (node (node (lf 14832378013) (lf 12013633548) (lf 14832378013) (lf 14832378013)) (node (lf 4362592303) (lf 990876586591518746) (lf 4362592303) (lf 4362592303)) (lf 1859763) (lf 13087408248)) (node (node (lf 6644080675) (lf 1112510066856788028) (lf 6644080675) (lf 6644080675)) (node (lf 1925327) (lf 8707854091473201627184) (lf 1925327) (lf 1925327)) (lf 1148555360443547838) (lf 107214866939962))) (node (node (node (lf 1188972293469052932) (lf 1080987065535823968) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1369155863667154990) (lf 129749620391944) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 1826911) (lf 3473719)) (node (node (lf 18143619768329) (lf 7084387486198430908456) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120639529) (lf 6936714440123032567822) (lf 8120639529) (lf 8120639529)) (lf 1876137) (lf 3195245)) (node (node (lf 52228882915343) (lf 999883785980239898) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 10737975328) (lf 12819226783) (lf 12819226783)) (lf 16443547829) (lf 1008913529384468508)) (node (node (lf 125906229469349) (lf 122052099489843) (lf 125906229469349) (lf 125906229469349)) (node (lf 184724396580942) (lf 122052099489860) (lf 184724396580942) (lf 184724396580942)) (lf 3162371) (lf 1144030866671910996))) (node (node (node (lf 96217938927759) (lf 6641584557038233780252) (lf 96217938927759) (lf 96217938927759)) (node (lf 434227) (lf 639588117598289932) (lf 434227) (lf 434227)) (lf 9371954918371161194654) (lf 3178821)) (node (node (lf 85232590831888008332066826) (lf 98417029079072) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227824150620029082) (lf 78070694854670) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1639378441399517284) (lf 3449251)) (node (node (lf 8191210140627843104918) (lf 1062937480237834272) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575585) (lf 846766894597242916) (lf 12953575585) (lf 12953575585)) (lf 8389615675) (lf 878304193193394216)) (node (node (lf 26940786647049) (lf 1466448) (lf 26940786647049) (lf 26940786647049)) (node (lf 1745107) (lf 14764703814) (lf 1745107) (lf 1745107)) (lf 3178765) (lf 1135032463510175844))))))
set_option maxRecDepth 524288 in
private def p20886 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16342178497089f1014229429985320f545fc429997a2320422782991809113e5128ad7023e29fa14cc683076e163414c882716ce0f3c1b788210ba6172422b841508f50a66583844f19a62d9c1b783cf075a0eac55f89ef17c601b430386c50dca193c27d825f04c212cc25e823b03ee2e44044808702f605e40088019009e078c14c82cc9903094404e4bd199ea2fe2352cc810d492f3e21c810a96cb071c10b4b6387321502598ca6903fe2e42568c12b15a201d258dc2eb071d2bde66581b895a30edc08446838d062fe2557c36504bd2a561d683ab180a2afc6188bfe951303bc0dc4a578872043a512ca2502ee2a2458d8119152928960888a25152a338c5444a258222047c092811916c633ac58d466f8dd219ba370c6730c111a0e1d583d519ba295c5828af709fa1b9436286070dc61ba435e86e10dee1a0c36f87090bea1b74383861f07aa0f4c58183a7155e2b5c0b68ad1166229fc5b28111023a2c0424c842f0796115457c83ef144a00a41cd4b6587aa0f4c581816d15a205341d683a901fe027c0018009027600c455d8b01144a0ea42268b5587de02ec06e805696630eb408c806c955f0f5437186e90d7a33b458086e50d8a181c5328a7f07a62aec5814a65875a339252bccdd07a6295c0b98c0294af33741e98a6517a22f4c5aa81771662295c1d584fd0dc61ba435e83d317a2339c5578b65022e2f3a5b2c3d317a22d945e7cabb179d2d961d4848f08952aee21783cb028a125c6744a6587a632945328ca507a62d94670836f0dbe1c2432582611802339c0ff8abb04462e3267dc6e90c652a2608f81151511329666e814d02ee3292679c7090d7133a62028454994b0eb41d583a9180a2d9c6798b3d09fa0dbc08a8ca50dba1b7c55f87070e12187c31880ff032e027c06e8145006233a266ec3d519ba2c1a676c3a919d933765ea8a6907a633746014cf98daa1bfc38d4cdd99ba0f3c24f8cf9011a0214027804d13e627bc665813b036d33e66028ce7157d33de0468cdf0022021266eccdd14d133d61e98c0299db123c6764cf387560ea46028bff09fa123c09186e318a2112a66ecb6719ba0dbc1d58c0509fa1b7c384864b04c207fc678c2231721337612883cf16ce0dbc66e87090c96097c11d8cef813a022266cc42f19b133b6091844a99d7029c6384ce9880a02ea673c02519ad339608f806c99c7029c21c810899c30eac27e8c0099bf0f2c046814300e9337630086df075613f45338abd19b700946234cd9892a120266bc3ab199112162b8856d090933561d683a7090e115c66083ef193d334e1db83b319a315c42b6847a999f009402c4c5985f6042a194c0bb065202fa312c6e90c49051e202814708ad032e0808103019631640b34ccd8382085a2cfc59f0b4e1502652c6dd0dca1c1c362861f0c0e3292664ccc9188d30c62c9812509fa30c403646bf89fa120c35f4ccb86fe0e2c1664cc9986213f2663c1ff039d3316202842299871b143274cc187a22f8a65fc17308f9327e0168c9e98970f24625416f82de05c41664c1b83ce306a65ec48f07c9120e36286e488ff120c1de847e997715ec2dac5670b6932e615c82b5030932de24c84588d2f1a5c1d84cb58d021a6a659c02d1963311c1ef8caf8c1219cc3514c8d988e180c02c85f78dee17da38acc8d0e2932b638486de85ef0a0417b4cab8e2e1c52654c42b02be03fa653cc9d188d3296034800301fd328e30686818e121a02650cc350bfd327e034839b193b182433986888c1f1a3c37b860e993715a460d46558dfe1952331c7170cc5326626285408303060414a4c9787fa1502162c56505aa0b1264ac0ef0171324e05a84548d5715942a48c2f0aea32343554c3b840a0ac461d863a98b30ac462c862c852b09fc14a4c918e1e1a92647cc8901c9323638b86f8990f0b7c2b28c868c831bbc3204c8b8cf21bf637f86fc991317a43814c87840e15d4642c6410dde1c02162c5750526060632986fa82fb05f416281808cf71c2431845eb8bd619ea641c6b10daf1bbc36b4c818e1e1862378c61701c517be2f786f10a5131fe33b86538e1e194a32cc5ef0cb20ac231fc6ff0c7d1b4638b86d08ddb038c1588c3b0c2d186e37786ec8bd317a430d4c7d851215b42c48540853f0a1c14f4c7b8afe0bd614082f498f31b4438b861698ef1b4438b863a98eb1c5c3554c73894603bc09f81ba98e310d408448839106235418488de98df15642d94c6d856230ec33a4c6b82da31a6053810898cf04ec632c03100e9318e1c4837d059931863708c5f8dee1a0a62ec3cb0062051403a4c5b8c8a316637f865c8c8f0ba417681b88487159c1a685b704861c74377864698af00ac623825d18ab1804384864a8bcb311c30185e50d060e72629c60518a31ba435e4c4f872612f41ce4c4d872612f4017839c989713bc1e34c498d0e18e63628638988f01840354c45805e310e0ff8c41807e016261fc06300f530f638786f28d171c1c3454c3b8e2e196261cc04500f530de2ff860b8e0e182a61ac7070c3d30ce31087090c1930c637286c50c0d1b1e36486c6985f0f9c2074c2d86ba162417f4c2b868206341bb4c298ada309e0f884d0984b07a41204c2389561302610c26f183f01c411c420d841a082416648fd8ad215ac47e4c1d85a20c0c1b84c1b8956133a2b9c5650ae5) (ReplayFast.packedGroup 6 0x9430386010d8a1c2437286710bea13fc2598c4103ee09640ff831d172e0a3c01a8cb6889b017c1e88a8c8633066c33d844a85df1c2431042b789361b7c1e8805f182202ac6058b6d02460dbc2c989ff1406142c1288c8114e200fc226814d02f605dc03f8b4306320bbc23a83ff0bf2176c1c782b705d2134427185570446132a313c3ad0752102417f8673082a189c05f809f01fd17e60a684790b7631bc21180dd17d2065c01486330bf2015a1ffc5dd0baa0e3c23c85bb05d6108c1ff84070a8111d62788b64889b1b7c1e880ab181630442c9805f190229c454c8437089a16cc637855b01e22abc23f40f193fe280c1e784750b7a108c07880e9059a013c125808a8cf719ec35c444d87a22db4091850b04a20ea42ee85d506ae11d41c782eb08460fbc2268a910bf21af254cc3d100be30441e7848108fa16f42dd8409153216cc637855b155f106c018807101852a6601f83d10a1609442ee838f05d20bfc33985fd15232fa46228ac285ff0eac1d386e70d220bfa36fca8d00bd10060fb825a81570f3c2178401093205cc23e8409011a017c28583ad07560e9c54683d114e22b1c608803f004a01ac30386090c021b1433987090dca1a442fa8c4103ee07fc5cb80ab0b1a0bfe27f84b30dbe138a055c3cf085e0f444ff849902e6121417f812f0212005c055808b04962b5a17fc499079e10bc1e889ff02e612042dd85bd05fe07045488b31034e1772548c3cf085e0f444ff849902e611f424283b9042e092c2088ad68803320402f8a8d07a2280c4ff8497079610bc1e78ca50b4a16740a28400951b30142868bf894cb10e40bb8a64950f2a345488a87022e2ac2546ca8d022604845994a8d96ae046c58b4a858bea2a063848600937b26f44df82cc94ff0a2461646e98342176a342c6bd0dd21a12532c109002e021210ac215078d09161aa824503052896144835b05fd1b8e371811f022a048c54646e38dc6049408e8a848dc72a6408c8b1c8dbf13341d246d585120bfa122c2b9071d032e1b7825e80bf017c1e88bd700be0f641e880cb161903ce09d8a7e8197091402f83d707a21b541e7805f07a20914065808d19ee03cc0428011002e2b44605811d168503ce122805f07ae0f4407986d582e6303a079c2450196017c1e880f28ca31bfc36a40f3879e02340428089047601340278cf707560ea460889ff1406302c2c984fd0dbe1b8c38486e90c961af42258487049a0b3455780f30371032e12280cb00bd0fb608883ed158204746718a8a87db044408c812516d10a6e339865081970f5c1e883ad075630445638c0f02e630c460580cb0222046453240cb87560f446088ac7079e0f5c607817314e2009462386070d8a1b9427d84b30c021c242fa85ff0e0e187c338864f19ce0eb46188c0b19b216ec2de842f093211f42c68a0313fe032c12f8261047607dc0ff808b172e004400c804f009a078c51282cd0536114c54a83ed0a81032e1eb83d1181e126401f89fd1402061c1ec83ad07520d941b5830706ce2a0406581fb00aa037409f81b495032d0c0978a648de7125422c424580be09141e88bd68d071bcc2944319875a0ea418c424580be09141e88c10848b0914341805f16162a025c9c0310262029c0604b6999c62cfa585c3d106de0eac6058a710b2613f436f87090c9609840ff8ac384462e5a540c05f07a22db2122c68300be0f5c1e883ad075609146038ac318623032122c68300be0f641e883ad075609145408b0918622c2a122c05f07a20f643418b6906de09441e7824500be0f443418b928c5f1b243174b93875a0eac6058c31158d2da61d683ab16d62da46188a9694cb33ac5a1468389421a0a4fcc22317250c6618c8101186a19b2122c9f913f62b1453286070d8a193c12f823b19de05340bb824516811a0e02f83d10d063042122c11506de0eb41d48a650c0e17fc30086c50e0e1c24327861f0c62097c13080ff0202065c0f2834501420b741588c5b04891a0e02f868315763352200c45508022a542a0468380be0eac34184fd0dca1b143038cd387a22db45328ac68d07334c2c6805f0d0633561eb83d1181d334e02f8cd30b1a0f5c1e88c0f085e113a669c3d1158e0f441d58b6d17d20dbc08f8a650c0e1b14372864f0ce213ec12f8261096612f411d81f719a62e5a2fcc6e90bf10a660bb8ce280bf0a645ea405d80be000402e4cd3838200d451246af8dfe1aba65bc1c103c52a561cc84f1078d1a0e1e5842f15290a663418299180a164c5ff4b31885e32da14cc2990d060f2c2c6814509422cc231ac6730c69329621783cb092e2a560a2845885330a6454a49ed86de066a14cc683053227b42c684a5027e2cc6202845c93db27b45e84ad7999617724f6c29913da2fe253fc0ef036527b660283d5160e1a0c24c83b70b1a2afc4f68111080a115a4f6c3cf02e629a41d683ab00da181c36286e50c9e19c427d84b313da097c130823b03ee022c0088019166228961dc81e3051e0c5c177821693db0eb403686010e1217d42ff87070c3e182433986a3079e05cc341845f0b1a0dac1838367144a022c01b802513da07ec02c4a25875a01b42ff87070c3e182433986a30c0e1b14327845f047609740fd89ed87aa0edc0c383ad075227b44f880cb167a0f940978cd485330a645e8482785c60e3a14cc6830532)) (q (ReplayFast.packedGroup 6 0x74e1ce86870d1218e415b81d3197f002c02c4c77805231da65bc5870da932a662481d2994b0adc02c4c9f8936108a64cc179010931de62284bd089931861d3870498b701141ec807896ab00a45aa839a9897088c21d4c4180e202ea61ec1e1053d30ee1e5813700e930e616a857498630d6c0864c2f8c02165a616c42f1895309e09a8c1d814e043260dc5f517a72a0433e4bd187460e941eb840e96d312142714b65809a013c16646a787ce12ac1fb84c10c2a1a9a5abc1e70632191a599c3e7081e0fdc64886ac8c2310a40a8861101fd2c760708b17874e1ad2332c1350cc92c2e1ed815900f12b5e02283d902a2044c561c079186e01ba560c03900ad11de548806e838f071c23b4ab1894616a422c4aaf89da134254cc0b90ac202ea54ac40501792a4664e839c89db18345408c4689d713b42758540887702e405d8561053d030e06181ce85fb10ec17e810c951b0f6c335470987b61c22532c1ff0e1f1c3c03540c3851e02f606180130179280e0ff89fd99b62a1466748fd807e00942ff86030d1617dc62f83a300d60e741cd84ab03ce133c2a988158da617f4260469582d61a5238bcc450e1f2a1466d470d9502336a384c15f00f11c1e61b84d08dff16a428446f7894e177237ac5130a111bbe2c685088dcb17742ed858509211b7e1ae858909211b3e2638c988a53130430a852885631b5c15846cd810a013416646cb8852040a364c6e100dd1b16540806e8d871a2c2f946bd8062030206ac0d101aa008a312c60b00f11846312861100f11ae625184588d6703bc25381b2889b11341ce46a98c121b4a34ac12918d104062148100875f13f41d7844a8d2704a4332468f82c20e9a341c5df0e3519f6012806e8ce7091c13d4671807201e2076c0e701da0b32335c039187d199605380ba8cc3057c324865f801201e232ec0390bfe182c61f43ad804a0eb232dc061193d179601685e485d70f44175464f87a20f82162c54b05890ffe1c983fe8c93019465446478ad2306a267c569099d0e6e1c9839a873b0e4c1ce42f985020be2207c56b081d16de2b58c2e8aef15942bb45758aca15d22b3c5670b6d16e62b385b881fb019407e410380ca040a080c06502010e7e1ca839e874b0e541d243a3872a0e8a07fc06501fd01f6031807c852709fc149429784fe0a5a03cc06300f10e861ca83a08c6f0cf460e406d80c201b2037c06100dd01ce039863387a233d2318c67d0cd518ae33e86488c3b19f430e45df8dfe177a2dec6ff0b7914be339852e8c2719cc30943b18e120ec2007c709001d18a638486368c4f1b2435946218d921aa230fc6c90c51185637786ce8c131c3c34146018e1e1c322fec70f0d9917e6387866481471c5c051404b8e2e012a2f8c7170c5517b6362867089ff1bdc27f45e78dee1a3a2f0c7070bc113ee38384fa8bc71c1c36145298dea14a21d8c6950761178634983b08563197c15845df8cba0ac22dfc65b0561028e30a80a2809717b402545bd8be2012a007c5e1001d14be2f3800e89ff178c00744fb8bbe003a268c3d900c630e2258c34d197512462b685be890b15bc2684477873212c2209c571082511d62b288fc889b1a042fa44338a2e176a050c43301410ef61d983bd08a910de06e842288030f742178499197d01ee0228063072a17d4306868d00ae016403c807b074203241a581e507590ffe01684bd0bc90fb603185f50c1a015c03c80dd029a06ca175c06105d50eb6667805705ba30ea120c2b10cba1bfc3228240863331dc10242ff98c213ea034c02d00d10bae0128068856f19cc2fe406987c21a6c5408068842b164c225406b807e333a008c01100d62f5a0cbc2b10a5230f432d406b80be0f442868bd28023017c008806b00e505ee2ab85b281e30b8c17580b88157301c2c98c0c814310c42a0407397a20f5c607406b87a20f4c2868c0080230f3c055801102e60214026804f0112017c226806b093e017c28589ff1406332c2ed849f0b7a16ec1668ad70c8e16cc2978557184e138a035c49f079e05cc042804d009e00dc28583ad085e33dc66c847d090a2a342de840914e227fc6088ac7004a0b3403586470c122b5c339858d05fd004622680a10156017c28583a9151a302c5b68c1102460dbc2c98197002205340398487063101ce02f8a8d02ee2d0c0bd814d1822142c12883cf14e200fc03980310baa176c1c782eb05c60ba4313847b084610dc637407388ee2db44ff8a0304a20f3c01f85f910560ffc0398a9480232db41b78c0b16da30442c98123079e126c042804d009e004400b808913fe280c12682cd056e03c42ed848105d60b8c21b8c6f017d03c624d83cf010a006c04485bb18de1714078882100e6085215bc86110aa20d4175818b1029065e6058b6d024611d2050c6df089a02ac02f83cf16da30440508111022a29945a140a1856e05dc5a1814d08be31745b6836f075a0ea466985ff0c021c1c384861f0bea18c408080ff032e066c1788003014229c44fe8a01087a0384620849103f61b2c1d3c2b10cfa198215bcb6d06de125c217850b079e0224042847d0476006c01b8409056e0e9c66983cb04290e9e30386090d8a19cc327840105fd0ade53883a70b1a13e46528ac7004a17945f440ab856e02340b980ab00be11341f68a8d08eb0eb41d58c0b18222b1c538859300da) (q (ReplayFast.packedGroup 6 0x15c406b82cc9bef047c09089ba995300bc6544c4f87b6313a308c1170c2136f612c8dbc9beb0f446734d2585c23492663c027198d36e62a3857481470a1405142c584fe0b12149c2d505252b460468ad088bb0f6422e4dad869236b26cbc54b1b2d34a61a48d2885ff0bfc1ce44f1865636e20e3c4f1038d25362fd894c9be732d41f04cef879233ba65accb5073934d60168d34893312641408c2d090229fc09f87569be3044c08c89689b5f0d4c1274d35988e181c31c81d49943046c69a8ca1050a0a0436544ff850a0a0c01684ff1a65275624c845483ab0a0c13f802b03a9196e1c9865a932f0f541c98063050a0a0c01c802907c214bc35145fb80c617ec4d78925007227544cb4ceb826a33aa4cbc21d127917ee6d78223132e249401c802703fe331c31c85fb00b136be031893d124a00e44eac0251b5e0e4c4ea4cc7850609fc6634def850609fc01581ce9bdb0a0413f811f1bd936be14282831b5d37b61b783169bd700fc6b24de987a21a126f3ca8500b90fb601c83ec875b0d2c0f280c70759379605680229bc70f4c24483de9bb30f4c6ec4b9380722c2a5b1c39716c5116e1e581450062029c21a8b930176116c6f0c55b05ce088c14f4ddf814e2d526eec395084e0f5c2f04c6b887231aa6edc67f0d12317c30582b70d3a30fc02c825507c134361e58d0c995332a41ce4dd9891a0f7a6ebc0a7021d37561ea8ce69ba70f6c03c4ca5994a1a226e8c0a7020d2a1e2bf85988aab155414a46e38dc62a1a6e7c4671b0d37360f48c9a9b97151c6e4c2df0ae9371e1708d6c9b8b0b7c2bb4dab869236aa227c4a1089d370e06b81849b8303240714dbf8cc631ea6dec2d71a13152c6844dbb8a8a15d2149c54b052536e61718db78ab60a7a6dac57b0b711896312867c9b6715d46d8c5990c021bea68fc5451a3d36be27f8c469b5b16042dc4c1b804a00e460d80589b57160423485b89b5301bc18d866f8cde18126d3c63f040934c639b802295a305ac0958ad100ea005c1d9808485f710d417d4c59886a04e462c4133826634c201ec03b007936960988c6487c7123c1f14da1807e368432740418082055403c4cf799ee015a6d1c3d500720f846d0cce500b1367e09189ec9b3b04cc14c4c5398a601b26cdc4891b330f4c1f14cc199820f82688c3d11a21365e16a82969b2b0a041a383a69b27055c3384d3b87b234ea6c8c429022e03fa6c7c1230916109c10a4d8d80520e6a6c5c02d0735350e25584e90d52326a69dc68b0c16011469d80790812350a342c03f074511261cd868508911b26090844b0d921b02671c42f07f70f2467143f587f6146c1fa4d8985a6038a6c3c0cd0b6d35fe0128d7e9a1b04dc6864d858cc217fa21bc409086d360e01c83d50bfe180c30585f7187e01e402c8d65018e0d2c0f282dd0dd9360608c86609aff00e41ea8cff99fe015a01ec03d0cb135f61028c850ae934ae14b86531a5535ee1f383f69a571bec6954d79822634ca6bbc5fd0df535d601a80bf003a078a6b9c33d18c135c61ec8d3a9adf0f541ef4d6d8a9215d26b5c03919ee01626b4c029089a35926b3c385036d18ae31586da9acb00a402b4d63805a311a6b0c3d5187d1af6143828d0d79357e01480271319198661a860b07b61982624c39d1892075a262c4c5014135762b884229ab700b423b40d381a6008a6acc40508ad355e05085a50806115a6aac4030141354e1ea83e09873152c61c46eb8dfa1baa6a8c6630e15329e0168ca70735353e0138d4d807201626a5c11900d9352601c8cd299c300fc6694c3384be017c6618ce08c9330cc3244d478a1a0f8a6a2c4f70bc1189601c86250bfd350e0a6847c9a83109c1e983b09a7f180c5408c5f0d360e6c1ef83ef090e115a22ec0450745115e22b83b708b934f6089806c9a0300b46804d3b808a0e8269cc4a7070a06ea2dfc03f0741056e01483930852019434d86990d3a1a041d8860b0bee0e6c27384e900f2015c02c83f307e218240ad815d05ba07942df4d37996a0e6a69ac11b1a6700b40374d31814e0bee17d810c9a5f151c2b94d2d869a16d22f2c3930bc934ae2a585749a53160417b46d586a21b52693c54f05b20c4414a4d258a92038c64485749a470d0c1b94d21820a289268fc2db0aea322c1b94d1d894e108a68dc3ab0d3a0f8268cc50d0c9d334e1ea83e10c2630fa627c06302be10ac669807896af180c5408c5f189e2d5c1ce4d178056311a634c3df03f203246344d158bce193a689c3630921338e2508ce298d31224357c50f0dd6194632886af1863133c292840e96af00fc2fa868d00ae01641d182dd16ad18f66188c688983081431e84c09a2300fc01483930bea1a3434d805707420f7c06f848d032201bc32d86031666317c2a9839c9a1f02440b981b89a1b10d422a463d8bfa18f2685c3c508a934262ba8c8b06e113ae1fe840309d5341e21c813118d134166818caf19cd340e0128d01824201ba67fcce507bd33f621a810c99ef18942f94c6b825231aa27fc4ff0c0533d61ee8173010933be2d484a508b20f142844ced871a06ea674c3d519d20f7a309c6130d4533a634c860b0ce1339e24783de99cb0adc3514ce38b52114a2f3c5e70d39338635083e099bb32bc6234cd988520ec266ac4390305334e3098696994700a41ec867119460e7261ec55f1879) (ReplayFast.packedGroup 6 0x142c27140a1805207240508a0b1bea1a6c34c869d0d021a2c2fb8d8d073a154c37a40a18ada0b1c15d843d046619ec1c7850b0942176a02ec6d904460174050850d0a3a030c65e8b9a8187147434d8145091e33cc656850d075e030a0a2c51d1735030e1138b82815316dc64186468143028460b8df51809028634e85f712023114602405d84460174286851d014234646ec83e107962e3400881490ddd028636c869b0d0236341f786a30c6a017428e8223157602845c6842b091a089c59180a916fd0286014869b0d020e742598d8d07de1a6434583d10d0a13341e581450d7a071c050405d84461b6402e8dd90e210176014869b0d3a1a8c31486810bee18d46c683ef0e1607fc02e805901ba002c0a280c28e1710ac1138b2517021c2c55d8b9c920b32fc0e7490180521a6c340839d1b1a154c34e85f70d321a2c48046ef8b5a1bba480c6f5171d205625084378b7e10dc6f5467b87a219ea35cc03f0d711c4655d8c188143101425080a08e17123405446f587a200fc34280590de707ec35f46ef885e1bca36cc22314fa147452343af8b26048c1d741318262307235fc4ab102a133a24cc49915551ae61e880290d361a6434e86810d1617dc6c6839d0d0a16fc02c855303ce0f9c6a1449989322b3428e8aa08d2b372c313c6d70e011476286851c89332a7450e8acd00521a5434d8681073a36342a9869d0bee1a64345850d128224f455f83d11b421a142df8deb0cf607ec32383e701be1b646a182210c4e2acc24c840e8d2b346455f467b8052193c6d0869b0d3207ec340868b07360e7434285bf0aa6326c6bd86218c421b6217fc50d044619ec1d582ff133519ee28683e10d361a04626899a8cdf1a1c24185008be30d542dec32d071d16be18882c485ff00bc25e82fe8b430f4460240cf819e0b32054c1530151148e36f82168a3b313401784bd18be346c17f40a9822a27b2052c0a50152104a22dc40508b5140e1e182168143028422a44999b1e164c35f4479814e04c405d43c789420f1a0b3c06502cd11ce21c8dd68857128468644118446291a1e7c1230916363c33d89ec81430f1c2d280a0878f11646aa8456875310d461342ab9bae052a026c04d1931042e0b5810a82e301bc64e839a81070244124817101050aa61e88a68854f00b4150ccdd07c105e62398479084503a602681790822029407480da83ab0f2428483c508a5066665a8dd882d30f4c0b3c42b0bc103f614682890219012e01680fd188e181c31c85fb009608944a38cc7120903f602585fb043e252a025c229005a311c303863902d2012c48b8cc7044a263a025c04b0b5200b46238a810d360e4c0308283050a17fc27d8c350c0e17b431c804b079210f42fd82ab0a460aa4153851d050209fc2798199030e0754150831b062e1654388870b0be20ea407e822512aa331c6f785bd04b2193a07ec10301fa10ac0b343a9825e1ae2150c199009604fc15041d5833200b4623804b0792044459882a102321ae40ea895e8543066402583c9166200b462389c103ab0f4c69f4199805a311c30385ed00960f24277822512ca34d425986f482d308a40258169043e0a820b4c02d188e181c2f6822900960a0413f83cf093205a421a81990b1a0c6c6f8811f12a1066602583cf02d20f140168c470c0e18e4112819903aa12cc1e485090a16087c1d44169805a311c303827f194e0fbc540869b0bda012c1e4828102d216342d085af0a060c6c1e3811107be121c22a4499843e26920b4c02d188e181c31c822503320754540869b02d2329a1e7c21f13390f1e13e83cf07a20f1c4808b6282d30fbc1e48453090e05a20ccc21f130d05a625983e50a1613bc284404b89320a0413f802d188e181c2f6804b045205a44fa8bd7194204944ad831701de05ac0948365094e06d20b4c225120e08940b4802d188e2a0434d86070c7219bc0cc858d0d2a331c6f18c6b13251a5611284ef121634d434a84b3076e1bd2337c989198e243a0b4c225123d012e24c8229009603964b880e517ad012e128816912ae17ec025858d138e00b462386070c7217b411289651bde2a0434d828104fe0c5c1b282590a260f9424385dc8933259c140827f005a311c30385ed0452087c4d489a512ea267409284990cde1a54277831b0a160edc3774967805a311c540869b12d2087c4d289671bea267a4b4c21f13511ae621a86b881cb00b40724965931237b44b24957824a37dc4b44133886a04ca24cc4b31a6a13244c342a1850a0a04016899d0542255c08c806f0bfe30d407e8103029a109421589ad07ba1262150c0f5086a0a821d4c285050200b44ce8967023e01bc2ff8a81186a1a6c4c8895702060ea41f0499192ce00b40378a810d3626444d6817719d526462468d988cdf00b44ce89a912ea0494635866f00dd241e48f8ca112aa345c3038639198e241a48fc9911a2e181c31c8cc7123d25d64ab8ca1135119be54089ad0d36366a0ccc28104fe00b40cc42a18d2a255a025c28104fe00b40b4804b12d206660928da882d300b44dd89a912ea03966f6866f188d012e6808121091e012c3028d0518a20ea4225404b99420aac15082a9054e0e4c0308d010242123c3028a8109fe33ec628869b089637d421385bd009618b430b816901ca06626fdc3dd02e60222366c55f053d05be0b786cc9bf3)))) (q (q (ReplayFast.packedGroup 6 0x17610c83ff00ba2e5a076c68b0bfd032e28b84e280bb032c02e80ed005a311c540869b1bb217fc34585e5096a12e42598ca707fe01841c982a9148e29a4494892514f632cc1508ce70416145c1ee848709ea29dc2f0842f09c60fa4266839f07461024023847d0b6e05dc3568a33085a1822076c05d010628ea02ec219005a311c128805d07fe2e42065c0ed0432032a076c02d01da0ffc12485e5188e100c25985ff0a161a2c523820b09c6133422e8a68849328b4076c251005a01841c983ff04920f5401c80ed0bca112c66d8ca7080632cc64682dd0bfe1b8427a81e5040a182c34b864300f210fc36384630316124a124c251005a0a3a076c02d07aa19746234083849a03b428b84a7071a176c2ee8585012237ec37286df1a260066041808900320efc10b424785120a2c10b40ed848e0932027c0911bf6092424e81730cf633d402783dd01d905be16f8d7c81db03b40b783871a1d17b61ed85e08b4304fc00b458f807233da17fc0ef027e101417f80168a6b029c0b3444b99b62a14560443b8ada176a201c3d505410eb62f7867506ed093610c824d07fe291a1d2c3ef062f34dc1f0428f988e0174583424d805a311c2f28ca70966093430185f7005a00e402b805907de0ffc28b8251051d0b2e0a681b4851f07dc06e80390bfe1a2c68e84e3081213341d280390c0617dc2ff860b17f20f5403c866b129a27c41d6405d805a0172126c3ff04322b9a0cbc403192d05c6016845308b20fbc088817081cb07fc6f38d16809b2dac25e8b4a802301340088bba8143129c2ed401789463562008c04d17f203940508187002e00b41268c470c0617dc2ff804d18ee00fc03585e500ae080c0fd84b5032e00441108b96832f1a2c34285bf01921ad2072c04d14e1028600b824d009a0284065c3ff172d028600b824d009a29c45fc802d188e180c2fb85ff0d16181c2f68cc3007e01ac2f28ca700ae080c0fd84b3097212d41f7822101422f5c00880e5051e1a142df856907ce03245b6811f06de032c18e83170b1e0d140cb40cb823e0dbc16580ca87cb03bc251813f08ae06d427880bc82cf03bc2028166859713e418e424d809a3042108c435021d05ae6a2844a828f155c265410b8e2a16d207fccdd0c9d0136026801701e72f1c529802d05962ed45ab8c4680bb0f445ab404d802e0174286802d188e2a0434d83e5194e0f8466b84410b1a121c32780110c6601345ff405d802e01745d08c050e2e29f2040c2e3059901760e480170b42301453e88fd19b501362178146802f005c02e810b011a129c079401780ba013400b816b1685005e085803100ba0934085804d19be302c1118bbb085205340b5808d18ce03bc09d83b3076a0ee41138bd7023a164c00b80810422008c04f80ff0c46317c6268b96802f021c00b8019017210ec10b8a71172e0b9451281ff0b0e222a1dec13b017109360268c1082830f740b9808a82172b1c026c05d021619bc0188141049a00a45688cdf009a089c5e0842709120f4c1c98b2d174601942c9811d08961adc35d8c510bc2317c34f839d09ea366a026c141011a26c44d9804d17890506018824d0a3a1434014814107a60f8434d8681073a12d41de81870d7233c20a0c2270a1a1a8c0a082230a691a8e28e83bd99be088c5cd424d8062337c12683d3182e129c1de8c04849b02345098a17183201361ee817319ea01346fd804f049a03b435146b99bc61a6434583d30b7e378c34e85f70d321a2c0148da11bd237ac206820303f61ad620084ce828314340468173093a33d401b86b507c200440a08d668d6b00a434e85f700ae037409d81b28d47129c57b466f80ba042c5298a7d0062143466f8227044629dc5238c4d097a1a1c241866f14b119ee2b8856d08fd19be2c985008a6b2e7c5ec8437989a12f42c9866e877b10dc6f1410b82162aaa0b3c13f0175042e0b38a1d00ba042c566851d0a1a0f8434d86811b1a0fbc1de8cf315922a84244842701de00d43498221151e2acc2c9811d08951266323840198f2038a1dec50d157e0f8434d86811b1a1a742fb86990d1600a40c38da10b7e37ac24c820301921ad430e80e2815300fc054410b943a0174566810b02ce00dc55f850d07c21a742fb8d6501ba1a6c3408d8d07de1a6434584a30a6902a601480a900b1042e085816787a22afa085c50d07c210041de816702162a3a0b3c93d12821a641c98166877b100428683e109460ef221bc6990d361a046c683ef0d3a17dc3458436877b1a6c3408d8d07de0ef434c8393151e250449e816782ce1ae455f43bd82d604bc1de808a8c4335ec31086468a6b16fc2048422880314341f086990d16100456540c38812030a24cc5bf1bd603242db4401880210242df8abe815316fc1d18deb019202a2085c12f086a084c08542ff9b6e02f202ec05d05fe2eec5388c1104460ebe5cb83198052313425e81ff0d1232a415b8cbe85ff017456340a180ae016406e81f71ae9017624c805d01420b2e1e88bb481430174050822305962d4418c82fe85972d4455d82cb06331a6c3408c4d16f50bfe6ec8bc48597339c5e042338d3632f20e3c409080a030a0a4c64703ce038418c40a1978e017611180a10a3a01745a640c38942108a050cb7300bb1b6402e82ff0a6a14ac16582bb0ade00a44f580a1041e132c4ca81ff1b42) (ReplayFast.packedGroup 6 0x20f66ec8613161520ee0138c428cf70f24558463d861619ea1f2c40507c917c60ce85f0814f029c31e453f869214fa41cc2df1b752086003897280f70f6403d481d89e630ca385c4b91a851bfe1478d108deb0e3437b400d87b6018c30585e1001a2c2a379cc6b165d03fe01680fe87d71a6c1f586988ddf009c0ff80588ddb13242714633877a18ca36cc08f00211af60ff8d4e8d730f846728ac08d5b017400846a583fe1a9234fc3d119fd183e3078d708d070d7c6fc466f80b2028c5604657886a04d422a4529895a14a200bcc73027e05ac27880168c3f087400846198022025a2f7c2ab179d0fae177860b07d5022610980888aab222c0388842824f0a54093861f0cad14fe2c082f489df046c03743bd87a23412146c0391ba509f6420883f04ae20e20bbcd151bd105ae09f80ef15290506018813b01c900ee01d89d681cb0a1c1468c948077109410f803a807b05ac035403b884a089449381771332001c0778141127e07fc00380ef0052061c1438c470e2e03946538c8d0c0e17fc1f7800b007618e461a80bd1952073c6c48111027e04a416986170c32194c2aa800904fa240c4ee8959007a0bc436541778052001c0778141050e24cc4d08c47194e0f442ff860315020fbc34585f718be1a6c05e839d027e02a46f189aa82830a1c1468031077900de01b823b028104661458287006a078a087c3c909661bfa083c4e5048d001e34182510232001c00889d30d0605dc1288119000e0044083869b1502336c48a41078d06143434182510232001c008864f1395001e087893f129e04643418a130a1a26142778c471a7a0004003810689df2a0434d8d52823308a408c4497805a356c62381111a7d0dbe01485ee8233272408c810f057e0af415982c105120dbc08f81150246125c1d4893886df1a0c08c836f051613bc1448217047608940bb806d0c0e330c1f1825a82ef043c49f416b8de637a208cc229021e24bc47f827d023225144b780c5121104664b5868304a20af4159838f021e24bc08c816b0cde05dc2d484a10423144c2ee4177821e24bc4b5811900da2a0434d828912ee052c0bb8de312f505ae0878c810d0504661448125023225dc1d48952821f089c34182230d5a043c12882bd05660e3c15f820f045614fc1088289050e20ec41e830302d514fe4db89c30a3a262a087c251057a0acc1c782bf041e14fc299828712122434488836f021e1a7c428850709951ab6341825101361ae435689148d7308ac341822304a2026c35c81ff1abe00444e9850d1b42272a35dc30f11a51ae6128898d0d5b08ac00846a58a1a368234fc289050e2124426830b10a9109615f82bd05660b0421643e3924e08460ff899882d70a24143888300e220fa087c83f039a2122083c96307aa018c144828d020e044403685ff0c0a2a043058c510d3601e4585814d0422043c34f8425091e05ac1f146a3823e01b2108c289051a0842083c2bd05820a24146810719aa03f234fc289051a257452b8a048d0726c4341869f043a24ba34fc96f00ba087c4c046838d0626c44eb82890d3e0ea449f843d00ba087c4f3892312c2044c5e98d108d3f24fc34f891513a2123c6818a810d360efc4e5469f941a0a3c4f74683843a26c233dc551150d19be1448287103e207418188208cd7157c2a0465f844a29d232ec1d507f6131626384c48c6700a46238a811a21188e37d85728bdf00fc34d86990d3a1a0434585f7073a37a402c84b309d713340fb84e283ab12842d483c903aa13ac28445358dfa34ba239c3dd185905de0bb847289ff0b7c102436d86da1a0a24bc92d12560b32231c48f09122a6a216ca13142e0b32201c42f0792125c201428f851e37d21fdc40507f5100e2d4817087d7054432f8d90877f0f441ef438787be0d16386869a81470b7401c866b00f207940514249885e04fc4ea421b87a202a20a9c15315a5013610f804c820300b4623860318be0e74540869b0bfe1a2c3058ca705f635ba07bc60b0d160bea026c2190099031666d802d0492360a051c0c706961bb2026c3bf00ba00b4051804d14de28e462383d519660aa42ff8603194e1234305868b18be01041ce8553166635c4533404d80ba00b466d860318be0e740268249182101364bf804d1306360a051c05d14fa061c02e802d072601842258cdb007217fc3018ca70c1630d42fb8c5f1a9a0e7416e80f709fe086c1c381e507d62e544fd8c0903960fc427d80c501c6185c32c80a3068a0d2c08043eb8bfe1a2c0c38d830ad211744f4421b8c06317c1ce855305ba0fbc2ff80dd030e0e4c21e813f017a086c5ca81cb09f60b2e1f580c507ee1a94071421b95021a6c2ff860b059503de0168cdb0896329c0c3805d080603dc10d802d0c06317c1ce84b30bee35340fb85ff0d16138c266845d17fa04942fd89c51b062f5a1c3c3870cd503de1f780dd022202f4016860318be0e742fb8d4d15021a6c2ff860b007201741c980f705970f546b78d3f00f2121c27882ca81ef182c0308b95039613ec07b838700f103de0a680f70859100e016805d0a16100c608442d99d62d021f4c0350a690efe02e8b14870f0f5460842fb88ba35c462d84d103d2326c6418dce85533754147ccaf1a0104e609c82fa849b03245994081850e0202124cc4715021a6c2ff860b07aa112c338818b1add)) (q (ReplayFast.packedGroup 6 0xee466585cf076e08341e68877119a230423481df04850f3605a83b70a3211fc1dc854910de22c44548dab03be1c6c44286fd1b890ede4538549117508364118549105106be065814f0ba20834057805103de0d541638081015a0a1c0d78ccb013a0edc218881e835f014405788bb00a207bc1aa80af010202b40e2814f0196228443b88cd08d21a0c29581ad0b9e090a0a7c0b5015a02040f7835500a202bc1738c3d035e053c44f8875118a22a446088b908d20fd40f8414f816a0144057814f0773151c2a988ac829f02d405680cb010207bc19d835500a2083405781af038a0b9c61e83cd083214c42ea814f03b6144c11c414f816a0ee40a785030ae607c437c88a3195636d20a7c8cd11622294467887b111a15942b982df08820a042bf81e50df21c0c33186590d8e124c0a782f88a6302b404081ef06aa014405781af035a207c1db852b905210c60f8882c8833229c45d88bd117e154c2b986f9195632ea1e6c89110d6223c44d8897112a154c23481f1113106be1738c3d041a02bc02881ef06aa0cec0e28081019602b405a81af08620f34448886b1136226444b85530a6221f46e486f9195636d4236841911250f3617380b5067630f4218852b118a22a446084b107ea0f32295c2e7067630f421885350a56229229ac54d06760a0429588cd10f61594298888d03ca0b7c6e486f90cb2033420c88b68a63076c428452b89621c6c37e8d2f0a07027441444319146233c46188cb0b0216d429a871a87eb15242a788ca879b1c542b9420d815e083402883cd016a07bc19d8081015a128422b889d117e1a0c2c08530879b08341e5843d00a207bc1aa81c50102032c05680b505ce121c22b845518ba36dc21881ad187a1a0c0e482370b9e14ac1e68881110a140c44443cd879a0fd4121853985be35b21fac6fb19220fd436c809a879b224445888ad11520b7c2a3864c841b01440f783550676071404080ad016a0b9c106855b015e36dc0e482370b6617442e785790d0614c423f83cd10de224445888ad115622146d581e505be09546d3871a8a6322fc45388bb110e15240858dc8879b08342ad80af05ce36dc11b85b30af214e42e785d1050e07bc1638ccb039201441aa833b038a020406580ad079a11fc341852b0a06090e4668899118e22240f28255048601dc04d45038a92140a295c45f08262182281c5730df21c0465586411b5a226c446884103ca13fa23fc86d114a228423485b90e361bf46978dc5113e077c44043cd815e1a0c4148549103620b41db88b31031083617380cb041a076c107420d850e07bc1638ccb00a20d5404080cb015a1084106841b08fd083605a80af0a5a175410683b988362182106c50b17b2037420d807307720f342c98591181a2dc4247820c879b29cc5f58c070052004435c8b0e8773232c43c888b116a242445743b7904a205c234882c841b22ec44e88bf03e315cc0ecc7151b590146210811103de0d540e280ad016a0b9c0778dd100a21b8c22b83b90419045608a8bdb0246047458f411597b62dbc08a8b4480a3044405a8de108ae02b40f783551ba203bc04080cb05ce1b541da83cd076e14ac008809b00a2140c48281d9053e14c420981f117322ef4603851d18251b56088845718ca026c29580110a5b144c2ea452b8a5a14ac5ad8115166914b65e58b2f022e2d4a295c123023a2c62281c11110ae20aa223c8ef088e23d21dbc3b3076e12020f8c52d03e220dc232882e841b33346db41f188ce11a442e41ef81960b9c0f941c581960b9c1a981f281970864173829f0a560a1c631837d0d9a02b410680cb03e207bc28181c48d5707940b7452d90c6216c2368830853315b42ea4209819a11b435540818ada0d5c04041f186a615bc0f88080838b07bc0e240ad86a20b9c05681f381de0e3a059c447088a1f52056c35105ce21cc14f852b010213c436680ad016507160f98904816710841048517120e138a056c35110e60b9c14f852b010214b40e286d5015e02b405984f10d9a02d414c849b0412145c27181f3120a09cc10e8457121e20ac69884450e49112e012844a921f2fb40268ac890af111c2228856921b13fc2a28c850ae522ce16f864c90e70b9c1a880ef04320e3a438c871126224ec091893490e321c44df811f12f121c6090812512d921864308871116611b445f487188d2119c45b486190e621c4232887a90b3161c36a482b90562164221886092172eb42868be89213033416f86aa920f1b7c26a85d4920b02cc6f244ed805a13b4585490380522a4466d490187aa19fc62f860b0d161a7462d8d7108ce0f7a47fc60b0bee028c667468383b61a0a47ec3010b2d19361a685750e2a159a23bc02d024a11da325c1eb049d14be14182850a5d0ee61dc8d0a8c53152c61c81d7985e1bea0e8c0270c96193431485f7120900160eb800503a114de2968537099514462888574919316042da485185860ad410745558b2615521f5c3d507d637520adc03907aa0f840ad8cd29093196c6ad8a811092214242acc5b0c260efa428c69b077d092620282488227044c33085ff1af110ae202842a909b19d4331853e8d3f00fc34f484981ee17fa375c4ef02363612288c6eb0a211a0e1728db686f307ac341437586f20a8c1ba484383620e3a420c89b04aa23220c0c54b030230e241fcc8b1871) (q (ReplayFast.packedGroup 6 0x20dc391856d06fa0e341c4873d10721c0430d86f905be15940c0802109c607d4631894d0a1e07bc27987270a6e12140ba8490907f0e640f281e70e5630a439d48378e82008400f8015003634c4394873f10721bec6488545083e106c3998735088235ea2aec3990a8615342a284cb0ff912162ea856d07320e5c6fc817d084616ec24285410aba138a3f5c4670fd520c618883070f41155616b833d060e1552417c33d060e0dc2034c06100d107161ab81c4831f0c4c0c7482d85c23702415c02d073911e6018847884d709ac3d1407b804a01ea414c0291b051976289865c80d30f4403446ad89e61ab2411c0110135207e0f281e70f35206e0af8b20903307a43954817902e06ac0d88724902f008400a801b003e1d7c0d38d30838b0f0c1e082c706a207122c8c2d90b2213140f2873b09ae1ca23eac22714fd1aae12986aa8f470d84325478f8abe132a334c021002a155c334478d876a005413980748f0700ec4e647818f160ba43e6476180360eec04381a101151c561a882168dbb15b42c28b628dab11043af46c78f1607343d546bb82b22b0a35cc02f07391a0e02284ec83db07b424246698ab6078a184c7b30eb219a418486830f451a563d1830b0f651a3e34a86468cf71cb4181872e8ce31cc43a083110e5902a60fd820300520ee41cd839d008a0f542868d19132e05dc66986990d3a15a4323823f0c161a2c2fb80a90db61a3c3384675909234ca160c55303f61a2c16046738fa21ebc18187c08cd31d643d9830d0fa10bb606482e1191e15d2067c2ed019d036637d8601192213e406c8594869f15142bd834e8c7b0d540ce838e8c5f322c299461784b2081415683768c2706b458d45ed947a352456f459b86ca142c12c827c8b33161c2d94591818e0d0432c458b85ba36e21dbc269076d155612c8370822f36fc37c40818102045c1b9417b8a0e05ea1adc2db0aed07ce2288c6e820b04141ad81f28a9f0cd4341453b834a2c6a29ac2e904da0e3a299c33f06e114c61718327071d14ae1a9832f04ca0e3a290c2db06ee322c6dc451b85c203246e086170c3a31d4382840f0a3615d228cc227012d0a2e2bf828a85ef0b846dc40f981f20bda281cb65011513963a88755039a1d82262c56903d207ba249c6fd18710a2e222828a8907031c6ca447f805e0c5a073c0e700a1033e0f580ce889b0e1437b4447805632c2216c67b0a2610b2218cc47195e351a216c4c519dd10661c285ab0ded0ae6286803a856b0ae415a8182824f110c09343f985c60ba40f143f7878600841a88353042d0fd62cd85a316c5074e01481d2868f079412a84fe85ef0d1c17b81650c5e19a21f1c35503050f361ea80790c263752119ca8104650ee601c83d50052376a10dcde30d16086a1dbc2e903d6083a192c029089a3532160c6bf1bd10abe03185ec8547038c6448c3885170b842a28db2831f063c68f82af1a49033e1af80ce841b0f9c1fc40d98a3214841fb40d381b2034a0f9c325196d06064eb8141828226c415f82bd05660b0410f842c828326c44ff80070106050449f416b986e0a320b4c41d0bb904661c68672820f145c27089ff000e142c08389b102320a1c0b54119800e04641068169000d04660038119027605a60b483e2823300ec5068593060213cc49f812500da181c2418501047212cc08c4169806a0392083c9b10a1627fc0b481810602044401d84f3000e14ec29982bf057a275c008824f020e24fc0a185b30aaa2832083c107007601b43038483198613f40f98260841b04f44e44181939204f400341698a160a2c144818102d213944e48221042e266411d822718ae24fa0c0c289050e0edc441820d03020c2c186887e83030a2414388d3062a22020b4c289050e0ee40b488df11a622042e485cf0ba6239c47188e511c215ec2a58c39088a36c20b4c3b900760f341fa816908320a8c1a4818111d2172447c41698a1616342e785c109fa1e0c3c088ed11d21b746948c3902d2076220cc3b9079a0fd420c8c7b11d510662e4853f18f623ea1fac6670c621bf43898c3911d2173c474888911ee174c31e844511e50f3614388d510fe17242e785d311ba236446d88d70b020d242a2844505ea35442cc43b9800e061c14482870772234c19e88d905b60dcc33c86fd0aed0ee600381870076142c16883b9067a0dcc33c86750dfa198c6558c39079a16342e084fd0f1a1e3c47c86dd1a5205a46d643cd98f623da1dcc365000e061c15f82bd05660b04144828711020ee4472833907ea0f344de43f586ca0a240038187077200ec27984a505120a1c19c853b057a238c2ec82c50922072459883cb04710f361448007088a129c47043b985a2170447388e3107e348a1dbc289050e0edc18286ba876f0a24143887f060622021a7c4450b31090e16a8180841b0c0415e82b305120a1c2e485cf0ba60e3c47d88e511b623dc47a83091872222c37c819d195636ac46841d1862a07420f9c289050e0c1c18888d283df0d2c063865883bf00e46b44051864e01420e2c58b16c506be1ea86b8829f06bc0a78445088222120d7c8f111ea110c445414f888e221a065c73d0e560954394405181960b9c02882c303e502b6234834f1b6902061868a8680471d840114051815e01440f7835506760b1c0e28081019602b405a82e7050e053c6db85d1035e) (ReplayFast.packedGroup 6 0x21c39482df0aea1be465580cb0042005400d801f0b92174c3a18d31015a1c9c0738dad0a7d07be01080150036007c12987310b92174c3a18d310e7e0d3416f85450aea1be465580ad1b6a039c3934175842609ec3bf40d98e82021c39480cb0042005400d801f0a261cfc16f85770df21c0437d87050da232ac32086010bd605d4103890d045234c413185c90e8602b439380d90e5e36b4073c45f08ca0d6439a40d98e82032c2e4874301b2039c5d1834f03dd039e0e4808701b20c0407384910af614dc69040e786aa005400f82e3053e0e3c31e856101ce02ea131c021003e005400d8d310392021c394873f05be1d0406c87310bb230ac393882f0e5e09b4131867084db14cc109872a84c70ed400a85890646348403a8238845307243a080cb0a1603642e985c70e621d0c1a183710ce20c1c114872f0e720df413682130e5637340bb40cb810e0e641cb835101960b0c39487410e7a1cc416b85d70e7e15dc38087050c3617ac2aa872f18fa157c131850e89630784114444180461da2161c351064e11041a882e3050e021c06c8399071e0b0c0e2855f16d11106043835108820b8c24180cb01b212c411c87290e821cac0e481e5121a1cfa258c3b518cd11061a882e301b20d4c220838e89070f0c1da8c3d0a1111060658351010e0e643948741094e175439f883f1852243427181c90d9906ae27c8023061a1ee2065c0870e521d041a88087019e0b8c06c83c307820ed406583530a620c9c61e850909621ce41098bdb0a9a1cbc186857f0e4a205c05b85f10a7606ac39987270e46114c22082dd14ea165450481fb09061c4a1a8c73f0e5a090c1a8808701961cb43a0830b0a7f084c397435181b214fc31881c90e821cf439f872d0ce61c8c34a83010af619c4185853b06a21cba34ac73f04861cb2339c0870e521d0441c86f90e02186c16f872d09a6090c39d872d04fe1d04180857b06161cbc33984f30a1d19ce29b8d2104261c9c262872a8cd7004457a4631810e1ca43a0873f0e5a30e437c8cab02ea243227fc1e709fd16be2a582d48af71d0439683150e490c4640687ab06221f3226ec4dd0ce514fe0438021002a078c1e183b50a12036429f826316f115463c984f90f1514fe04384918e521cb40e6873884c712c43a041dd88d21c9a067c7290e7a09643984087810e1d0406781dd04c50a9615284f90ffa0b143d342a58f560b1440541dd83ba12c2131c263076e1242131c2630e82033c279855d04d5098e10984908047008400a801b003e008c27c876484530e643c740cf810e0f0c1da80cf0a1208a413182e51879098e24882130e82098c152826a845308a4067442587320e5c143866a819f109418082a5019e1d0424882130e621cbc2bf827b0c621c4c2ae8596884b10945ed82a50e821244172821309bb20c434a4425892207ac06c80cf041d09ae1358730854b12441db80cf83ba1d0424880870732033c15284251852175a265c56d0bad10960e487230e621ce439d82d90a9a308c2fe86fb1b721cfa17bc01117e10a96248835305d2033c0e48741010e03641cc87230e7215341528c290baa1cfc3a1857b05ee129c37d838f0c0223f2067c3c3010e0ed4284849103d6036400d83bb0996033c0428dae854b153439d8c230e7e1afc2fe82a50df615da067c425142e033a265c3c3010e0ed428484250922006c1dd85d70ada033c04280870bae03643d1849089631ce427c873c8217042c61c44918e821cac39f854503da1cec2b986f90da23734242c4df0e7107b61cc81ec86f30f0c010871485ab0b546954359872e035c209432185c215d2131c5510a8a1eb20f7c3210e49065601080150036007c3988d31032a1c8a043c1ef010e17243a1408783de1d04131835109ba135c06c857b010e192c39d87390e56373467c8d2c810f098c00d83bb0426021a131c1ef05d2137426b81070ba617243a18263100e20443ff87c10fea34bc37c86d1195637346d68dab0f3e11943bc83790fd1098e26e81ef05d2174c2e487430af6135c0838021002a006c00f873b0e7e1ce43978d31069234bc37c86d1195637342dc80ad0e56119439383790e6907be0f7851300360eec3988263010e084c3a0855d04d509ee2bf833d060e0bd2135c73f0e5e0b6c2ba833d060e045a131c73103de144c26e84d701b21d0439d873f0e72157416d85750df21b44331827b03d609ac12783590e86098c3974389902236e43ff437d974e12f45dc427b9b9a1caa138c2db06ee19e437e85750a8a151c3ff426d974a12f45d94263860e14fa0f7c1db0e621d0439681c90b5e1cfa06cc0d904a20e643a0827104161cfc2a285730e021c1430d85eb03de09ec27984cb0abe09b4131872d0e621cac16883110a6509ee06c82510e8209c439f85450ae61c0430d850f0e7907be39e873909f2143a0bac2ad107e32ec3a140d98e821ca428b873f10721be465580d902ea175c3a184b104ca1caa0bac7290a2e1cf439f88390e0a17ac37d865307320e5c2e5873104f61554614872f09c631f4210841d0abe1c8c3998d270e5903663a087290a2e1cf439f88390a8a094401080150036007c69885dd0baa0e0c1c4883f02de07240ba84d30e720734396829f0ac21ccc22080d882eb1d0428b85dd0baa1cfc2a282510e5220fc0b782650e560eec00d80870392))))) (q (q (q (ReplayFast.packedGroup 6 0x1be465585b50e8502be1ad80e680eb02143988075010e16a403a8087016a11443998399072e16942ce80af0e5a0b4405883030e5e0a240828c7d0a821c9c3a185710e6a082439f40b1810e01d42ce85a50b5a02c205ac075010e0f041da872508aa15642d6859d0b5202bc396830f016306744db8bdb020e050439e850d17ad02be04380750b3a16941cc8397050e150405784051ab902be1e083b5015e324a03ac087002a0ed40588075066e0214010801b003e1cc469880b50a0a1cfc2e0856501e21cb40c6827f1872161c08282130df207cc393872b18ea1ccc6e785910e6a106c39140f1816202d404383b5002a01d42e08743010a1cc419b873f0a0a008400f801b1a62156c05780b70b661c8c399857901fa371a05ac021003e005400d8d31010a021c21d80b50e5a0a1c06cc55b0dba176a05ac0850e621cf405a8087002a0ed403a8337032a0c0c06c8bd6816303c4058417b89621ce2078c021003e005400d8d31010a094404380b50e5a0a1c2ad86dd086502d604287310e7e0b6c0438c390e0a17ac61586370e4e1cbc082872503260c3c1ba40b1810a1cc404280f1087602d4043833701622e8c5eb873d01b314345ed803b07e902c605a80f10162061c06c8195010e0cdc3978587020a05ec39387390682148439f41958e5e1cf410982570e55049e10987bc81b30214078843b010e0c0c09380d907ea0a1c39640d981e2021c05a83370b66161439e8087016a0cdc11c81c9060602c40c38021002a006c00f8d310e8603643968dad015e153c38d871f0e461ca431f85eb05b2185a0c6c021002a006c00f81ef1a6103d61a1833d0f8503c607380870b8202c40c380b5066e141411c81c901e2155c258859901ea0b6c2bb86fb0ca6365c39640f1810e02d419b85050472039c2e08021002a03c433481e30b6615e405b873f05b61cdc0c68db901fa1d0a0c6c8010f0e1f5c29c80fd86861be465580d90b7103c604380b5066e141411c81c901ce135c2a780f10fe61fb43d287ef05b636e416286f906061b443db8dcd04261e5a078c0870a9e02d419b85050472072407385c10162021407885871a4216640dc85430e7e106c16d85750df232ac39a8743068611942b340f1830e03d416d80f10f4e1ee440083031a4631fc14940f58f5a204c3df82d10606213469140f185b6061c6dc86f90df61c1465586530bd603c46cb87a081e30cf41b9830311921ec2058c73f01fa02d404280870162208436e85db066e052c07880f50f8e1fdc28282db068616642d982390f6e15e40e482f90cce195437e8d971b721e9425887ec81e302d40a580f501fa02c44108085010e1b742ed80f1078214142cc85b3055615e40c685f90e5e0cf417c418d85b61c6437d8d6d031a1f0c1a185b908be11941ac87b4831b19dc38c833d06e60c0c0c680d91b5906363d880b70fbd03c604386dd010a0f043e9818d029603d428285990b660aac3d9857906920be42fc87191b5a117c1ac80f0831b0cdc04340b1816a02140ca80b1015e1cdc398808705b60634399872d1ada1c9c2a486fb020a194c3978303052903f607e8127810e156c39640fd8e7e021c2d185a70a860b540e48238816b005400f80b51532021405a81950376208404383c107761b7439b87250e8603f406c8cd112f903f61cc83970b3e06942a040e7810a1cc205ac0b5010a008400a801b003e1cc43928d310326039c072882081cf008400f8015003634c407380850e621c940c9808707820e641cb83bb0b3e1b74668874301b203bc4be40e78b4e021a05ac085010e0f0401080150036007c07380f501fa0bf439887251a62064c05a872d05a20c3c0ce85430ab2049c399419d8042007c00a801b1a62021c1e08399072e0eec36e85410e86334406c8bd8816b008400f8015003634c404383c107320e5c1dd80b50ab61ccc36e854108861d0c66880d9140d039e07780e681e31f1423287d281cf1b8c39240cb802a007c0784085810a021c01080150036007c39980cb030e039c05a85c50e461d0c39f85d11a62036428d84150e69039e0ce80cb002a007c64a40cb810e02143998559033a1c9407383b5002a01d41978399072e06940ec85410566032a0ecc2bb058e0e3a073c3b5002a067403a8085010e0f041cc8021072e006c1dd801f04a217142e8838d070606043998d310e861c942ac80d9034a039c2a041a58782007c2c3859d021a1b8a0cec19d010e174439b419d810a06740588732833b07c4042819d04ca1ccc39180d90e7e1cac05b82e10c9a152c396419d810e0cc40ce81a5040e07c41cc839707ee0e3c29882bb05660fd411c86690a82161c0ec420786620ba429a852b06f107c604385c50e8506960438331076a36940d280b70b8a21640f7c74303b31cb406c872f03b207ba0d2c0850e6506760ce81a5030e021439987230e4e02dc063872d05a6038c30e870503df30e439f41dd8f5a07343fe4085810a021c01080150036007c2e285d10e8634c439f82df0a92036432681f10a7e1caa073ccd1141d036607381dc810b021c01080150036007c39485d11a621cfc2a485730df21b44655848503da1cec04385c50e86006c1dd8dcd19361cac156826906a6192c2b380e70109032e15e838e810f021c39480d901961d040f7872b040e084c39f854504d5081e39f87410a8a) (ReplayFast.packedGroup 6 0x1d41e08399072e007c086810918fa06842b082130a6a042a07ccbdb00ea0f041cc8397003e0c5407c810d021231f40d085610f4a11143a3819116dd03e65ed830d00ea0f041dd8a7f022a1ed43db81a1088a11f43b684671825008e067815b083e105404a80b70baa01d41e0801f02f2008c098818703420e140848a7f033a13e43f887e50f7a1ddc064857f061a119c07c419d80461fb43fd87fd0f7206ac145413180ea025413983b5078614240f640b7812a204404a815b0fea033c09884e1083e1e4c3a784db0ffe162c37d87030ca617a40ce80b70ed210540c8882d0fd1067604a87930ffe151c16f87af039a0a5a098c0cf012a107c3a782e10aee101404a80cf083e1d3c20a87e902b61fd438185e902621ebc05b8769032220b2098c095019e10543f4841f0e9e0324170815b0baa0d5c2b6880d0fea0fbc03a854b033a1da432d81a7035a1e4c139832d00e2101c09885af05da2d8c0ff85bb1552118c28841ad80ea02540ad87f5019e107c3a784150fd203240ce8769034e17541ab827705d216f20cec2e103220a8a0adc41d019d03962dd86ce819f02140678357033a01d400a801f01ca056a0cec085019e0d5c03a81ad0c26005400f8531065a03020bcc74b09f21d22073c42302f20d62059c0b30fba1da422187f4816702cc36a875a819f033c03a81b101ce0214411415b802a007c05f815b104d039e067807504e606c4115809c819f025403a80cf035a039c2ea40cf80ea005400f80e500ea02542ea8279019d056e00a801f065103960d380ba816b1f2c18287ba812b02d404a815b0bb603940b3c0750a2601c40a3415b81ca0cc403a81a702b609440ec8167033a04c41fa416780ea03940d3815b04a2208a0adc0e5066201d40d38141010a07641fa882281cb02d404a807502ce176c139815b01ca07b6411807482cf056c07280750a2e208a0adc51301ca02d404a83c10776176c2d485ab033a04c41fa857119a207643c688710ed61d7c3ae8465141d04c6159814104a20e3a072c01f01ca106c00a84150175039603a80e5011a02d404a813102b603d41e9814d033e07b428583e108461a6c34c83ef0d02182c18b8d8d000201e4516415b840e04c405a83c1012a0eec23d807501ca024c0ad819f03da142c21183ef00e60c5c014822914a1056e1038131016a0f0404a83bb08f6059c03a80e50126023400f81090416142c26a8475048e26b45e18b2b14a22ef40ad8af0848f01d404682290052091c6098bfb161e02a46d04247846e2ce46008b0313be056a11bc02907a2193c18b869d07de17dc68e80dd1bd508a653c851d04462912105c0b5078202541dd847b178a29ec05a83c1012a0eec23d8c15016a0f0404a83bb08f6082c6008b0313be2784286815b1671082e05a83c1012a0eec23d836f1a323062103c22b01c904c6072822b026107b63748074826301d40728093177603941138075012a02d41e083bb08f607b407a819f02ce039400a808d003e34742ac8599026232e462541ed81ca29b4606831913f1059e00a801f02cd06e66198a511762338457840e581ca144c0a3c0750a2e1862072c0b5012a01d41e083bb0372051c2ed81a1090203941fa857101ea283a072c01501c906e61c685da816b007c10381ed00ea06a4038820b057606e405a420b80ea07b403883350352156c14f82190139081e210801503e3107405d41ed8842005400f841d017d051e30c807482171d543b287670ea213943a98c39190a0d1a082c399028d02560f680750786008400d83bb03e2042c038861904ce085c53f8105011604a404a410b83e215b42c280b5040e156408541ef80ea07bc04d420984121d5418287a084130c3c181875681af0e5c21181b501ae05e420942078b8607b42b68585016a0f041da8015003e16cc22a81f3883e02e20f8c1ed0ada0e641cb859f0282094400882510a3201d20f7c21d012907b610f856d03da0fd40fb84f305660afc01d89db1232083c11b870f126d07b62b683990a0e14142718c2907ea0f0c12341d78d8e1fea0e2c2c9030906ee40687d104b21e4a0dcc075078600842c3809d04ce085a0d2c3fb0295067616382bd07e906562eb85d505d2210a0c6c2bd038905ee12a82590f29042e00a801f018103f60168aae81cf145c07340f581ea1fdc3f5877a81eb03d43b884650edd03d6234846d0fc103c6038807481cf01d4067c09d0136144c36c40b587320e5c05a40b18a8a0b6c0eb8574815f151416d862f0ae9021e267851f1a590216139807580ea021c1cc83970b9a170c07380af099a1cfc16d80cf050e156c0428743068602c41b8830101e20fd42a085790b6a1c6c37e8db902f503c615d89b31b6e082c0f084e2816319e437e80e706b61cfa042c0cf010e01d42e680850161033e03a80870b861d0c39f80e700ea021c2e68343019e06542c0810b0e59033e39f80cf0e5a03c4249871a81e3039c1a1873f015e1cbc2da8c390a3e1be436884cf04262062067c0e706861cfc39682db06063422057c0af0e7d02d6143855b0a8102be057808700ea173439e40af8e7615bc05781ed01ce01d404385c307320e5c3a1872d0e520d0c61c8dbd0e0219ec32082890b0e084c2a0872b0aae12441a340b18a9e033a057c075010e170c073856f0ab60e641cb82870a82161c07a8579015e)) (q (ReplayFast.packedGroup 6 0x17c04580cb013603e4073409b8b26026a07cc0230f2607fc53040cb8046032a045c05309c2022c011801b0136164c065c05302622fb204dc0231799022e01188110ffe1e4c2a3815a80a7014c02fc4cd00ea145c04d40538036008c5e6808b0b1a006c27980af00a613842e085cf01ce032c02f881d07c20dac1b3869b0d4232b466184fd0a02097427486470da21b5c37c871d1b7216d44094053804601d440587fb0956151c2b986f90e021b4430a86471936130c3c581e90392153c3ce8c21076e084c029409b84de138a045c4cd00ff142c011807509c609bc485405384120c2200dc399072e006c040808b00fe014c2cf408b8602202c19a82430f5502060118399072e041c4ec859e803713340b681c900361384045851701ce032c040816f09c2072427982db01361be4368866301f21e4c0ba877c81f3191c3ff879904f6084c3dc4081899a05b40e4801b0a2e039c04584e106020f0400f87fd0f221f3c40884bb0c8e07f40ee86d30db60ccc19186010bd61d9c08687bf01f20cf404040cb8196042c3c840cb819605be3e4868f0f09032e0f4825305b61e1c6dc86271935026e1c4855d0ae9022e266816d0392006c03a850b04f2039c1b2802317d2022c3508cc304be08ec1e180210195022e0118cc080370e641cb801b01160c7c2ee85d718fa10742b1408b803601d4271826f0786008404583b7042d022e03a85dd067201c40d4809c803701d4271826f10a20f0400d83bb003e0c9c172833306461774107810d059207ac24d86f7013605fc045416d8602133403a83c3004205b40bc84e304de05bc1728323041e07ac10b417982da0c0426684e303b605be1528811058a1eba0b6c4e1004200540b6829d03c505b60118b8882cf008c5f8415b9b9612ac6bb84c2828f27641fa413187820ed4227411580462ae2085c2530f9d03e60118b3681cf008c5d640db82f6039c3e640d782421aea065c31f042d02ce0118be2815f008c5f440ab83c6075c5c2409582f21d3a03fc02313b1014e01189cd05720602011c0ab012a008c2ee8053076a0f0c03f80950156142403a826f0165014e055807f012a008c1cc85dd0bae138c2108c2900a61f243ff87fd0e921e1c3cc833f04a6151405781e504e2321c1808313060e062406580db0f72035c3b94053873202ac04a80230bae01fc2718c2900a6153407c8551097a13e43e6879d0d56202a07cc0ab00fe138c26680950046177424383b50786142403a80cb01f2042c1df81090d36011454086f7094229d451c8a2b1a021b6450e410b815602541da83c300fe1424537410987a20efc2f383a281f302ac04a83b5078601fc2848a66819702ac04a802300fe138c26685dd0842121c1da83c30a1201d400a801f0052032c24d80f917ee30041e98cb1017601c455e40f98156025401185dd0936032c0148421090e0ed41e1807f0a1201d400a801f01ea30341eb80bb0d0a0444038868d0d8a2b1207ac3d106de0f7a029c3990156025401185d700fe138c61484cd0bba105c21083b5078614241c887210fa21e4c40881bb0e9e1fa43cf82d70aca36e42a380c9067e079437c816f190e31d432c802f097a014c29389e50a5e1a445e840e784a61e7206dc0ab00fe025422040d78b123482055c5170a2602ac059c4a703d902ae04a802301ce01cc05585170a26004428585d90dbe07b40a380d707c21a742fb80db012a0f041da845300ea03740d180b301ea2c046f58a2881eb29dc078c029035d035e01180950bb20f041da845301e202cc06b8b09012a0f041da845300ea007c06e81a3016604346038a6b167e00a40af858e81cf059c05585170a2607b404a802300ea127c2ec80f5033e039a07ac3c1077611f420d81b48157025401185170a260044083850b07860f0401083bb07de107c0f6841d082a17640a3856d0446036c23e85bb02da2d8c2b082270faa02ac10b8ba317ae08ec02f847f0bd9036e03a83c30782008400f86df042e01c41b0824f036a04340e2407f89b601fc065c095004605a203fc0950046132c1cc839709be134c2ee85d70842105c23a80cb0abe109463e85790b76036c03f87cf0f22202c3a687e70f7e201416b80c90502155419e81e718d901fe25884f309be008c03f87850efe0c1c058407f8a8a12c427981e100e6108424384d3096601d41e08015003e372437d86010b2a165c21e847706021b3405d807103520aac15a80b9158e01fc12883df103e1a6c0b786810d71036e23a809500461f443ee874f0f2620443f488070f820b6c2a483210192079c1408d72819f1e2c27f88028197025401185dd084202de00a801f017d02ae011809509b9008e06780b7004601d420f84e10b9209e4083850b02b60d9404a83c1076a008400d83bb003e135428980110196116420a81ed08f606841bf838b070a03d406d8bd901f20b340fa823b037202aa07cc023019e10540ad85c900ea09e428981ed034203d41e083bb08f6142c49089f7046e278a065c075004609e428981a703d9008e03a8023034e09cc03880b9813a01d2011c0cf083e005400f80230172032c1938c3c80470f040ad8095076a1164067841f082a02dc2ea83c30a12008c07c8385070607b207cc35700ea2f6c07c875d0ece1d142a283210e0617a40848a7f0eae09cc18587550a62061c416410986ae) (q (ReplayFast.packedGroup 6 0x21e243801a810b03240f386ae80eb208c62e40719be60c5c2a986be80db2d9c036807516a20f445b9850d1a321a6c34c869d15021a2c2fb8cdb00e216fa040c5e901c501c60bb803f07a201c45498da100ae01fe10180c900fd01d65b3806d00ea2d4401383d1107607fc2fa85f30bee3684340869d0a1a0f7c5ae8011073a0e6c07b8ada80ff12646f9407584462d32036c22b16ce01b45a88a65153901b6279806d16a101c60128029152501b601f8b5f153a358c48185ff13fa0b04653405f84021002029c1e70d7d011e6728de28047049410a402185060a1427d401f866a30f200dc5a9079205c424b83c5021d00560af83db02362b0a001c04507b218440018ad680030f0c1da8001003e005400d84d30a11006e2898000802b007c00a80010422006c40280150f960b6c011801f100e151420b87e30aea1bec648820d083a1f6200ac015003f00042798084802b00041e183b5002a1724284801f000213cc00d8399072e131c2698c7d100a201c3d487bb0afe0c2c314401580020054210852c802b000400a8513003f0b8c04a4015800202dc289841d0ba9000600084d50046000403a850b003609d400a8ba5174e05dc52440158036201400f88070a8a0004270878905be1594011850b07820ed402983650ba617243f78809002a1d8c22c844517ba2f944e783d107c21a8434c8cc30d16097c1d1857503ca0d340238c60802b172440485d30fde201c2a2807504ea13843c482df00420054038832d047215d437c8cab015a1dd42f884db07f1014e00d8805003e201c2a2800109c21e243e582530f36084c3dd8307067a045c6e4401f80ea000400d8275100a13843c482df0046136c2e085cf0b9a1fe440487cb0fde151c6e5808106861be43808705195618542f5801f0ec601c411c81c90986147c2da401f8f960d0c0c98d2306ee02d412982130f35000600d802300ea0004057805317c2297c6f4868d1502336c00f8ab680a702bc029801b004602cc5308de901da336a029c0af0002006c011807500be2ad4036850d00a62e92036c0230042005440184d909a602aa02fc0af0002006c01180750042005402f86990d1637a422e8a191446023c524850d1006136426981e303ae28fa02fc0af07a2008c1f0850d022a2eb403a80538126023c0f7401f80e2017a000c0af0036008c03a801f00da09cc04384870936000455a8bdf07a6014a000c02307a20f7c34c868b1bd20e8c50c8001196101b600f84b100ea0e6404b809d094e021c1c287610472092c0ed8b68803f007c258801b004601b403f8ba50a1a200c26c878b14b607fc1118b8480ff008c03a82730126023c0438a5b16b22be424d8039107a2f7a036c01b004601d41e8806d00fe09cc0478087090e0f7c34c868b1bd211745114087850e03642ee407f80462924485817680db0f4400d802300ea0944286880b0ff6200c0bb83e10aca34bc26c89130d321be43c5868b05be11741d18a230092011c0468659146a0cec1b485310f99014e243802319620f7c015869b170a2a0414e806d17921a8c0928b59094a2f7200fc02317ce008c5f08287003601d400a801f14be37a401f868d0d222a0415b8cdb156e01c4029805701ba088c5c3807f0ab613c436e81f10bb5014e011868d1502336c55b802700a501fe0118be114be00fc03a8015003e1bbc0138bab188e015c1398ab701ba05a4620401b810e144c03a808b004601fc058848305c617741da83c30a12078404d84250bae16ec03984870af202e405f8bd716fa006c0388447155902fe05c807f076a0f0c0458509004602c424182e30bae0e642af839718fa01d42ee80bf00e206a406083a901962f8c5f68be916be0ef455c40cb80462982060c075011601fc058848305c617741cc83b5078614242af83970bae31f405c80bf035201c41e081a4817f1d643ab83070ed102e603f808b0162120c17185dd05ce005400f811103e102c603f808b002a007c19383330bba10840f8401b8116006c3b3875901621da204dc2bb099602561938482811701fc14384cd010e16ac1fa82bb1b6e144c264854f09c501fe043807f00360216011814700461e0a03fc0870a26017c04383b50786142400a801f098e01fc05f84210bba0214196818d0a7501fe20e807e810f006c0b3407f80ea01c42ee8085034e02e202fc015003e07cc060405384462e1a00dc01b09b6006c2798053101612c43d5805f020a090c40687ab00ea0c04188831504e6307c3b2405f899a13cc00d8053101612c426f878b03ce1eac61c87010c821be465586d10966072416280cf04a2017c2c685010dce0a6c03f87cd01b60c0c093407f86ca171412f8087101d017e3d58075101a0c4418a8765034e01c404e40538046242c00d84f300a60864082405380a601d402f82730bb9017e029807504ce126c03a83c3004209cc29185d68037133403f801a80a7008c485401b8046022c40587fb0a8e12ac00d84c30bfa188a00dc08b099a138c045807500a6006c27981c900be094411c80710eca203401183c1076a07dc4288195012a17743f8845906ca11145e58a5d03a2098204ac80d101610842e580950f9a05a40c787da80bf014c045880d003613cc266802300ea0f041da805f09c62e8c0fb8c210b261d945d4831308b21f343c088511085022e029801b09c2) (ReplayFast.packedGroup 6 0xfbc4948a7b01de31ac64f8a3308120e841cf800900921b2c26785830d5105265328a76828f049c080814707a2049c01680ad010e0044572414787a2049c01680ad1a2e180c65982a1020217dc243850b0036026e008809a826311842f04127975a045c5c48a6514c1045e0388ab8822b0f4441d86c30b7d043e1e88025015904362ff860b18b605341f2410b8b5a1132002c609074e0a4425d81fd0009041e12a8706820b0ef4036802507a20d141ef84870e1a0fb207cc4891961036e247806c80cb01140328395189a19fc305868b09f6316c268845d037e06f40ae80da819b316c268845d1ae20d2c0f480cd02ca194431640e780ca0f441ca8c4d0cfe182c34585e118b6134422e84e702ba03960f480db984a18ac26740d98cfe1a2c6f48029007e1a2415b805903ce35941e885bf01920ee435740bf8c1a1a3417d408d808a0232038c071085602fc111803100e2337c06c40bf844602fa06cc3cb044e02a205fc067011d02d622d80a984920f9465c82fe81372bcc515883b15c9024e5108011149101fe1e883e10d321a2c2df81770d3a17dc0148deb00fe3682038c09300e208ac53e4093843a01c45308a5300e214742084071843a01c4115809300222eb407c809a812701c401f806700a6061c1e8894d01262eb457a822316f612f46268d69064a19fc16e860b0d16134462d85bf1bd2033426286f0812703e428680930152026e1118b888127088c57340718456019c0298bf1182e03940778a110276061c0188071178e08bc0498ba101360efc2438cec80e30f4401480ef142a28441ca80710772142c6c6839d07de1a4c05d8d1d01ea2d2404f840901ee110c2df85f30d1a20ec17780b50d96160c05f4071805205dc6d081ff00e102ce6c684b901ee17cc05940a9815200a46d14053811e01b4029822315062b24022848f00c6250455c8df510aa042441e869b0d3205540ab86810c161a2c2688d7103d2036450e40d3959a089404740cf819e0042038c02907a236840f3807080a701b406d8053011e088c279848f03922ae46fa80110d361a6434e8251143a1a0434585f701a5036e04782231591014e036808f04462b24029808f044a29f2029c48f03922ae41df869d0bee1a64345869b0d0200a406d8d8d073a0fcc02940df81ba071a067c25101a502ce2468ac10316037c62d8b330c1d023e04780b300da039c55c843d07a22a8425e8c4d0cfe033c50e868b092a00fc6b485bf01ba102466240e7811e039c56640ed896603b2073c0b3011e001c07340ed8942144c07640e792861972067ca1d1596123406740c181aa2b32047c0e701660304036808f008a20f455d8bee811f2e2462e8afd011e2eb453080f9804e1a92060c0e7016601b407c80c1008a20f455d8b9e81f313cc07c802f097a066462e8abb0db22c4a07cc4f30c3e2b9a073c0b30456039c0368045107a1c42076c5a905320752073c22b17e2039630f8b1481870f441df869f0d361a6406e86810d1636342df83ef0185033e013803f07a204241df869b0d321a7406786810d1617dc0cc8d8d0b7e016425f862081b700fc1e88029077e042434d86990d021a2c6c6839d0742154c35340d5892a16a46718513053217541fe80e503a902de2868aaa816701b407380db016602dc55080d51571039e05980b71591036e05980b71599035625e80d48183147402283d1189a20f433f860b0d16316c268804108ba35c40ab81e9184a194432240b780da036c05b80c114c1038e2b4856b073d03065c480c1043a2eb206dc0b717d9034e01f80290d3e37a402c8149073902de036821d016d032e651818b03bd02de1e880b7091e37d434d86990d3a1a04305868b0bee032c0698063008a20f41f583cd09a2010422e8d71029a055c0f4856901b229146838a2e81b30e54014869f1b1a008458e8d8681a71a0400883d1072a2b7450f8ae51292251c01f80290d3e36346f48059073a03741f783f103f61c2c23c80b5159d032e6fa86990d16182c34d868100220f4406a802f189a12dc1cd80cb008a20f4268804108ba35c42db81e90d621b5c26740cb9456030457940b981ba032a05bcb9b01a6011441e83d101720efc53b80d9031602dc6b484bd182503660178ca31ad612f40ff8bbe81a70044588851d15dd02ce05982311572034c0598231143a01b428a848f01e903566fa802f1969034e05982311591033e01483d10d361a6434e86810d1617dc6c6839d0b7e37ac25f824c81970fbc23c40c19bea339441d40b3816601b41158ac91bea2a8c34e85f7153e20ec50e40bf873a0e6c2a983f10a5102e6022883d005e0f4434d86990d02182c345839d073601046b884bf166502de0a681511a0e2d1a029c03f1bd2014c02c40b3816602dc1158a1c816f01b46fa851306dd02d60328cd8816708ac564400180020352058c00101a502be0008472815b1434150408787a232cc07f850b010d0236324870881170f1c6ab859d032e1152036ca3b011602340368a9d00ba2d7a04dc69901361a2c2b48de88157119c2df409b80c6009c01f83d1072a1a6c34c869d0c161a2c2fb84d118b637a42df805903d20d2c06682010bbe0e9c31686db099e12bc1d88d410852059204ac027007e0f441ce8d690cfe1a2462f868b056e1a746f485bf18d20162046c06d043e2dca045c21d00d9)))) (q (q (ReplayFast.packedGroup 6 0x79c06482050c761b4463a84cf0a4a139c098840e804f00ac013804d000e009401f8061001e07241e883950bfe180c540860b0d1600842fb869b09a2038c66783e104aa01ea013c03d000e00ac012803f001e07241e8804d0bfe180c34585f70b7e1a14667805703ce0b740648027010e09440428048809b00ac66d8006807b00ac003803d1502358a01ec007001e07241e885f50d1a1bfc0358deb0b7e1a1406482dd03ce00f4024c2050102190a015ca61000e0f44016804900ee00ac0268a7d015a294a024c00707a200ac024805d14f901260168069012100ae02c80490056014c5f6402b801e00ac1168049011e0194088800700ee01c404b81048057001c024808f00ca049402783d11a0a01b4022802b137226d42448de31afe1a6447f869c80cb001c33e82eb00ca041c60d408f809201dc003808f14ba0134003802d001e0f4452780ad0cbd023e0248a61009f01dc003804d000e19d4092802d001e0f441128221174602b45ed4049809e0122032c007004a00fc00781c907a219f42ff860315021a2c2fb869b0b7e1a1466780571bc6079c16e80c9040a18ec3688c75186101260248bed0092001c047806507a20484092806d14aa00ac03fc02501f10196024800700ca0bac485800700ca0f4433e803f0c0617dc66781f70bfe1a2c34284cd05d6142c0248bf10dda003a032ca610093023c00383d1005a012403280ad0d5a2e8c0928aee80cb0194003800f0392037c01ec007001e072401e4065800e00b41e8806509e601a6056809280cb003c11280908093001c01683d100d2142c02484f3015a05240494049800e34cc00781c9009201fc53b404980ca0124048c011145501260038d5b00c20e541e88d330bfe196c540869b077e10fc2f084ad051e01b46f180650d1630d42a9804b0091023e110800e810f0bdc57d407f807a0352032c0071a6617fc540869b0c0617dc6ad821b0cb50166043800680a70404003402b824a046c3798bd8800f01c455c800700a610f40158a1d005201fc20280c300ca032c34080b2800f031c003807f022e13cc015800f039201c45658a1d091a01646ec407f80e200ac0c380d2800f01c4541800700e22ae4279804f002101961e88064800f014c0158187000e01c406040658bea1a3440a40598d361a6434e86810d1617dc06740538056061c029404f8432003a015c00f043201c40138acd155602dc55c807f1439009e112800e80330f2420286570151003e038800f00562a82007c0910056023c04d800f01fe0194013804f00321454279845f007e061c128807108321bd41b7893d12822acc56480f50b1a193c04a80d9096e12fc6c683f1088603dc2f9866d18d601645478201039a0452032c00f013600ac047809101fe013c1288181028d013e0c3825100e200640328acc803309440c08071009e2a0a007c0910056023c0c38071003203fc0078aca80cb003c0138c4d0cfe182c3458c5b019a039c07d8064801f018c013803f07a20e54480839d001e182c345802100be134462d8685077e058c0b0856903d21a742fb805919360804158400f804e24041ce8d8d0aa6018c01f83950be61a646f58059077e378c10081cb017e0b2c007405f8c161a2c0558c5a80330244013803f0056023c0c3807107a203fc00c8acb1592378c244869b0d321a74084869f0d021a2c2fb839d0b7e0164323840d00bd0066086809b0a2e0062086c02b018d03fe0158116818f01c45414019813600ac00c808e812301c450e802b81360944015805d0122031c06fcd6301ab0f442ff86030d1617dc62f868500d637ac6c5882b03ce0b7425585530981031e52380918056024431980911a2e026c015828f00ba2a0434d8dd914ee09440a08a7d01aa29ea048c06d013600ac0268d6304a20504540869b077e193c28584870122013c1c686f50bb616146898a88810b009401f83d10bfe180c540868b0bee1a6c34285bf00ae333c1f08dd9010900ae5c4802b013609440638a60814300040c1402b814200ac53083bd17d900ae04d806d14c200fc01583d1188e2a0434d89fd07c207dc2858afd01220462050c02b188e2a0434d86030bee17fc34580a100da0f446ec8a61007e16fc02b840901ba2fbc2028c9e8143037c05040c7808a00ac0308395188e112c4fe85ff040207e4305868b0042134462d845d0696031c2b4824081bf043468b40a181fe037a00cc2510302013c2518091071a0284372836106c60d7400c40df944600fc01583d11a2e17fc301868b0bee16fc06f805681ff026c04880168137026c07f80711555045618e831b05e60bc41d640ff81fe026c5bd40ff81fe045404d812700da0a3c0438633149d03fe093809b022a021c6b1860318be20ac25f84b701fe358c2ff868b186a329c1e88cb30a16012c03083950292293c221848902a105266b1860318be20ac25985ff0d161c3c2758684822b049c1ff8bc7013701c404d8aa1024e026c0478071143a20ec08a85f508121a046c683ef01de34720a3c071128604fc216409b824e026c523803d9ac6180c2fb85ff0d16329c2f2855307a200b4056803c8137049c5328147013601b41478a768137049c1e8802d015a040468b86030bee026c02585e5097e12dc6538cb315021a6c2ff868b186a29940a38061072a05242218de302a310fc2f0804987e2) (ReplayFast.packedGroup 6 0x13a40cd80431a5a0d341b64015812200140078223002a0204008801f000e2dd200fc4bd189a19fc30580071496267c4d18aeb0072074c1468d6103f208040b18161048100561138ba700222bb45d184a7149a00e41ed8ba7134e06045d78015176e0f2c0a1808b0952007c305868b18b613441d1816301c9007e29e8baf005217cc33f8deb189a0e6c06e8b7707de00cc0e18064802b0f6c01484270b2604ec018802b01de2ca423c83ef08920e6c02f867e8027001c5da400f801e0014009800f000a03cc0404013800e2a92007c00501222a9c0078a4d174e2d3c0088aed007213b2007c005001e02445538a4d004a2e9c008861915da00e4009810b176d004e00a8b29025a014a007c005001e02045dd400f800a0244008800f0026001c5528d6315021a6c00f8dd915a9007e6b185ff0c16294c5c98b50802700445538aed169e1a0c5d7400f80260014048801f1556001c1e98011174600bc097800e805f18646b18a81005a001c252801114960fb4575400f95d6003c593401f812200440028aed07b62a9c0168013094a2e8c6b1800f15022ca40978a4d0c320fb2009c0050122004c0178aab1746007c5e0402f97462edc5538b4f084e122c04a401f884e122404a4013812200145dd8619002602dc6b18a810d36378c5e04013805e02cc5544005800a008c0028be8801f36042ff8d4a800b004c00280111629001600780050026024453e8039107a2dca007c00f003e088c01f401f800a004c0038a6713ca27a40628abc8027007c1118013000a0044003851d15c1004e00f8223001e007c04880050a1a011c0088823002602a2023c00f003e00fe008810b079602d200fc091000a007c00780110a1a1284042848d00d900be1e982a6803f186400f8011001e0fa4252813f080a03bc639842303660dfc6e1401f801e042c11c40138022208c00940059822001401740138446004a002c005001e024400f8223012200140088823007e05f402c88330726013c0268113143600a401c8b93189e183427a8681073900fe048800f000a007c6758011038210d401a8135014e028200fc82318ba011a009cc3b026e004c67e8c71056a00fc164820f044e091400f40478022208c1c9804702fa016441982390b5a20d427b804d009e044c62780391435013e545807f1461013651b807f152d011e00888230472316401f80d1027100fe0c183e310a20d7c038401f842601c2002c02f003e088c1d7800f003e050c1e584a50122247448c808b0952290c48b891b07b60e4c5318045189a1a1c33f86390c161a2c61f80791ae2117411e823f02c211ac20584cf055e1b4c36d84e90009007e048800f0c32007c563810b17ae0724252802d188e17fc301860b1b0217dc538807f00722a340a6803f025e2d0a01fc1b703660374075805100aa095443385af1095007e30c8016801f003c5f8800f182e00440078091003e00fc58a848916e605646748a7c807f024400f8011001e001c023803f160a00cc0038a671bc6013401c83b90d3a2cec2fb812b1bbd00fe008803e808f00440038091160a2af402b8a66807f001c5828b8f008e299a00fcc11001f003c00f8023800e2f8a00fc01f0446003c0a2800f0122004400f850d1b361a6c34080070a3a2904570804d01e2363405c8b22801f2fa4605802f001e0244011801e805f0044586402b8072013c08e85f30cfe023404f8b54801f003c111801e801f0244008800f144e2b8c0ff801115c612f45138029030e2bfc1eb803f189a32a4017867f0d1206f40df868b056e16fc342805b081a0b4c35a400f803e00ac048801f00d2109c1c9809314862e2c01c80610c160abc26884f504aa003a049c09318ee29c2049c31914c501a621b8b9680c300a42f9867f1bd60e6c06e83ef006204ec68e80a516a9008e011802b844e2f5a011c09316d9007e048801f004600ac1e9800717ba296c24480988057001c55a4023803e024404d83d3005a001c218848917fd007e5638be90c3200441c9809100c2358c2ff86050dc2314405f8427005602ac1d584e90182008c061801f09ee021c51b8b4b0e2e01a200fcbd710ce007c12186f91096198c1918327109e214c19e82f48187358c3028c51004608845eb40c1891628dc034805f15b102fe5358b0917e60f6c0a440ab97d2358c3018c5f0dc217fc030861900220e4c048802b017e20ac27a80aa817f0044048839300c2358c2ff86e100560eac5fc8a7100be2c32015c4271bba00ac34b40b3891202aa058c5db0dca0d8c0da40ab894e217a054c02702fa20ca04dc007157d02660128430812b04946298022812705641e7401f9a5e15dc2b98c390a8a2194167884b003e21a2048cc0f000e300a047c32d0bb9021e01686c8810b026442f4081800e2e9203fc16b19b50066251801880e309f403f859b00e101fe4298253108d00be0178c4880f715a4385406580ca3472015c02b17ea0f6c57f407184aa2112000c001030901a60368b6080cb02c42094059804e054c56c405787aa01fa029c0ef1a71013e08e8660808f011c35e404d82be122467440498466340201ec3d502b21234237402b87a60f54581402782b2206a007c029194a0e72003c0070056336c003802b004e043c012803f00c2003c0e483d1072a17fc3018a810d1617dc34d85bf0d0a333c02b83df05ba)) (q (ReplayFast.packedGroup 5 0xe00b80150bf6001c000845f0006340409085ff0c06182c34585f7001a0f6462d8d711bd601ac6c980410d0a196c6c380e103ce2c5a001c017002a17ec0038001003a31ac00780030019001601280390bea18343374001800a004c00a806700ee024400b83db00020074013802f0c4a04cc08f80228003019c00085a1012e020c01485b1044a0062002c015004a00e4048801707b6035c375801d001e03bc09480050056006c28a84a7071a02c2015c0250dd6003c01c83db01ae0074033807704a2025c016802a8043089400540058052020c00d800500420032016c14d00fd000e01284ef0c0617dc2ff860b07b237ac00180a300d5008602283d9005a0e4c0318c47194e179407e85ff0aa612d411e868b0042038c6b8845d07ce326c03d86d3199217842be8608806310bc24a8d3b0bfe358a017c01f001e005c0898090804f05346758026800f001c5004029800e3042011c00717ad007e0038ac6803b001c5b6401b800e2eea00bc00717d100560038a708027001c605400f800e2d0a006c00717f1002e0038b9680132c34003c023003e004c005800900620f5401480ad0a3a001c5c8822301350006251813f18e610140778017006a02ec0d98665003a0d54000400b8012004c1288011000e2c1a004c01f0456026c009800709e600ec004800b160e0ee4076882a8017012c0038cdb160e2ffc4f882a910510026004800d001601b2006ccdb15021a6c0038dd90806300a005c009001601cc00d400b815e0026009800717fe019c12884f30076336c6538a8107de1a6c6f18c030012367459e811b0852002c04e806d01b60124043850b0b1a126c0478824801703a41ee89f302e603bc11a849d027a2e440da80bd03fe0dec1c0800f0656053c0f585028013004c0038bff19b62a0434d8de31806181467d806700522f54092849b001631ac59e8429001208945c8400b87ba004c128809d00da036c6cf8825029a052c04480148013280c01b867d0bfe30d4303863903fe280c006800b0012073c1818102803704fc01484a50b52006c22b850b0749004e01780128037006c2438386805f0874017821f0063001c602402f8046017404d402b82521aca002c50b0009007e0038a68802b10e42f7400f87020dec166400d80de315412d4005800a2f1c0488005001e0054006802b003e00ac036848d000e2bac0ac8ce9149500ae5db8075174d0036002800d00222eb2006c091000a003c00a8bbb001a089c5d1400d801a19ac574400d884e2d446c786b70bc600f42b589af07b6122c006401f80220202006c159084e363c09186b70d82182c2f1800d0c6a2c2c020807d08e2) (q (ReplayFast.packedGroup 2 0x1401080108007001400380030021001e00a80070e2e0032003c01b000b001410f8028800b087402e801e800708ac00f40018002007c001821d0035000e00b80150446002c18c822b0051000600a80070bf6003400083d90e1a0012000c0010006004c24a8405002e0054012800d15ae003c32b83b30061) (ReplayFast.packedGroup 0 0x300020022001c0170006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20886 : (runProg 6 (evenMask 217) (s20886,get4 s20886 0) p20886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h38 h55 h74 h85 h86 h100 h108 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s20886 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4692,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1003,(R (R (R Z6623 u55 55) u104 104) u119 119),Z1003,Z1003⟩,⟨(R u74 Z2150 74),(R Z7788 u99 99),(R u74 Z2150 74),(R u74 Z2150 74)⟩,Z3373⟩,⟨⟨Z343,Z5076,Z343,Z343⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6893 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2432,Z3633⟩,⟨⟨Z642,(R Z5918 u99 99),Z642,Z642⟩,⟨Z1500,(R Z7139 u99 99),Z1500,Z1500⟩,(R (R Z2779 u22 22) u38 38),Z3862⟩,⟨⟨Z774,Z6338,Z774,Z774⟩,⟨Z1644,Z7519,Z1644,Z1644⟩,(R u57 Z3118 57),Z4269⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4757 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 (R u85 Z1126 85) 86),(R Z6736 u68 68),(R u86 (R u85 Z1126 85) 86),(R u86 (R u85 Z1126 85) 86)⟩,(R u108 (R u100 Z2267 100) 108),Z3443⟩,⟨⟨(R u1 Z417 1),(R Z5135 u124 124),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1362 27),(R (R Z6957 u55 55) u119 119),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u128 (R u108 Z2473 108) 128),Z3694⟩,⟨⟨Z686,(R Z6012 u68 68),Z686,Z686⟩,⟨Z1529,(R (R Z7305 u55 55) u119 119),Z1529,Z1529⟩,(R u57 Z2924 57),Z3966⟩,⟨⟨Z811,(R Z6458 u99 99),Z811,Z811⟩,⟨(R Z1787 u36 36),(R (R Z7564 u55 55) u119 119),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z3192,Z4424⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4795 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1170 u21 21) u55 55),(R (R Z6797 u68 68) u99 99),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,Z2341,Z3512⟩,⟨⟨(R u74 Z510 74),(R Z5180 u124 124),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1385 91),(R Z7010 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2563 u52 52),Z3749⟩,⟨⟨Z711,(R (R Z6095 u55 55) u119 119),Z711,Z711⟩,⟨(R u27 Z1559 27),(R Z7374 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2945 121),(R Z4044 u8 8)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6513,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 Z1898 101),(R (R Z7676 u55 55) u119 119),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u128 Z3292 128),Z4508⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4887 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R (R (R Z6846 u55 55) u68 68) u98 98) u119 119),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,Z2383,Z3579⟩,⟨⟨Z582,Z5356,Z582,Z582⟩,⟨(R u27 Z1404 27),(R Z7086 u99 99),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u116 (R u100 Z2692 100) 116),Z3813⟩,⟨⟨Z742,Z6282,Z742,Z742⟩,⟨(R u91 Z1597 91),(R (R Z7453 u99 99) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2982 121),Z4168⟩,⟨⟨(R u86 Z927 86),(R Z6583 u99 99),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z7738 u98 98) u99 99),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z3319,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4708,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 Z1022 116),Z6663,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2170,(R Z7805 u104 104),Z2170,Z2170⟩,Z3380⟩,⟨⟨(R Z350 u69 69),(R Z5085 u124 124),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6923 u99 99),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2437,Z3641⟩,⟨⟨(R Z666 u69 69),(R Z5970 u68 68),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1506,(R Z7146 u104 104),Z1506,Z1506⟩,Z2800,Z3868⟩,⟨⟨Z783,Z6357,Z783,Z783⟩,⟨(R u128 Z1650 128),(R (R (R Z7529 u55 55) u98 98) u119 119),(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u121 Z3144 121),Z4296⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4765 u8 8) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 (R u85 Z1130 85) 86),(R Z6742 u68 68),(R u86 (R u85 Z1130 85) 86),(R u86 (R u85 Z1130 85) 86)⟩,(R u37 Z2285 37),Z3456⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5159,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1368 27),Z6976,(R u27 Z1368 27),(R u27 Z1368 27)⟩,Z2488,Z3713⟩,⟨⟨(R u74 Z698 74),(R (R (R Z6023 u55 55) u68 68) u119 119),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1538,(R Z7335 u104 104),Z1538,Z1538⟩,(R u57 Z2929 57),(R Z3988 u8 8)⟩,⟨⟨Z818,Z6469,Z818,Z818⟩,⟨(R u37 Z1879 37),(R Z7646 u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u128 Z3198 128),Z4452⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4827 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1182,(R (R Z6819 u68 68) u98 98),Z1182,Z1182⟩,(R Z2350 u38 38),Z3543⟩,⟨⟨(R u27 Z522 27),Z5189,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1390 91),(R (R Z7025 u55 55) u119 119),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u116 Z2580 116),Z3763⟩,⟨⟨Z717,Z6115,Z717,Z717⟩,⟨(R u27 Z1566 27),(R (R Z7395 u55 55) u119 119),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u57 Z2949 57),Z4100⟩,⟨⟨Z883,(R (R Z6526 u55 55) u119 119),Z883,Z883⟩,⟨(R u101 Z1939 101),(R (R Z7688 u98 98) u99 99),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u128 Z3299 128),Z4532⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4899 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1232,(R (R (R (R Z6854 u55 55) u68 68) u99 99) u119 119),Z1232,Z1232⟩,Z2392,Z3595⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z5370 u124 124),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1425 91),(R Z7108 u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u37 Z2708 37),Z3823⟩,⟨⟨Z750,Z6305,Z750,Z750⟩,⟨Z1614,(R Z7462 u104 104),Z1614,Z1614⟩,(R u57 (R u27 Z3014 27) 57),Z4184⟩,⟨⟨(R u27 Z954 27),(R Z6591 u99 99),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u57 Z2070 57),(R (R (R (R Z7746 u55 55) u98 98) u104 104) u119 119),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3337,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4724 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 (R u85 Z1069 85) 86),(R (R Z6701 u55 55) u119 119),(R u86 (R u85 Z1069 85) 86),(R u86 (R u85 Z1069 85) 86)⟩,⟨(R u108 Z2203 108),(R (R (R Z7815 u55 55) u104 104) u119 119),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3386⟩,⟨⟨Z387,Z5106,Z387,Z387⟩,⟨Z1322,Z6935,Z1322,Z1322⟩,(R (R Z2456 u44 44) u64 64),Z3651⟩,⟨⟨Z671,(R Z5986 u68 68),Z671,Z671⟩,⟨Z1513,Z7160,Z1513,Z1513⟩,(R (R (R Z2884 u52 52) u55 55) u64 64),Z3876⟩,⟨⟨Z790,Z6377,Z790,Z790⟩,⟨Z1659,(R (R (R Z7537 u55 55) u99 99) u119 119),Z1659,Z1659⟩,Z3177,(R Z4304 u124 124)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4777 u8 8),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u86 Z1137 86),(R (R Z6771 u68 68) u104 104),(R u86 Z1137 86),(R u86 Z1137 86)⟩,(R u101 Z2307 101),Z3470⟩,⟨⟨(R u74 Z498 74),Z5164,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1377 27),Z6986,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2537,Z3721⟩,⟨⟨(R u74 Z702 74),Z6044,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1542,(R Z7344 u99 99),Z1542,Z1542⟩,(R u121 Z2933 121),(R Z4008 u8 8)⟩,⟨⟨Z823,(R (R Z6486 u55 55) u119 119),Z823,Z823⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7655 u99 99),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z3204,Z4468⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z4853 u8 8),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1201,(R Z6824 u68 68),Z1201,Z1201⟩,Z2374,Z3551⟩,⟨⟨(R u91 Z550 91),Z5206,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1395 27),(R Z7059 u99 99),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R Z2646 u99 99) u119 119),Z3784⟩,⟨⟨Z726,Z6233,Z726,Z726⟩,⟨(R u91 Z1580 91),(R (R Z7432 u55 55) u119 119),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u57 Z2953 57),Z4128⟩,⟨⟨(R Z905 u22 22),(R Z6546 u98 98),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u37 Z1959 37),(R Z7700 u99 99),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u128 Z3306 128),Z4548⟩⟩,⟨⟨⟨(R u86 Z287 86),Z5065,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 Z1240 86),(R (R (R (R Z6861 u55 55) u68 68) u104 104) u119 119),(R u86 Z1240 86),(R u86 Z1240 86)⟩,Z2406,Z3603⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z5388,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1450,Z7113,Z1450,Z1450⟩,(R u101 (R u85 Z2745 85) 101),Z3833⟩,⟨⟨Z758,(R Z6317 u104 104),Z758,Z758⟩,⟨(R Z1628 u64 64),Z7480,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u121 (R u91 Z3041 91) 121),Z4228⟩,⟨⟨(R u91 Z980 91),(R (R (R Z6595 u55 55) u99 99) u119 119),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2122,(R (R (R Z7766 u55 55) u98 98) u119 119),Z2122,Z2122⟩,Z3343,Z4660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4752 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 (R u85 Z1122 85) 86),(R (R Z6721 u68 68) u98 98),(R u86 (R u85 Z1122 85) 86),(R u86 (R u85 Z1122 85) 86)⟩,⟨(R u108 Z2256 108),(R (R Z7846 u55 55) u119 119),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3433⟩,⟨⟨(R Z403 u104 104),(R Z5112 u124 124),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u74 Z1347 74),Z6940,(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2465,Z3689⟩,⟨⟨Z679,(R (R Z5998 u68 68) u104 104),Z679,Z679⟩,⟨(R Z1524 u22 22),(R Z7297 u98 98),(R Z1524 u22 22),(R Z1524 u22 22)⟩,(R u57 Z2915 57),Z3882⟩,⟨⟨(R Z799 u8 8),(R (R Z6394 u55 55) u119 119),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7552,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z3181 u64 64),Z4400⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4785 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1147 86),(R Z6790 u68 68),(R u86 Z1147 86),(R u86 Z1147 86)⟩,(R u101 Z2317 101),Z3495⟩,⟨⟨(R u74 Z506 74),Z5172,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1381 91),(R (R (R Z6999 u55 55) u98 98) u119 119),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2558,Z3743⟩,⟨⟨Z707,Z6078,Z707,Z707⟩,⟨Z1549,(R Z7365 u99 99),Z1549,Z1549⟩,(R u121 Z2940 121),(R Z4028 u8 8)⟩,⟨⟨Z828,(R Z6495 u98 98),Z828,Z828⟩,⟨(R u101 Z1892 101),(R Z7664 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z3237 u55 55),Z4492⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4874 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1219,(R (R (R Z6837 u55 55) u68 68) u119 119),Z1219,Z1219⟩,Z2379,Z3572⟩,⟨⟨(R u91 Z558 91),(R Z5349 u124 124),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1400 27),(R Z7074 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u116 (R u100 Z2683 100) 116),Z3791⟩,⟨⟨Z733,(R Z6258 u99 99),Z733,Z733⟩,⟨(R u91 Z1590 91),(R (R Z7444 u98 98) u99 99),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2978 121),Z4148⟩,⟨⟨(R u86 Z914 86),(R (R (R Z6564 u55 55) u98 98) u119 119),(R u86 Z914 86),(R u86 Z914 86)⟩,⟨(R u37 Z1971 37),(R (R Z7725 u55 55) u119 119),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u128 (R Z3313 u124 124) 128),Z4604⟩⟩,⟨⟨⟨(R Z322 u8 8),Z5071,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1247,(R Z6875 u68 68),Z1247,Z1247⟩,Z2427,Z3616⟩,⟨⟨Z621,(R Z5416 u124 124),Z621,Z621⟩,⟨(R Z1473 u21 21),(R (R Z7128 u98 98) u99 99),(R Z1473 u21 21),(R Z1473 u21 21)⟩,Z2764,Z3858⟩,⟨⟨Z768,Z6328,Z768,Z768⟩,⟨(R Z1632 u64 64),Z7509,(R Z1632 u64 64),(R Z1632 u64 64)⟩,Z3105,Z4248⟩,⟨⟨Z992,(R Z6617 u104 104),Z992,Z992⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R (R (R Z7774 u55 55) u99 99) u104 104) u119 119),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,Z3355,Z4676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1006,(R (R (R Z6624 u55 55) u104 104) u119 119),Z1006,Z1006⟩,⟨(R u108 Z2155 108),(R (R (R Z7789 u55 55) u99 99) u119 119),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3375⟩,⟨⟨(R Z347 u69 69),Z5077,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6899 u55 55) u119 119),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2433,Z3635⟩,⟨⟨Z643,(R Z5919 u99 99),Z643,Z643⟩,⟨Z1501,(R Z7140 u99 99),Z1501,Z1501⟩,(R u86 Z2788 86),Z3863⟩,⟨⟨Z775,Z6339,Z775,Z775⟩,⟨(R u128 Z1647 128),(R (R Z7520 u55 55) u119 119),(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u57 Z3123 57),Z4271⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4759 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u86 (R u85 Z1127 85) 86),(R (R Z6738 u68 68) u98 98),(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,(R (R u108 Z2272 108) u124 124),Z3445⟩,⟨⟨(R Z429 u10 10),Z5136,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u27 Z1363 27),(R Z6972 u98 98),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u108 Z2474 108),Z3696⟩,⟨⟨Z687,(R Z6018 u68 68),Z687,Z687⟩,⟨(R u86 Z1531 86),(R Z7311 u99 99),(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R u57 Z2925 57),(R Z3976 u8 8)⟩,⟨⟨Z814,(R Z6459 u99 99),Z814,Z814⟩,⟨(R Z1788 u36 36),(R (R Z7641 u55 55) u119 119),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u128 Z3195 128),Z4428⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4797 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1173 u55 55),(R (R Z6798 u68 68) u104 104),(R Z1173 u55 55),(R Z1173 u55 55)⟩,Z2342,Z3514⟩,⟨⟨(R u74 Z511 74),Z5181,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1387 91),(R Z7011 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2565 u52 52),Z3750⟩,⟨⟨Z712,(R (R Z6096 u55 55) u119 119),Z712,Z712⟩,⟨(R u27 Z1560 27),(R (R (R Z7375 u55 55) u104 104) u119 119),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2946,(R Z4048 u8 8)⟩,⟨⟨(R u65 Z866 65),Z6522,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1899 101),Z7679,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u128 Z3293 128),Z4512⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4888 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u86 Z1228 86),(R (R (R Z6848 u68 68) u99 99) u104 104),(R u86 Z1228 86),(R u86 Z1228 86)⟩,Z2386,Z3589⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z5360 u124 124),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1421 91),(R Z7087 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R u116 Z2695 116) u124 124),Z3814⟩,⟨⟨Z744,(R (R Z6286 u55 55) u119 119),Z744,Z744⟩,⟨(R u91 Z1598 91),(R Z7455 u99 99),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2998 u124 124),Z4172⟩,⟨⟨Z933,(R Z6584 u99 99),Z933,Z933⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R (R (R Z7739 u55 55) u98 98) u99 99) u119 119),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3321,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4712 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 Z1028 116),Z6664,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2181,(R (R (R Z7806 u55 55) u104 104) u119 119),Z2181,Z2181⟩,Z3382⟩,⟨⟨(R Z352 u69 69),Z5086,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6924 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2439,Z3642⟩,⟨⟨(R Z668 u69 69),(R Z5973 u68 68),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1507,(R Z7149 u104 104),Z1507,Z1507⟩,Z2859,Z3873⟩,⟨⟨Z784,Z6358,Z784,Z784⟩,⟨(R u128 Z1651 128),(R (R Z7531 u99 99) u104 104),(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z3155,Z4300⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4766 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 (R u85 Z1131 85) 86),(R Z6745 u68 68),(R u86 (R u85 Z1131 85) 86),(R u86 (R u85 Z1131 85) 86)⟩,(R u37 Z2291 37),Z3460⟩,⟨⟨(R u65 Z443 65),Z5161,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1369 27),(R (R Z6980 u55 55) u119 119),(R u27 Z1369 27),(R u27 Z1369 27)⟩,(R u57 Z2490 57),Z3716⟩,⟨⟨Z699,Z6038,Z699,Z699⟩,⟨Z1539,Z7338,Z1539,Z1539⟩,(R u121 Z2930 121),(R Z3996 u8 8)⟩,⟨⟨Z819,Z6470,Z819,Z819⟩,⟨(R u37 Z1880 37),(R Z7649 u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u128 Z3199 128),Z4456⟩⟩,⟨⟨⟨Z113,(R Z4834 u8 8),Z113,Z113⟩,⟨(R u85 Z1186 85),(R (R Z6820 u68 68) u99 99),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R Z2353 u38 38),Z3546⟩,⟨⟨(R u27 Z524 27),(R Z5190 u124 124),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1391 91),(R (R Z7029 u55 55) u119 119),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2592 u98 98),Z3764⟩,⟨⟨Z721,Z6121,Z721,Z721⟩,⟨(R u27 Z1570 27),(R Z7403 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u57 Z2950 57),Z4108⟩,⟨⟨Z887,(R (R Z6534 u98 98) u99 99),Z887,Z887⟩,⟨(R u101 Z1940 101),(R Z7691 u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u128 Z3300 128),Z4536⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z5059,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1234,(R (R Z6857 u68 68) u104 104),Z1234,Z1234⟩,Z2395,Z3596⟩,⟨⟨(R u108 Z598 108),Z5371,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1426 91),(R Z7109 u99 99),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u101 Z2732 101),Z3828⟩,⟨⟨Z752,Z6306,Z752,Z752⟩,⟨Z1617,(R Z7465 u104 104),Z1617,Z1617⟩,(R u57 (R u27 Z3015 27) 57),Z4188⟩,⟨⟨(R u91 Z967 91),(R Z6592 u99 99),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u57 Z2074 57),(R Z7754 u98 98),(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3339,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4728 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 (R u85 Z1070 85) 86),(R (R Z6702 u55 55) u119 119),(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨(R Z2222 u99 99),Z7834,(R Z2222 u99 99),(R Z2222 u99 99)⟩,Z3390⟩,⟨⟨Z393,Z5107,Z393,Z393⟩,⟨Z1329,(R Z6936 u98 98),Z1329,Z1329⟩,(R (R Z2458 u44 44) u64 64),Z3661⟩,⟨⟨Z673,(R (R Z5989 u68 68) u98 98),Z673,Z673⟩,⟨Z1516,(R (R Z7165 u55 55) u119 119),Z1516,Z1516⟩,(R u128 (R u116 Z2896 116) 128),Z3879⟩,⟨⟨Z793,Z6381,Z793,Z793⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7541 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z3178,Z4308⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4780 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1138 86),(R (R (R Z6777 u55 55) u68 68) u119 119),(R u86 Z1138 86),(R u86 Z1138 86)⟩,(R u101 Z2310 101),Z3472⟩,⟨⟨(R u74 Z499 74),Z5165,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1378 91),(R (R Z6990 u55 55) u119 119),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2541,Z3722⟩,⟨⟨(R u74 Z703 74),Z6054,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u86 Z1543 86),Z7347,(R u86 Z1543 86),(R u86 Z1543 86)⟩,(R u121 Z2934 121),(R Z4016 u8 8)⟩,⟨⟨Z825,(R (R Z6488 u55 55) u119 119),Z825,Z825⟩,⟨(R u101 Z1889 101),(R Z7657 u99 99),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z3209,Z4472⟩⟩,⟨⟨⟨Z149,(R Z4855 u8 8),Z149,Z149⟩,⟨Z1206,(R (R (R Z6827 u55 55) u68 68) u119 119),Z1206,Z1206⟩,Z2376,Z3564⟩,⟨⟨(R u91 Z554 91),Z5340,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1397 27),(R Z7060 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u116 (R u100 Z2676 100) 116),Z3786⟩,⟨⟨Z728,Z6234,Z728,Z728⟩,⟨(R u91 Z1584 91),(R Z7434 u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 Z2954 57),Z4136⟩,⟨⟨(R Z906 u22 22),(R Z6558 u98 98),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 Z1960 37),(R Z7702 u99 99),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u128 Z3310 128),Z4552⟩⟩,⟨⟨⟨(R u86 Z293 86),Z5066,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u86 Z1241 86),(R Z6869 u68 68),(R u86 Z1241 86),(R u86 Z1241 86)⟩,Z2418,Z3613⟩,⟨⟨(R u108 Z610 108),(R Z5400 u124 124),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1457,Z7115,Z1457,Z1457⟩,Z2753,Z3835⟩,⟨⟨Z759,(R Z6318 u104 104),Z759,Z759⟩,⟨(R Z1629 u64 64),(R (R Z7486 u55 55) u119 119),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64),Z4232⟩,⟨⟨(R u91 Z982 91),(R (R (R Z6596 u55 55) u99 99) u119 119),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2134,(R (R Z7770 u99 99) u104 104),Z2134,Z2134⟩,Z3351,(R Z4664 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4754 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 (R u85 Z1123 85) 86),(R (R Z6723 u68 68) u104 104),(R u86 (R u85 Z1123 85) 86),(R u86 (R u85 Z1123 85) 86)⟩,(R u108 (R u100 Z2258 100) 108),Z3437⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z5114,(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨Z1348,Z6941,Z1348,Z1348⟩,(R u128 (R u108 Z2467 108) 128),Z3690⟩,⟨⟨Z680,(R (R Z5999 u68 68) u104 104),Z680,Z680⟩,⟨(R Z1525 u22 22),(R Z7298 u99 99),(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u57 Z2917 57),Z3883⟩,⟨⟨(R Z801 u8 8),(R (R Z6396 u55 55) u119 119),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7555 u55 55) u119 119),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u128 Z3186 128),Z4404⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4786 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1148,(R (R (R Z6791 u55 55) u68 68) u119 119),Z1148,Z1148⟩,(R u101 Z2322 101),Z3508⟩,⟨⟨(R u74 Z507 74),(R Z5175 u124 124),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1382 91),(R Z7004 u99 99),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2559,Z3745⟩,⟨⟨(R u74 Z708 74),Z6080,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1553,(R Z7367 u99 99),Z1553,Z1553⟩,(R u121 Z2941 121),(R Z4032 u8 8)⟩,⟨⟨Z829,Z6509,Z829,Z829⟩,⟨(R u101 Z1894 101),(R (R (R Z7665 u55 55) u104 104) u119 119),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u128 Z3240 128),Z4496⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4876 u8 8),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R (R Z6839 u68 68) u98 98) u99 99),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,Z2380,Z3574⟩,⟨⟨Z560,Z5350,Z560,Z560⟩,⟨(R u27 Z1401 27),Z7079,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u116 (R u100 Z2685 100) 116),Z3792⟩,⟨⟨Z735,(R Z6261 u104 104),Z735,Z735⟩,⟨(R u91 Z1591 91),(R Z7447 u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2979 121),Z4156⟩,⟨⟨(R u86 Z920 86),(R (R Z6570 u99 99) u104 104),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u37 Z1973 37),(R (R Z7730 u55 55) u119 119),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u128 (R Z3315 u124 124) 128),Z4608⟩⟩,⟨⟨⟨(R Z323 u8 8),Z5072,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1252,(R (R (R Z6876 u55 55) u68 68) u119 119),Z1252,Z1252⟩,Z2429,Z3619⟩,⟨⟨Z631,Z5417,Z631,Z631⟩,⟨(R u85 Z1481 85),(R Z7134 u98 98),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R (R Z2776 u22 22) u38 38),Z3859⟩,⟨⟨Z770,Z6330,Z770,Z770⟩,⟨Z1635,(R (R Z7510 u55 55) u119 119),Z1635,Z1635⟩,(R u57 Z3106 57),Z4252⟩,⟨⟨Z995,(R Z6619 u104 104),Z995,Z995⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z7782 u99 99),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,Z3357,Z4680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4700 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1011 u52 52),Z6654,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R (R (R Z7794 u55 55) u99 99) u119 119),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,Z3376⟩,⟨⟨(R Z348 u69 69),Z5079,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6917,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2434,Z3637⟩,⟨⟨Z647,(R Z5957 u68 68),Z647,Z647⟩,⟨Z1503,(R Z7142 u99 99),Z1503,Z1503⟩,(R u86 Z2794 86),Z3864⟩,⟨⟨Z776,(R (R Z6342 u55 55) u119 119),Z776,Z776⟩,⟨(R u128 Z1648 128),(R (R Z7522 u98 98) u99 99),(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u121 Z3132 121),Z4272⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4761 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 (R u85 Z1128 85) 86),(R (R Z6739 u68 68) u99 99),(R u86 (R u85 Z1128 85) 86),(R u86 (R u85 Z1128 85) 86)⟩,Z2276,Z3446⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5137,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1364 27),(R Z6973 u99 99),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u128 Z2477 128),Z3708⟩,⟨⟨Z691,(R (R (R Z6021 u55 55) u68 68) u119 119),Z691,Z691⟩,⟨Z1536,Z7317,Z1536,Z1536⟩,(R u57 Z2926 57),(R Z3980 u8 8)⟩,⟨⟨Z815,(R Z6461 u104 104),Z815,Z815⟩,⟨(R Z1789 u36 36),(R (R Z7643 u98 98) u99 99),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u128 Z3196 128),Z4444⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4815 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1174 u21 21) u55 55),(R Z6801 u68 68),(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,Z2345,Z3539⟩,⟨⟨(R u27 Z515 27),Z5182,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1388 91),(R Z7013 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u116 Z2568 116),Z3756⟩,⟨⟨(R u74 Z715 74),Z6110,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1564 27),Z7385,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u57 Z2947 57),Z4052⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6523,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 Z1901 101),(R (R Z7680 u55 55) u119 119),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u128 Z3294 128),Z4524⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4890 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u86 Z1229 86),(R (R Z6851 u68 68) u99 99),(R u86 Z1229 86),(R u86 Z1229 86)⟩,Z2388,Z3591⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z5361,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1422 91),Z7092,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2700,Z3816⟩,⟨⟨Z747,Z6293,Z747,Z747⟩,⟨Z1606,(R Z7456 u99 99),Z1606,Z1606⟩,(R u57 (R u27 Z3003 27) 57),Z4176⟩,⟨⟨(R u27 Z941 27),(R Z6589 u99 99),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z7742 u98 98) u104 104),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,Z3322,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4716,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 Z1033 116),(R (R Z6666 u55 55) u119 119),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z2188,(R Z7809 u104 104),Z2188,Z2188⟩,Z3384⟩,⟨⟨Z381,Z5087,Z381,Z381⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6926,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2444,Z3644⟩,⟨⟨(R Z669 u69 69),(R Z5974 u68 68),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1510,(R (R (R Z7150 u55 55) u104 104) u119 119),Z1510,Z1510⟩,Z2875,Z3874⟩,⟨⟨Z787,(R Z6362 u98 98),Z787,Z787⟩,⟨(R u128 Z1652 128),(R Z7534 u99 99),(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z3158,(R Z4301 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4767 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1132 86),(R (R (R Z6746 u55 55) u68 68) u119 119),(R u86 Z1132 86),(R u86 Z1132 86)⟩,(R u37 Z2296 37),Z3463⟩,⟨⟨(R u74 Z488 74),(R Z5162 u124 124),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1371 27),(R Z6982 u98 98),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u57 Z2493 57),Z3718⟩,⟨⟨Z700,Z6040,Z700,Z700⟩,⟨(R u86 Z1540 86),(R (R Z7341 u55 55) u119 119),(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R u121 Z2931 121),(R Z4000 u8 8)⟩,⟨⟨Z820,Z6473,Z820,Z820⟩,⟨(R u37 Z1881 37),(R (R (R Z7650 u55 55) u98 98) u119 119),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u128 Z3200 128),(R Z4460 u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4838 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1188 85),(R (R Z6821 u68 68) u104 104),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R Z2354 u38 38),Z3547⟩,⟨⟨(R u27 Z531 27),(R Z5191 u124 124),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1393 91),(R (R Z7034 u55 55) u119 119),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2594,Z3776⟩,⟨⟨Z724,(R (R Z6161 u55 55) u119 119),Z724,Z724⟩,⟨(R u27 Z1571 27),(R (R Z7409 u55 55) u119 119),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u57 Z2951 57),(R Z4112 u124 124)⟩,⟨⟨Z898,(R (R Z6538 u98 98) u104 104),Z898,Z898⟩,⟨(R u101 Z1941 101),(R (R (R Z7695 u55 55) u98 98) u119 119),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u128 Z3304 128),Z4540⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z5061,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u86 Z1238 86),(R (R Z6858 u68 68) u104 104),(R u86 Z1238 86),(R u86 Z1238 86)⟩,Z2401,Z3598⟩,⟨⟨(R u74 Z603 74),Z5372,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1428 91),(R Z7110 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u101 Z2734 101),Z3829⟩,⟨⟨Z754,Z6308,Z754,Z754⟩,⟨Z1618,(R (R (R Z7466 u55 55) u104 104) u119 119),Z1618,Z1618⟩,(R u121 (R u91 Z3038 91) 121),Z4208⟩,⟨⟨(R u91 Z971 91),(R (R (R Z6593 u55 55) u99 99) u119 119),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2093 121),(R (R (R Z7757 u55 55) u98 98) u119 119),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3340,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4749 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 (R u85 Z1072 85) 86),(R (R Z6703 u55 55) u119 119),(R u86 (R u85 Z1072 85) 86),(R u86 (R u85 Z1072 85) 86)⟩,⟨(R u108 (R u100 Z2251 100) 108),(R (R Z7835 u55 55) u119 119),(R u108 (R u100 Z2251 100) 108),(R u108 (R u100 Z2251 100) 108)⟩,Z3401⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z5108,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1330 u10 10),(R Z6937 u99 99),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u108 Z2462 108),Z3663⟩,⟨⟨Z674,(R (R Z5990 u68 68) u98 98),Z674,Z674⟩,⟨Z1519,(R (R Z7170 u55 55) u119 119),Z1519,Z1519⟩,(R u116 Z2898 116),Z3880⟩,⟨⟨Z796,Z6392,Z796,Z796⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7543 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z3179 u64 64),Z4380⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4782 u8 8),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u86 Z1139 86),(R (R Z6783 u68 68) u98 98),(R u86 Z1139 86),(R u86 Z1139 86)⟩,(R u101 Z2311 101),Z3475⟩,⟨⟨(R u74 Z501 74),Z5170,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1379 91),(R (R Z6992 u98 98) u99 99),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2547,Z3724⟩,⟨⟨(R u74 Z704 74),Z6060,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u86 Z1544 86),(R Z7356 u98 98),(R u86 Z1544 86),(R u86 Z1544 86)⟩,(R u121 Z2936 121),(R Z4020 u8 8)⟩,⟨⟨Z826,(R Z6493 u98 98),Z826,Z826⟩,⟨(R u101 Z1890 101),(R (R (R Z7658 u55 55) u99 99) u119 119),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R (R Z3233 u55 55) u64 64),Z4484⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4857 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1208,(R (R Z6829 u68 68) u98 98),Z1208,Z1208⟩,Z2377,Z3566⟩,⟨⟨(R u91 Z555 91),Z5341,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1398 27),Z7070,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u116 (R u100 Z2679 100) 116),Z3787⟩,⟨⟨Z729,Z6237,Z729,Z729⟩,⟨(R u91 Z1585 91),(R Z7435 u99 99),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 Z2955 57),Z4140⟩,⟨⟨(R Z908 u22 22),(R (R (R Z6561 u55 55) u98 98) u119 119),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 Z1962 37),(R (R (R Z7703 u55 55) u99 99) u119 119),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u128 (R Z3311 u124 124) 128),Z4596⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5067,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u86 Z1243 86),(R Z6871 u68 68),(R u86 Z1243 86),(R u86 Z1243 86)⟩,Z2420,Z3614⟩,⟨⟨Z618,Z5401,Z618,Z618⟩,⟨(R Z1469 u21 21),(R (R Z7116 u55 55) u119 119),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2754,Z3839⟩,⟨⟨Z763,Z6325,Z763,Z763⟩,⟨(R Z1630 u64 64),(R Z7503 u99 99),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R (R Z3076 u44 44) u52 52),Z4236⟩,⟨⟨Z985,(R Z6605 u104 104),Z985,Z985⟩,⟨(R (R Z2139 u10 10) u44 44),(R (R Z7771 u99 99) u104 104),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,Z3352,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4755 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 (R u85 Z1124 85) 86),(R (R (R Z6729 u55 55) u68 68) u119 119),(R u86 (R u85 Z1124 85) 86),(R u86 (R u85 Z1124 85) 86)⟩,(R u108 (R u100 Z2260 100) 108),Z3439⟩,⟨⟨(R (R Z405 u68 68) u104 104),Z5131,(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨(R u74 Z1350 74),(R (R Z6944 u55 55) u119 119),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u108 Z2468 108),Z3691⟩,⟨⟨Z681,(R (R Z6000 u68 68) u104 104),Z681,Z681⟩,⟨(R Z1526 u22 22),Z7301,(R Z1526 u22 22),(R Z1526 u22 22)⟩,(R u57 Z2918 57),Z3884⟩,⟨⟨Z806,Z6449,Z806,Z806⟩,⟨(R (R Z1735 u36 36) u38 38),Z7558,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u128 Z3187 128),Z4408⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4787 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1154,(R Z6795 u68 68),Z1154,Z1154⟩,Z2329,Z3509⟩,⟨⟨(R u74 Z508 74),Z5176,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1383 91),(R Z7006 u99 99),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2560,Z3746⟩,⟨⟨(R u74 Z709 74),(R (R Z6093 u55 55) u119 119),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1554 27),(R (R (R Z7368 u55 55) u99 99) u119 119),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2942 121),(R Z4036 u8 8)⟩,⟨⟨(R u1 Z833 1),Z6510,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u101 Z1895 101),Z7673,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u128 Z3247 128),Z4500⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4882 u8 8),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z6842 u68 68) u98 98),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,Z2381,Z3575⟩,⟨⟨Z565,Z5351,Z565,Z565⟩,⟨(R u27 Z1402 27),Z7083,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u116 Z2686 116),Z3810⟩,⟨⟨Z738,Z6270,Z738,Z738⟩,⟨(R u91 Z1592 91),(R Z7450 u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2980 121),Z4160⟩,⟨⟨(R u86 Z922 86),(R Z6578 u99 99),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u101 Z1999 101),(R (R Z7735 u98 98) u99 99),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u128 (R Z3316 u124 124) 128),Z4616⟩⟩,⟨⟨⟨(R Z324 u8 8),Z5074,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1254,(R (R (R Z6881 u55 55) u68 68) u119 119),Z1254,Z1254⟩,Z2430,Z3620⟩,⟨⟨Z639,(R Z5829 u124 124),Z639,Z639⟩,⟨(R u85 Z1493 85),(R (R (R Z7135 u55 55) u98 98) u119 119),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R (R Z2777 u22 22) u38 38),Z3860⟩,⟨⟨Z772,Z6332,Z772,Z772⟩,⟨(R u128 Z1641 128),(R Z7512 u98 98),(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u57 Z3111 57),Z4260⟩,⟨⟨Z1000,(R (R (R Z6621 u55 55) u104 104) u119 119),Z1000,Z1000⟩,⟨(R u108 Z2144 108),(R Z7784 u99 99),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3359,(R Z4684 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4704,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1014 u52 52),Z6656,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z7803 u104 104),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,Z3378⟩,⟨⟨(R Z349 u69 69),Z5081,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6921,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2435,Z3639⟩,⟨⟨(R Z665 u69 69),(R Z5965 u68 68),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1504,(R (R (R Z7143 u55 55) u99 99) u119 119),Z1504,Z1504⟩,(R u86 Z2797 86),Z3866⟩,⟨⟨Z777,Z6353,Z777,Z777⟩,⟨Z1649,(R Z7528 u98 98),Z1649,Z1649⟩,(R u121 Z3138 121),Z4292⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4764 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 (R u85 Z1129 85) 86),(R (R Z6740 u68 68) u104 104),(R u86 (R u85 Z1129 85) 86),(R u86 (R u85 Z1129 85) 86)⟩,(R u37 Z2278 37),Z3449⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5158,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1367 27),(R Z6974 u104 104),(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R u128 (R u108 Z2480 108) 128),Z3712⟩,⟨⟨(R Z694 u10 10),(R (R (R Z6022 u55 55) u68 68) u119 119),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u86 Z1537 86),(R Z7334 u99 99),(R u86 Z1537 86),(R u86 Z1537 86)⟩,(R u57 Z2928 57),(R Z3984 u8 8)⟩,⟨⟨Z817,(R Z6464 u104 104),Z817,Z817⟩,⟨(R u37 Z1878 37),(R (R Z7644 u98 98) u104 104),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u128 Z3197 128),Z4448⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4822 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1177 85),(R (R (R Z6804 u55 55) u68 68) u119 119),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2348,Z3540⟩,⟨⟨(R u27 Z518 27),(R Z5187 u124 124),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1389 91),(R (R (R Z7014 u55 55) u104 104) u119 119),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u116 Z2578 116),Z3762⟩,⟨⟨(R u74 Z716 74),Z6113,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1565 27),(R (R Z7386 u55 55) u119 119),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u57 Z2948 57),Z4072⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z6525 u55 55) u119 119),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z7685 u55 55) u119 119),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u128 Z3298 128),Z4528⟩⟩,⟨⟨⟨Z247,(R (R Z4898 u8 8) u124 124),Z247,Z247⟩,⟨(R u86 Z1230 86),(R (R Z6853 u68 68) u99 99),(R u86 Z1230 86),(R u86 Z1230 86)⟩,Z2389,Z3593⟩,⟨⟨(R u74 Z592 74),Z5362,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1423 91),(R (R Z7093 u55 55) u119 119),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u37 Z2706 37),Z3817⟩,⟨⟨Z749,Z6301,Z749,Z749⟩,⟨Z1608,(R (R (R Z7459 u55 55) u99 99) u119 119),Z1608,Z1608⟩,(R u57 (R u27 Z3012 27) 57),(R Z4180 u124 124)⟩,⟨⟨(R u27 Z945 27),(R Z6590 u99 99),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u57 Z2067 57),(R (R Z7745 u98 98) u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3327,(R Z4640 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4720,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1036 u68 68),(R (R Z6684 u55 55) u119 119),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z2193 u44 44),(R (R (R Z7810 u55 55) u104 104) u119 119),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3385⟩,⟨⟨Z382,Z5103,Z382,Z382⟩,⟨Z1307,(R (R Z6930 u55 55) u119 119),Z1307,Z1307⟩,Z2450,Z3645⟩,⟨⟨(R Z670 u69 69),(R Z5985 u68 68),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1512,Z7158,Z1512,Z1512⟩,(R (R (R Z2881 u52 52) u55 55) u64 64),Z3875⟩,⟨⟨Z789,(R Z6369 u104 104),Z789,Z789⟩,⟨Z1653,(R Z7536 u99 99),Z1653,Z1653⟩,Z3167,(R Z4303 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4776 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1133 86),(R Z6765 u68 68),(R u86 Z1133 86),(R u86 Z1133 86)⟩,(R u101 Z2304 101),Z3465⟩,⟨⟨(R u74 Z497 74),Z5163,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1372 27),(R Z6983 u99 99),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u57 Z2499 57),Z3719⟩,⟨⟨Z701,Z6042,Z701,Z701⟩,⟨(R u86 Z1541 86),(R Z7343 u98 98),(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R u121 Z2932 121),(R Z4004 u8 8)⟩,⟨⟨Z822,(R (R Z6485 u55 55) u119 119),Z822,Z822⟩,⟨(R u37 Z1885 37),(R (R Z7652 u99 99) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3201,Z4464⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4845 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1199 u119 119),(R Z6823 u68 68),(R Z1199 u119 119),(R Z1199 u119 119)⟩,Z2370,Z3550⟩,⟨⟨(R u91 Z544 91),Z5192,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1394,Z7054,Z1394,Z1394⟩,(R (R Z2616 u52 52) u55 55),Z3780⟩,⟨⟨Z725,(R (R Z6162 u55 55) u119 119),Z725,Z725⟩,⟨(R u27 Z1572 27),(R Z7426 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u57 Z2952 57),Z4116⟩,⟨⟨(R Z904 u22 22),(R Z6545 u98 98),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1958,(R Z7699 u99 99),Z1958,Z1958⟩,(R u128 Z3305 128),(R Z4544 u124 124)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z5064,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1239 86),(R (R Z6860 u68 68) u104 104),(R u86 Z1239 86),(R u86 Z1239 86)⟩,Z2404,Z3602⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z5383,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1447,Z7112,Z1447,Z1447⟩,(R u101 (R u85 Z2736 85) 101),Z3830⟩,⟨⟨Z755,(R Z6310 u98 98),Z755,Z755⟩,⟨Z1620,Z7476,Z1620,Z1620⟩,(R u121 (R u91 Z3040 91) 121),Z4224⟩,⟨⟨(R u91 Z977 91),(R (R (R Z6594 u55 55) u99 99) u119 119),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2117,(R (R (R Z7761 u55 55) u98 98) u119 119),Z2117,Z2117⟩,Z3341,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4751 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z6704 u55 55) u119 119),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 (R u100 Z2254 100) 108),(R (R Z7840 u55 55) u119 119),(R u108 (R u100 Z2254 100) 108),(R u108 (R u100 Z2254 100) 108)⟩,Z3432⟩,⟨⟨(R (R Z402 u68 68) u104 104),Z5109,(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨(R Z1331 u10 10),(R Z6938 u104 104),(R Z1331 u10 10),(R Z1331 u10 10)⟩,(R u128 Z2464 128),Z3670⟩,⟨⟨Z675,(R (R Z5997 u68 68) u104 104),Z675,Z675⟩,⟨(R Z1521 u22 22),Z7296,(R Z1521 u22 22),(R Z1521 u22 22)⟩,(R u128 (R u116 Z2903 116) 128),Z3881⟩,⟨⟨(R Z798 u8 8),(R (R Z6393 u55 55) u119 119),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z7544 u55 55) u104 104) u119 119),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z3180 u64 64),Z4396⟩⟩,⟨⟨⟨Z88,(R Z4783 u8 8),Z88,Z88⟩,⟨(R u86 Z1140 86),(R (R Z6785 u68 68) u104 104),(R u86 Z1140 86),(R u86 Z1140 86)⟩,(R u101 Z2316 101),Z3489⟩,⟨⟨(R u74 Z504 74),Z5171,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1380 91),(R Z6998 u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2551,Z3742⟩,⟨⟨Z706,(R Z6070 u104 104),Z706,Z706⟩,⟨(R u86 Z1546 86),(R (R (R Z7360 u55 55) u98 98) u119 119),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u121 Z2939 121),(R Z4024 u8 8)⟩,⟨⟨Z827,(R Z6494 u98 98),Z827,Z827⟩,⟨(R u101 Z1891 101),(R Z7661 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R Z3236 u55 55) u64 64),Z4488⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4869 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1210,(R (R Z6830 u68 68) u99 99),Z1210,Z1210⟩,Z2378,Z3569⟩,⟨⟨(R u91 Z557 91),Z5345,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1399 27),(R Z7073 u99 99),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u116 Z2680 116),Z3789⟩,⟨⟨Z732,Z6245,Z732,Z732⟩,⟨(R u91 Z1586 91),Z7438,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2977 121),Z4144⟩,⟨⟨(R Z909 u22 22),(R (R (R Z6562 u55 55) u98 98) u119 119),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 Z1969 37),(R (R (R Z7710 u55 55) u104 104) u119 119),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u128 (R Z3312 u124 124) 128),Z4600⟩⟩,⟨⟨⟨Z300,(R Z5070 u124 124),Z300,Z300⟩,⟨Z1244,(R (R (R Z6872 u55 55) u68 68) u119 119),Z1244,Z1244⟩,Z2424,Z3615⟩,⟨⟨Z619,(R Z5415 u124 124),Z619,Z619⟩,⟨Z1470,(R Z7119 u99 99),Z1470,Z1470⟩,Z2755,Z3854⟩,⟨⟨Z765,Z6326,Z765,Z765⟩,⟨(R Z1631 u64 64),(R Z7504 u104 104),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64),Z4240⟩,⟨⟨Z989,(R Z6612 u104 104),Z989,Z989⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z7773 u99 99) u104 104),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,Z3353,Z4672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4756 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 (R u85 Z1125 85) 86),(R Z6734 u68 68),(R u86 (R u85 Z1125 85) 86),(R u86 (R u85 Z1125 85) 86)⟩,(R u108 (R u100 Z2264 100) 108),Z3441⟩,⟨⟨Z406,Z5132,Z406,Z406⟩,⟨Z1355,(R Z6949 u98 98),Z1355,Z1355⟩,(R u128 Z2471 128),Z3692⟩,⟨⟨Z685,(R Z6005 u68 68),Z685,Z685⟩,⟨(R u86 Z1528 86),Z7304,(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R u57 Z2923 57),Z3886⟩,⟨⟨Z808,(R Z6457 u99 99),Z808,Z808⟩,⟨(R Z1786 u36 36),(R (R Z7559 u55 55) u119 119),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u128 Z3188 128),Z4416⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4788 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1156,(R (R Z6796 u68 68) u98 98),Z1156,Z1156⟩,Z2330,Z3510⟩,⟨⟨(R u74 Z509 74),Z5177,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1384 91),(R (R (R Z7007 u55 55) u99 99) u119 119),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2561,Z3747⟩,⟨⟨(R u74 Z710 74),(R (R Z6094 u55 55) u119 119),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u27 Z1558 27),(R Z7371 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 Z2943 121),(R (R Z4040 u8 8) u124 124)⟩,⟨⟨(R u1 Z840 1),Z6512,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 Z1896 101),Z7675,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z3263 u119 119),(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4885 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z6845 u68 68) u98 98),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,Z2382,Z3577⟩,⟨⟨Z570,Z5352,Z570,Z570⟩,⟨(R u27 Z1403 27),Z7084,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u116 (R u100 Z2689 100) 116),Z3811⟩,⟨⟨Z739,Z6273,Z739,Z739⟩,⟨(R u91 Z1596 91),(R (R (R Z7451 u55 55) u98 98) u119 119),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2981 121),Z4164⟩,⟨⟨Z924,(R Z6581 u99 99),Z924,Z924⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7736 u98 98) u99 99),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z3317,Z4620⟩⟩,⟨⟨⟨Z334,Z5075,Z334,Z334⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6892 u99 99),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2431,Z3632⟩,⟨⟨Z640,Z5895,Z640,Z640⟩,⟨Z1496,(R (R Z7137 u99 99) u104 104),Z1496,Z1496⟩,(R (R Z2778 u22 22) u38 38),Z3861⟩,⟨⟨Z773,Z6337,Z773,Z773⟩,⟨(R u128 Z1642 128),(R Z7513 u99 99),(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u57 Z3112 57),Z4268⟩,⟨⟨Z1001,(R (R (R Z6622 u55 55) u104 104) u119 119),Z1001,Z1001⟩,⟨(R u108 (R u74 Z2147 74) 108),(R (R (R Z7785 u55 55) u99 99) u119 119),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,Z3372,Z4688⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20886 ok20886)
