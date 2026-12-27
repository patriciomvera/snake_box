import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s42880 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457138711704186634747998) (lf 120958896275516) (lf 57349)) (node (lf 6912598055) (lf 1035935126880305176) (lf 8560280149878373056580) (lf 6912598055)) (node (lf 97926681115943860034904130) (lf 1117015862219309152) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 17248821409) (lf 8264979110216524578862) (lf 17248821409) (lf 17248821409))) (node (node (lf 927828394254614662) (lf 3293455) (lf 8781370831999322030092) (lf 927828394254614662)) (node (lf 7449468943) (lf 1035935127282958366) (lf 7449468943) (lf 7449468943)) (node (lf 6241755205) (lf 963864884028997660) (lf 6241755205) (lf 6241755205)) (node (lf 66527500738601) (lf 9298276022413756923988) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 85232590831888008332066826) (lf 3440961) (lf 7231970431693979353102) (lf 85232590831888008332066826)) (node (lf 2023591) (lf 864786795295408174) (lf 2023591) (lf 2023591)) (node (lf 121510330671253) (lf 8264898036627138740254) (lf 121510330671253) (lf 121510330671253)) (node (lf 1958125) (lf 1062947927746248716) (lf 1958125) (lf 1958125))) (node (node (lf 18144022470681) (lf 3244399) (lf 8191201130125690634266) (lf 18144022470681)) (node (lf 106115557187757) (lf 954870336271843392) (lf 106115557187757) (lf 106115557187757)) (node (lf 105180088500219139439820828) (lf 9298023796645367906344) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 13872496543863466164280) (lf 108861181181966) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1204359) (lf 70927023808609) (lf 129755660517446) (lf 1204359)) (node (lf 128105521160357) (lf 98965375057948) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217821735768159698950) (lf 1117019160754192486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930162274341) (lf 8265006138411358617658) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1220629) (lf 3490077) (lf 8560136003903971360780) (lf 1220629)) (node (lf 532527) (lf 878307491728326696) (lf 532527) (lf 532527)) (node (lf 1695823) (lf 837768490630152220) (lf 1695823) (lf 1695823)) (node (lf 15638012073) (lf 16577036300) (lf 15638012073) (lf 15638012073))) (node (node (lf 51129237069837) (lf 3195211) (lf 6936669407425293664276) (lf 51129237069837)) (node (lf 12416622745) (lf 1135014320159031342) (lf 12416622745) (lf 12416622745)) (node (lf 14430150857) (lf 8486403080700132130846) (lf 14430150857) (lf 14430150857)) (node (lf 2023669) (lf 1112492472791433248) (lf 2023669) (lf 2023669))) (node (node (lf 4362346521) (lf 3539321) (lf 8117414157129253093408) (lf 4362346521)) (node (lf 4362592303) (lf 954873085252239432) (lf 4362592303) (lf 4362592303)) (node (lf 53332690034775) (lf 9371954888128416448552) (lf 53332690034775) (lf 53332690034775)) (node (lf 16980599003) (lf 127553281785876) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4630814725) (lf 141304358969537) (lf 140753327095916) (lf 4630814725)) (node (lf 3020251149) (lf 125357412614172) (lf 3020251149) (lf 3020251149)) (node (lf 128106595147973) (lf 9371846792941266337816) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041039229124) (lf 9298167921729048674362) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1237015) (lf 3244331) (lf 9445795892225754628108) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 1135014319756378152) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040714383) (lf 1026930672914726940) (lf 16040714383) (lf 16040714383)) (node (lf 13429720636300764741676) (lf 12617932860) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1302559) (lf 3195229) (lf 7231862348601457147924) (lf 1302559)) (node (lf 105016045559963) (lf 1026927929504596020) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101141145) (lf 7379472340983537303592) (lf 15101141145) (lf 15101141145)) (node (lf 8121131109) (lf 1044938479656304700) (lf 8121131109) (lf 8121131109))) (node (node (lf 11208532131) (lf 3277185) (lf 990882084149346340) (lf 11208532131)) (node (lf 12819226783) (lf 1144024264971190339) (lf 12819226783) (lf 12819226783)) (node (lf 8265145767599913156766) (lf 9150422824656682041388) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 68727329366109) (lf 90170691190816) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 122891) (lf 3252619) (lf 693631311247785996) (lf 122891)) (node (lf 59926403915789) (lf 878300893987373086) (lf 59926403915789) (lf 59926403915789)) (node (lf 99740291233317385855844362) (lf 837761893560287260) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 128108608413863) (lf 9371900862525073948744) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10330428900450345598996) (lf 3473719) (lf 6051252710184853962766) (lf 10330428900450345598996)) (node (lf 466967) (lf 1008913530458210348) (lf 466967) (lf 466967)) (node (lf 12544308438262509879364) (lf 1135030259721961500) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 69826438324327) (lf 16577839214) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 105014166282383) (lf 3539301) (lf 8707854076080038838292) (lf 105014166282383)) (node (lf 68723570860077) (lf 963877535123947578) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853147) (lf 9297942731852075089960) (lf 14832853147) (lf 14832853147)) (node (lf 16443547861) (lf 103363488743436) (lf 16443547861) (lf 16443547861))) (node (node (lf 125905692598437) (lf 878300893584719896) (lf 1071964470836232234) (lf 125905692598437)) (node (lf 9445602264933595545760) (lf 1008923973604081750) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345490653) (lf 9298113870836938735660) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224653501) (lf 122056797306916) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 548869) (lf 141304358756543) (lf 130854501072956) (lf 548869)) (node (lf 15503532199) (lf 1135014318682636312) (lf 8707908145663846449220) (lf 15503532199)) (node (lf 97926681115943859833552900) (lf 1135030264486920288) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7181475939) (lf 9371846805035894243374) (lf 7181475939) (lf 7181475939))) (node (node (lf 2214715405) (lf 3277077) (lf 7231862344203410636812) (lf 2214715405)) (node (lf 131404458745999) (lf 1135014319085289502) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241755149) (lf 1116987273641295900) (lf 6241755149) (lf 6241755149)) (node (lf 13282196222757367775272) (lf 9150621006130030886998) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 981871590588432522) (lf 3195205) (lf 8191237152325639897102) (lf 981871590588432522)) (node (lf 4362543157) (lf 954858787842981934) (lf 4362543157) (lf 4362543157)) (node (lf 52232641470535) (lf 7822194193255813709854) (lf 52232641470535) (lf 52232641470535)) (node (lf 17248919785) (lf 1112479277846396948) (lf 17248919785) (lf 17248919785))) (node (node (lf 2214846489) (lf 3342703) (lf 8191345245313766752282) (lf 2214846489)) (node (lf 106115557138605) (lf 1008913531800387648) (lf 106115557138605) (lf 106115557138605)) (node (lf 123709890978005) (lf 9150485872852442087464) (lf 123709890978005) (lf 123709890978005)) (node (lf 16712114361) (lf 129751902421006) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1335435) (lf 70926889590849) (lf 127558113624156) (lf 1335435)) (node (lf 127555698237606) (lf 105562444922908) (lf 127555698237606) (lf 127555698237606)) (node (lf 127008023044231) (lf 1144040757645852683) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108474425541) (lf 9371846811632964010042) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 46732801187861) (lf 3490079) (lf 8707745985290935238668) (lf 46732801187861)) (node (lf 532521) (lf 954870334661230632) (lf 532521) (lf 532521)) (node (lf 7449862223) (lf 1008908577555300380) (lf 7449862223) (lf 7449862223)) (node (lf 7315742763) (lf 9933086740) (lf 7315742763) (lf 7315742763))) (node (node (lf 51129505521685) (lf 3342667) (lf 8191048004439824875540) (lf 51129505521685)) (node (lf 16711688377) (lf 878304193998700596) (lf 16711688377) (lf 16711688377)) (node (lf 16711950551) (lf 9150539910550412492830) (lf 16711950551) (lf 16711950551)) (node (lf 2007219) (lf 846775147242684452) (lf 2007219) (lf 2007219))) (node (node (lf 106113677910169) (lf 3391869) (lf 8117450185926272122912) (lf 106113677910169)) (node (lf 4228341791) (lf 1008916274136809539) (lf 4228341791) (lf 4228341791)) (node (lf 69825498701855) (lf 9371981909726180720680) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816699) (lf 87971265249306) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11074183301) (lf 17249050873) (lf 639588115719241740) (lf 11074183301)) (node (lf 59926403964965) (lf 136352529055772) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646789) (lf 837756396002066460) (lf 1646789) (lf 1646789)) (node (lf 9003074083391570215076) (lf 9298276008120105762874) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10268893331) (lf 3440943) (lf 6936642382528994508814) (lf 10268893331)) (node (lf 103916265447573) (lf 878297596391964716) (lf 103916265447573) (lf 103916265447573)) (node (lf 1843405) (lf 1144024264971190300) (lf 1843405) (lf 1843405)) (node (lf 15906726117) (lf 13288128563) (lf 15906726117) (lf 15906726117))) (node (node (lf 52229017165839) (lf 3162463) (lf 882786895388819476) (lf 52229017165839)) (node (lf 9224227824150620029082) (lf 1116999922052169780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008923978503880856) (lf 8412490009113151242280) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8389566549) (lf 1112511167039520838) (lf 8389566549) (lf 8389566549))) (node (node (lf 29140078370853) (lf 136348770959427) (lf 8117414159328276348964) (lf 29140078370853)) (node (lf 4362575905) (lf 1008922874092453972) (lf 4362575905) (lf 4362575905)) (node (lf 9371950412022486253726) (lf 9371810775139363586092) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 114852675792889672658288700) (lf 108862389141536) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1171595) (lf 3416479) (lf 8191048000041778364428) (lf 1171595)) (node (lf 130303739076749) (lf 878307491057238046) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925325) (lf 1008898681950502940) (lf 1925325) (lf 1925325)) (node (lf 9076870068535266394278) (lf 8486529204579442917448) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 88520954929301) (lf 3391803) (lf 8191075022739054264334) (lf 88520954929301)) (node (lf 1515699) (lf 1035935128222482476) (lf 1515699) (lf 1515699)) (node (lf 14832804051) (lf 1135032458745249820) (lf 14832804051) (lf 14832804051)) (node (lf 13503516619794991923246) (lf 1112470481216372748) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 105014032031887) (lf 3539303) (lf 6051252716781923729434) (lf 105014032031887)) (node (lf 68723839311925) (lf 1026927929907249210) (lf 68723839311925) (lf 68723839311925)) (node (lf 14698569883) (lf 7084387486198430908456) (lf 14698569883) (lf 14698569883)) (node (lf 1040503) (lf 122055186694156) (lf 1040503) (lf 1040503))) (node (node (lf 125906229502117) (lf 878307490654584856) (lf 1153049056546455594) (lf 125906229502117)) (node (lf 1597507) (lf 1035945571368353878) (lf 1597507) (lf 1597507)) (node (lf 15101321377) (lf 9298122878036193493036) (lf 15101321377) (lf 15101321377)) (node (lf 139104664395965) (lf 140748495257636) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 548899) (lf 9445881521099734106302) (lf 122058944790596) (lf 548899)) (node (lf 15503581351) (lf 107212987154460) (lf 15503581351) (lf 15503581351)) (node (lf 7822338331541218279556) (lf 1035953267949748324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8634112179769926238370) (lf 9298167915131978907694) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1204243) (lf 3473689) (lf 846753699786473484) (lf 1204243)) (node (lf 130854635823246) (lf 878296496611885096) (lf 130854635823246) (lf 130854635823246)) (node (lf 1941709) (lf 900815587817930780) (lf 1941709) (lf 1941709)) (node (lf 15638257865) (lf 9371972933313251541088) (lf 15638257865) (lf 15638257865))) (node (node (lf 18143888236565) (lf 3342661) (lf 9445615749340171108366) (lf 18143888236565)) (node (lf 4362543145) (lf 1008901983371526190) (lf 4362543145) (lf 4362543145)) (node (lf 12618104422856248573974) (lf 9297933719155262193694) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140753462198504) (lf 1112496870032703508) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 6509830175) (lf 3539315) (lf 8117306070738196004896) (lf 6509830175)) (node (lf 864795044787683500) (lf 1035935129564659776) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 139103322218701) (lf 9150539916047970631720) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445854497302812360888) (lf 87970862596116) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597603) (lf 14167680482238152835136) (lf 127558247841886) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 116557561364508) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486466154191170060422) (lf 1135043458626453624) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 125909316706469) (lf 9150539925943575281722) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 99516071190661) (lf 3309861) (lf 8560181039900245147660) (lf 99516071190661)) (node (lf 483379) (lf 1008913530189774888) (lf 483379) (lf 483379)) (node (lf 1827023) (lf 1135009369000722460) (lf 1827023) (lf 1827023)) (node (lf 16846266603) (lf 10737836064) (lf 16846266603) (lf 16846266603))) (node (node (lf 33537050976269) (lf 3539285) (lf 720657307058569236) (lf 33537050976269)) (node (lf 9150449853405299277976) (lf 900827139937992756) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711868569) (lf 9298185920734395400222) (lf 16711868569) (lf 16711868569)) (node (lf 2056403) (lf 1153019921904435236) (lf 2056403) (lf 2056403))) (node (node (lf 105563922088088) (lf 3539325) (lf 8560181050895361425440) (lf 105563922088088)) (node (lf 8523341855) (lf 1035937874786959432) (lf 8523341855) (lf 8523341855)) (node (lf 105785658228184424664121374) (lf 6862999537914772619308) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2072701) (lf 107762474844186) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764852231) (lf 141304224555201) (lf 666609713483513868) (lf 4764852231)) (node (lf 4094009381) (lf 139651063988252) (lf 4094009381) (lf 4094009381)) (node (lf 647245) (lf 963857187447488540) (lf 647245) (lf 647245)) (node (lf 57731273482279) (lf 8486403099391829803072) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 14429642899) (lf 3391797) (lf 6051225688587089690638) (lf 14429642899)) (node (lf 134702859460757) (lf 878304193461829676) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 1117009263874179100) (lf 14430150867) (lf 14430150867)) (node (lf 139104127639725) (lf 16577691740) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86441664369572614550798358) (lf 3375457) (lf 8560136008302017871892) (lf 86441664369572614550798358)) (node (lf 35738222026805) (lf 1144021519816441908) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117015867118911640) (lf 6641611585233067819048) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 7852433461) (lf 1071978769118249054) (lf 7852433461) (lf 7852433461))) (node (node (lf 55528894341157) (lf 878288798956634136) (lf 8560280132286187012132) (lf 55528894341157)) (node (lf 96718788228421268288241696) (lf 1035944471856726100) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 70925010329633) (lf 8486403088396713525292) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224768189) (lf 129753110380576) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 81000834017453136196747268) (lf 3547567) (lf 6051252709085342334988) (lf 81000834017453136196747268)) (node (lf 129753983254668) (lf 954870333990141982) (lf 129753983254668) (lf 129753983254668)) (node (lf 1925327) (lf 1134999473395925020) (lf 1925327) (lf 1925327)) (node (lf 1908841) (lf 9298194951023394340936) (lf 1908841) (lf 1908841))) (node (node (lf 10805780629) (lf 3178813) (lf 8560027918612425900046) (lf 10805780629)) (node (lf 2023609) (lf 1135001672419401772) (lf 2023609) (lf 2023609)) (node (lf 121510330785941) (lf 1135043453861691420) (lf 121510330785941) (lf 121510330785941)) (node (lf 17114718443) (lf 98415686270988) (lf 17114718443) (lf 17114718443))) (node (node (lf 122608365592719) (lf 3178861) (lf 7305631313796454940698) (lf 122608365592719)) (node (lf 33538661785629) (lf 1116999922454822970) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725718605909) (lf 9150422822457658785832) (lf 68725718605909) (lf 68725718605909)) (node (lf 2089207) (lf 140746884644876) (lf 2089207) (lf 2089207))) (node (node (lf 8412526040113757855906) (lf 954870333587488792) (lf 8781532987974186729532) (lf 8412526040113757855906)) (node (lf 811075) (lf 1135024763170685014) (lf 811075) (lf 811075)) (node (lf 1843421) (lf 9298167914032467279916) (lf 1843421) (lf 1843421)) (node (lf 9445872513900345000124) (lf 14764703786) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1204357) (lf 2105473) (lf 140750642741316) (lf 1204357)) (node (lf 57727112241189) (lf 94562496643100) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 1135032459752079460) (lf 1630279) (lf 1630279)) (node (lf 55531981545509) (lf 7822284277342989189172) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 14161191059) (lf 3195163) (lf 1062926485121482764) (lf 14161191059)) (node (lf 4362461229) (lf 878300894658461736) (lf 4362461229) (lf 4362461229)) (node (lf 13758931085) (lf 1026916379263352860) (lf 13758931085) (lf 13758931085)) (node (lf 15638241449) (lf 9372081019704308629600) (lf 15638241449) (lf 15638241449))) (node (node (lf 15944730714125) (lf 3293511) (lf 8707908115977032499214) (lf 15944730714125)) (node (lf 8120639529) (lf 1035923581135798318) (lf 8120639529) (lf 8120639529)) (node (lf 14967038103) (lf 8264979101420431556638) (lf 14967038103) (lf 14967038103)) (node (lf 1007667) (lf 882803943590625306) (lf 1007667) (lf 1007667))) (node (node (lf 53328528777241) (lf 3424633) (lf 999887084515049504) (lf 53328528777241)) (node (lf 1135011022429913260) (lf 1135014321366990912) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1135030266232520908) (lf 9298122875837170237480) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8389615675) (lf 107762072190996) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483134469) (lf 141304359002337) (lf 129757942218856) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 123154631229468) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 180324806475844) (lf 1144052856904466556) (lf 180324806475844) (lf 180324806475844)) (node (lf 134706081079493) (lf 9298122885732774887482) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 954862087250813074) (lf 3506473) (lf 9445723834631716569100) (lf 954862087250813074)) (node (lf 1466515) (lf 1035935127954047016) (lf 1466515) (lf 1466515)) (node (lf 16040714439) (lf 1008911876090232860) (lf 16040714439) (lf 16040714439)) (node (lf 1941613) (lf 12013830180) (lf 1941613) (lf 1941613))) (node (node (lf 85835946946058649289785356) (lf 3473751) (lf 8191075026037589147668) (lf 85835946946058649289785356)) (node (lf 94902964506261946789871642) (lf 963877534721294388) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16711852233) (lf 6420241649148895789096) (lf 16711852233) (lf 16711852233)) (node (lf 1728691) (lf 127555362160682) (lf 1728691) (lf 1728691))) (node (node (lf 1008911880453079192) (lf 3506559) (lf 8781641058972081029152) (lf 1008911880453079192)) (node (lf 17114341567) (lf 1135017066589290568) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862815) (lf 7379535393577343860780) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889558109) (lf 127553684439066) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 13355901063) (lf 17248821441) (lf 8707529812508821061644) (lf 13355901063)) (node (lf 7315365933) (lf 878296495940796446) (lf 7315365933) (lf 7315365933)) (node (lf 876623) (lf 1134993975837704220) (lf 876623) (lf 876623)) (node (lf 108203214782563847118569510) (lf 9371954901322555981888) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 7895918115861830975622) (lf 3522869) (lf 8117261024846317568014) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 954857688331354156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 1144031961552699420) (lf 14430134419) (lf 14430134419)) (node (lf 16980484269) (lf 16577790056) (lf 16980484269) (lf 16980484269))) (node (node (lf 105014166282395) (lf 3514795) (lf 8560181044298291658772) (lf 105014166282395)) (node (lf 33539064504365) (lf 900827140340645946) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376087579) (lf 7822203205952626606120) (lf 6376087579) (lf 6376087579)) (node (lf 16712114357) (lf 84671790792716) (lf 16712114357) (lf 16712114357))) (node (node (lf 88255274414894044227608580) (lf 878296495538143256) (lf 1044938474622779434) (lf 88255274414894044227608580)) (node (lf 141300197728417) (lf 1135023663659057236) (lf 141300197728417) (lf 141300197728417)) (node (lf 1585337444088922144) (lf 7896161321232462676012) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141304224719085) (lf 103365099356196) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1171471) (lf 3260685) (lf 7305631306099873546252) (lf 1171471)) (node (lf 3154468879) (lf 1008913529518686238) (lf 3154468879) (lf 3154468879)) (node (lf 1925339) (lf 837764092583575580) (lf 1925339) (lf 1925339)) (node (lf 66527500755017) (lf 8412724220483030745172) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1269787) (lf 3326269) (lf 846754799298101262) (lf 1269787)) (node (lf 1564839) (lf 810743599766863918) (lf 1564839) (lf 1564839)) (node (lf 16443416773) (lf 6420223629252828135454) (lf 16443416773) (lf 16443416773)) (node (lf 17114718415) (lf 990890333708189708) (lf 17114718415) (lf 17114718415))) (node (node (lf 8191210140627843104910) (lf 3309933) (lf 846761396367867930) (lf 8191210140627843104910)) (node (lf 95507501207548606221221916) (lf 1144021520219095098) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 68725987057693) (lf 8265006128515753967656) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926621024313) (lf 90169483231246) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 8412526040113757855876) (lf 1008913529116033048) (lf 8781695117560772362300) (lf 8412526040113757855876)) (node (lf 1859779) (lf 1026943869671735392) (lf 1859779) (lf 1859779)) (node (lf 15101304993) (lf 9150620983040286703660) (lf 15101304993) (lf 15101304993)) (node (lf 2089087) (lf 15972810794) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 90117) (lf 115457138711704186634747966) (lf 122058407919676) (lf 90117)) (node (lf 11342766243) (lf 1116976279800709144) (lf 8707854102468317904964) (lf 11342766243)) (node (lf 97926090784102505085681668) (lf 1117015865977405536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17248821409) (lf 9297996778346138517550) (lf 17248821409) (lf 17248821409))) (node (node (lf 927837190347636870) (lf 3326223) (lf 9445453618654073847820) (lf 927837190347636870)) (node (lf 61026049810447) (lf 1116979578335592478) (lf 61026049810447) (lf 61026049810447)) (node (lf 7315497029) (lf 1008900880973791260) (lf 7315497029) (lf 7315497029)) (node (lf 57731139051561) (lf 9372081013107238862932) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 85232590957989897477251082) (lf 3522881) (lf 7305757407988951777294) (lf 85232590957989897477251082)) (node (lf 2023575) (lf 878307492130979886) (lf 2023575) (lf 2023575)) (node (lf 134705007206549) (lf 9150341752166807830558) (lf 134705007206549) (lf 134705007206549)) (node (lf 17248936169) (lf 1112518859728715788) (lf 17248936169) (lf 17248936169))) (node (node (lf 2214846493) (lf 3260783) (lf 8117450182627737239578) (lf 2214846493)) (node (lf 139101174472891) (lf 963875882702389312) (lf 139101174472891) (lf 139101174472891)) (node (lf 105181121531399715726917660) (lf 9371810772940340330536) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 13872528070710259417144) (lf 120955809267726) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 1335431) (lf 70927023808577) (lf 130855172161606) (lf 1335431)) (node (lf 101166412513444) (lf 107214463729692) (lf 101166412513444) (lf 101166412513444)) (node (lf 127008023060679) (lf 1117019164512288870) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076773038304280612) (lf 9298023806540972556346) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 29139004497941) (lf 3359007) (lf 7305793435686459179020) (lf 29139004497941)) (node (lf 4362444841) (lf 900812293779554344) (lf 4362444841) (lf 4362444841)) (node (lf 6375989319) (lf 864790088797028380) (lf 6375989319) (lf 6375989319)) (node (lf 9150634525732254580904) (lf 12013649934) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 51131384569883) (lf 3244363) (lf 7231817312605183361044) (lf 51131384569883)) (node (lf 16711622837) (lf 1144009972192886830) (lf 16711622837) (lf 16711622837)) (node (lf 16711868629) (lf 9298059819944828796958) (lf 16711868629) (lf 16711868629)) (node (lf 2056437) (lf 1112510064977739808) (lf 2056437) (lf 2056437))) (node (node (lf 6509830169) (lf 3187075) (lf 8191201133424225517600) (lf 6509830169)) (node (lf 4362592287) (lf 963880280748900424) (lf 4362592287) (lf 4362592287)) (node (lf 53332690001999) (lf 8486529186987256873000) (lf 53332690001999) (lf 53332690001999)) (node (lf 16980598971) (lf 129752305074196) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10000375941) (lf 17249067233) (lf 140753461313646) (lf 10000375941)) (node (lf 7315234859) (lf 126453166161948) (lf 7315234859) (lf 7315234859)) (node (lf 1646791) (lf 756691601501437980) (lf 1646791) (lf 1646791)) (node (lf 9003074085041039229092) (lf 9371954898024021098554) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 2080579607) (lf 3260715) (lf 5682263785514463297550) (lf 2080579607)) (node (lf 93091568025198314593337364) (lf 1144006673658003496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1695945) (lf 1035937872303685660) (lf 1695945) (lf 1695945)) (node (lf 13429788191944845393964) (lf 16577429564) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 18144022454287) (lf 3277149) (lf 8117306064141126238228) (lf 18144022454287)) (node (lf 138001394393243) (lf 1035926879670681652) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711950489) (lf 7822194198753371848744) (lf 16711950489) (lf 16711950489)) (node (lf 8121131093) (lf 1071960077420576828) (lf 8121131093) (lf 8121131093))) (node (node (lf 15235063971) (lf 3309953) (lf 1062939679261016100) (lf 15235063971)) (node (lf 17114325167) (lf 1144024269602144328) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161194654) (lf 9297996777246626889772) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 68726792364093) (lf 10737762336) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 221195) (lf 3293443) (lf 6936669403027247153164) (lf 221195)) (node (lf 59927477723149) (lf 837756401438113822) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695949) (lf 900812289282998300) (lf 1695949) (lf 1695949)) (node (lf 131407143526599) (lf 9298122893429356281928) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1261038683667218452) (lf 3506487) (lf 720654008523685902) (lf 1261038683667218452)) (node (lf 516135) (lf 1026915282369413164) (lf 516135) (lf 516135)) (node (lf 12544308438262509879316) (lf 1144037459110920220) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 69826438291535) (lf 17181335680) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 122606352326799) (lf 3359079) (lf 9445723839029763080212) (lf 122606352326799)) (node (lf 68723570860061) (lf 1008908580441292858) (lf 68723570860061) (lf 68723570860061)) (node (lf 14967070931) (lf 9371729708147047514152) (lf 14967070931) (lf 14967070931)) (node (lf 16443547829) (lf 107761535320076) (lf 16443547829) (lf 16443547829))) (node (node (lf 99517145063557) (lf 837753102903230488) (lf 1044943972181000234) (lf 99517145063557)) (node (lf 1153027620231151776) (lf 1008923977362178134) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123710025212065) (lf 9371900847131911159852) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224522429) (lf 127554355527716) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 286727) (lf 140204578824415) (lf 140750105870396) (lf 286727)) (node (lf 11745419427) (lf 1143997877564981272) (lf 9445777908613570691140) (lf 11745419427)) (node (lf 125908377215173) (lf 1144037459983581280) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 8265096203806836424750) (lf 15504023779) (lf 15504023779))) (node (node (lf 122893) (lf 3375385) (lf 8117306059743079727116) (lf 122893)) (node (lf 104465350049934) (lf 1144001176099864606) (lf 104465350049934) (lf 104465350049934)) (node (lf 7315496973) (lf 1135001672419213340) (lf 7315496973) (lf 7315496973)) (node (lf 13282196222757233557544) (lf 9298276023513268551766) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 981886983952621706) (lf 3227973) (lf 8560172033800502018062) (lf 981886983952621706)) (node (lf 3825639465) (lf 954870335063883822) (lf 3825639465) (lf 3825639465)) (node (lf 12618104422856248672326) (lf 7895981169550786134046) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1941737) (lf 98416223141908) (lf 1941737) (lf 1941737))) (node (node (lf 35736342749209) (lf 3482023) (lf 8560280126788628873242) (lf 35736342749209)) (node (lf 139101174472885) (lf 1026926277485690944) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103322218715) (lf 9298059825442386935848) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249018089) (lf 130851414065166) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1597579) (lf 70926889394241) (lf 129757136912476) (lf 1597579)) (node (lf 127555698237604) (lf 107215269134364) (lf 127555698237604) (lf 127555698237604)) (node (lf 8486466157489772093634) (lf 1144040758518464614) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108474425509) (lf 8265096210403906191418) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 83418980732527781374738436) (lf 3178789) (lf 8781532961585907662860) (lf 83418980732527781374738436)) (node (lf 1369129474180087848) (lf 963862688562855976) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 6375989263) (lf 1026922976333217820) (lf 6375989263) (lf 6375989263)) (node (lf 7449960491) (lf 16577101844) (lf 7449960491) (lf 7449960491))) (node (node (lf 33537319477261) (lf 3375445) (lf 8559982885914686996500) (lf 33537319477261)) (node (lf 12416524441) (lf 864790093830291508) (lf 12416524441) (lf 12416524441)) (node (lf 15101255833) (lf 9298113863140357341214) (lf 15101255833) (lf 15101255833)) (node (lf 2056439) (lf 999897534573559844) (lf 2056439) (lf 2056439))) (node (node (lf 123705863954585) (lf 3416479) (lf 8560172043696106668064) (lf 123705863954585)) (node (lf 8523341883) (lf 1008916280780783688) (lf 8523341883) (lf 8523341883)) (node (lf 69825364418591) (lf 9298275998224501112872) (lf 69825364418591) (lf 69825364418591)) (node (lf 16846250171) (lf 90170288537626) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221666949) (lf 141304224751809) (lf 5682263784414951669772) (lf 13221666949)) (node (lf 33538124898317) (lf 138547794247708) (lf 33538124898317) (lf 33538124898317)) (node (lf 15638012101) (lf 864777994168942620) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041038983332) (lf 9372062984415078187066) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10671562903) (lf 3178801) (lf 7231790287708884205582) (lf 10671562903)) (node (lf 101716973625493) (lf 810742500255236140) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843401) (lf 1008922871206674460) (lf 1843401) (lf 1843401)) (node (lf 16980484331) (lf 13289021510) (lf 16980484331) (lf 16980484331))) (node (node (lf 52228882915351) (lf 3211615) (lf 990873288056324116) (lf 52228882915351)) (node (lf 1126003273486450842) (lf 1135006071473012788) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1117015867253227672) (lf 9150359772062875484200) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389566517) (lf 1153057309057876060) (lf 8389566517) (lf 8389566517))) (node (node (lf 55528357437477) (lf 83572212072472) (lf 8560136017098110894116) (lf 55528357437477)) (node (lf 8657575997) (lf 1008922877850550356) (lf 8657575997) (lf 8657575997)) (node (lf 1843297) (lf 7822320301741961707564) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 120957017227296) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1269899) (lf 3449251) (lf 8559982881516640485388) (lf 1269899)) (node (lf 130304812884109) (lf 900806796221415454) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679499) (lf 1026913080728420380) (lf 1679499) (lf 1679499)) (node (lf 9076843046387410583718) (lf 9150611991234194735176) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10268893333) (lf 3440955) (lf 738668407033200654) (lf 10268893333)) (node (lf 1564857) (lf 1116987274916986924) (lf 1564857) (lf 1564857)) (node (lf 14295916741) (lf 1144039658134208540) (lf 14295916741) (lf 14295916741)) (node (lf 13503584176538449985582) (lf 1112473779751305228) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 122606218076303) (lf 3178857) (lf 720660605593452570) (lf 122606218076303)) (node (lf 35738221912093) (lf 1035930178205564986) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846119067) (lf 7379535391378320605224) (lf 16846119067) (lf 16846119067)) (node (lf 974951) (lf 127552744914956) (lf 974951) (lf 974951))) (node (node (lf 125905692565637) (lf 900803497686532120) (lf 7305793462074738245692) (lf 125905692565637)) (node (lf 565315) (lf 1035945575126450262) (lf 565315) (lf 565315)) (node (lf 17248821471) (lf 9371909854331165917228) (lf 17248821471) (lf 17248821471)) (node (lf 139104127525053) (lf 12616957994) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445881521099733975230) (lf 127556503011396) (lf 77978150488493595035746308)) (node (lf 15503515783) (lf 92368305192988) (lf 15503515783) (lf 15503515783)) (node (lf 8412634141899923931268) (lf 1035953271707844708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 9371981913024715604014) (lf 1876069) (lf 1876069))) (node (node (lf 1812111379) (lf 3490073) (lf 882782497342308364) (lf 1812111379)) (node (lf 1071961176664227982) (lf 783718703467708456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1679501) (lf 954858784151683100) (lf 1679501) (lf 1679501)) (node (lf 15638257833) (lf 9371981940512506298464) (lf 15638257833) (lf 15638257833))) (node (node (lf 18143888236557) (lf 3162439) (lf 8191246159524894654478) (lf 18143888236557)) (node (lf 4362543129) (lf 1008913530592428078) (lf 4362543129) (lf 4362543129)) (node (lf 14967038163) (lf 9371720695450234617886) (lf 14967038163) (lf 14967038163)) (node (lf 958563) (lf 1112511163684077588) (lf 958563) (lf 958563))) (node (node (lf 53330676293663) (lf 3252619) (lf 8191093047033168429088) (lf 53330676293663)) (node (lf 9298023808194401697964) (lf 1116998270033264704) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9298167940976811344076) (lf 9298113868637915480104) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2056315) (lf 90169885884436) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 14167680481138641207360) (lf 129757271130206) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 116561319460892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486466157489704943750) (lf 1144050654123114616) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307766132933) (lf 9298113878533520130106) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 117110136316053) (lf 3326245) (lf 8191345237617185357836) (lf 117110136316053)) (node (lf 1482931) (lf 1026913083346157608) (lf 1482931) (lf 1482931)) (node (lf 1958095) (lf 1144016568389681180) (lf 1958095) (lf 1958095)) (node (lf 16040943843) (lf 12013797408) (lf 16040943843) (lf 16040943843))) (node (node (lf 51129237020685) (lf 3359063) (lf 6936696429023057936404) (lf 51129237020685)) (node (lf 1531963) (lf 954862086377865268) (lf 1531963) (lf 1531963)) (node (lf 15101239497) (lf 9298194927933650157598) (lf 15101239497) (lf 15101239497)) (node (lf 2056371) (lf 103366105989162) (lf 2056371) (lf 2056371))) (node (node (lf 123156108132504) (lf 3359103) (lf 8191345248612301635616) (lf 123156108132504)) (node (lf 12953575611) (lf 1035937878545055816) (lf 12953575611) (lf 12953575611)) (node (lf 140202833862875) (lf 7084360466799689891884) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889607277) (lf 108861986488346) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 10134610055) (lf 17249018081) (lf 6936642381429482881036) (lf 10134610055)) (node (lf 3020201997) (lf 756691608145297438) (lf 3020201997) (lf 3020201997)) (node (lf 745549) (lf 1008893184392282140) (lf 745549) (lf 745549)) (node (lf 61029942616135) (lf 9298059838636526469184) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10671546503) (lf 3424565) (lf 693632410759413774) (lf 10671546503)) (node (lf 134702322458773) (lf 864785695783780396) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698586323) (lf 1135023662652096540) (lf 14698586323) (lf 14698586323)) (node (lf 16980484325) (lf 14899634270) (lf 16980484325) (lf 16980484325))) (node (node (lf 86441664369572614550765582) (lf 3408225) (lf 8117450179329202356244) (lf 86441664369572614550765582)) (node (lf 35738222026797) (lf 864793392365174842) (lf 35738222026797) (lf 35738222026797)) (node (lf 1794139) (lf 6862972514117985091624) (lf 1794139) (lf 1794139)) (node (lf 16980582645) (lf 1112519964743286878) (lf 16980582645) (lf 16980582645))) (node (node (lf 88253503491431971867082756) (lf 756688309610414104) (lf 8707854084876131860516) (lf 88253503491431971867082756)) (node (lf 106115691421857) (lf 1035944475614822484) (lf 106115691421857) (lf 106115691421857)) (node (lf 70925010313249) (lf 9150485875051465343020) (lf 70925010313249) (lf 70925010313249)) (node (lf 139105067180253) (lf 130852622024736) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 112159649513604) (lf 3383707) (lf 720652909012058124) (lf 112159649513604)) (node (lf 129754989961356) (lf 963857191004717086) (lf 129754989961356) (lf 129754989961356)) (node (lf 1695883) (lf 1144006672784883740) (lf 1695883) (lf 1695883)) (node (lf 66527500755045) (lf 9371981927318366765128) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12416393365) (lf 3244349) (lf 8707601871202370748430) (lf 12416393365)) (node (lf 1564851) (lf 1135014320024813612) (lf 1564851) (lf 1564851)) (node (lf 14832804037) (lf 1144050653250650140) (lf 14832804037) (lf 14832804037)) (node (lf 16040943791) (lf 135799081615372) (lf 16040943791) (lf 16040943791))) (node (node (lf 7010483411371519295630) (lf 3195245) (lf 8117288053041151606810) (lf 7010483411371519295630)) (node (lf 68723570810925) (lf 1135009370007896122) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605853) (lf 9297996775047603634216) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023655) (lf 81373390077966) (lf 2023655) (lf 2023655))) (node (node (lf 8412490009117514285188) (lf 963853892469833752) (lf 9445615774628938547260) (lf 8412490009117514285188)) (node (lf 1614019) (lf 1135024766928781398) (lf 1614019) (lf 1614019)) (node (lf 17248821469) (lf 9371954890327439704108) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513899808129212) (lf 14898937898) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1335429) (lf 70927023841401) (lf 120959567364166) (lf 1335429)) (node (lf 7046766629) (lf 107213926793244) (lf 7046766629) (lf 7046766629)) (node (lf 56630687899719) (lf 1135032463510175844) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930430971973) (lf 9298023803242437673012) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 10403111059) (lf 3277083) (lf 1152998479011069964) (lf 10403111059)) (node (lf 385069) (lf 837761898996252712) (lf 385069) (lf 385069)) (node (lf 15906611405) (lf 1116988373152940060) (lf 15906611405) (lf 15906611405)) (node (lf 136904835899561) (lf 9150621013826612281444) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 33537051025429) (lf 3408201) (lf 5903651739295679725588) (lf 33537051025429)) (node (lf 8120639513) (lf 1116988374428614702) (lf 8120639513) (lf 8120639513)) (node (lf 14430036119) (lf 9150422816960100646942) (lf 14430036119) (lf 14430036119)) (node (lf 811091) (lf 1112496870435356698) (lf 811091) (lf 811091))) (node (node (lf 4362346525) (lf 3449251) (lf 1062937480237760544) (lf 4362346525)) (node (lf 1135012671898681516) (lf 1144019867797536832) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1135028616763703500) (lf 8412724196293774934056) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 8523833403) (lf 108861583835156) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630618117) (lf 141304359002305) (lf 130857453863016) (lf 4630618117)) (node (lf 1417261) (lf 123151745310748) (lf 1417261) (lf 1417261)) (node (lf 180326886875206) (lf 864774695634042904) (lf 180326886875206) (lf 180326886875206)) (node (lf 134706081079461) (lf 8412724206189379584058) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7822230218758660702340) (lf 3522857) (lf 8707863078881247084556) (lf 7822230218758660702340)) (node (lf 1482805) (lf 1116985075893731368) (lf 1482805) (lf 1482805)) (node (lf 13893165199) (lf 1144019866924613660) (lf 13893165199) (lf 13893165199)) (node (lf 68726792429613) (lf 16577232932) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 85837127663781805736280084) (lf 3490135) (lf 8560009907512451268628) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665770) (lf 1008905281906409524) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14295834777) (lf 6641602578033813061672) (lf 14295834777) (lf 14295834777)) (node (lf 9224480056518695862450) (lf 129754385449002) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 123158188531864) (lf 3539327) (lf 8560289137286418513952) (lf 123158188531864)) (node (lf 12819325103) (lf 1135017070347386952) (lf 12819325103) (lf 12819325103)) (node (lf 140202699612319) (lf 7822257251347178405932) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889492573) (lf 129752707727386) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 13356032135) (lf 9482770506747171569856) (lf 9445399575458545303564) (lf 13356032135)) (node (lf 7315234829) (lf 783713205909569566) (lf 7315234829) (lf 7315234829)) (node (lf 745539) (lf 1144001175226662940) (lf 745539) (lf 745539)) (node (lf 131407277777123) (lf 9371981922920320254016) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1253401) (lf 3359031) (lf 8191048001141289992206) (lf 1253401)) (node (lf 9002839869819446395028) (lf 954870334929666092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8043744303020015894674) (lf 1026943867054456860) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104127590573) (lf 15839158380) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 122606352326811) (lf 3539297) (lf 8781541973183208931348) (lf 122606352326811)) (node (lf 33539064504349) (lf 954865384912748602) (lf 33539064504349) (lf 33539064504349)) (node (lf 14967087323) (lf 8264925063722461151272) (lf 14967087323) (lf 14967087323)) (node (lf 16980549861) (lf 87970325725196) (lf 16980549861) (lf 16980549861))) (node (node (lf 99517413499043) (lf 783709907374686232) (lf 1062952873400696874) (lf 99517413499043)) (node (lf 141300197695649) (lf 1135023667417153620) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585337444088905760) (lf 8265096202707324796972) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 141304224719069) (lf 107763145932836) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 3154370575) (lf 3293453) (lf 8117288045344570212364) (lf 3154370575)) (node (lf 7449468971) (lf 1026907585788018718) (lf 7449468971) (lf 7449468971)) (node (lf 1794187) (lf 864785690750451740) (lf 1794187) (lf 1794187)) (node (lf 66527500754985) (lf 9150593983432754987092) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 32437673631771) (lf 3350935) (lf 882783596853936142) (lf 32437673631771)) (node (lf 1564823) (lf 878300895061114926) (lf 1564823) (lf 1564823)) (node (lf 14295802005) (lf 6862945487022662680606) (lf 14295802005) (lf 14295802005)) (node (lf 17114718383) (lf 1112510063635562508) (lf 17114718383) (lf 17114718383))) (node (node (lf 8191210140627843072142) (lf 3342701) (lf 1071941381091835930) (lf 8191210140627843072142)) (node (lf 95509714830349899919622172) (lf 900825487919087680) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 68725718556749) (lf 8412580081105698816040) (lf 68725718556749) (lf 68725718556749)) (node (lf 13872528070710259515496) (lf 9529802766) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1368103) (lf 1026904287253135384) (lf 8117459212916736180292) (lf 1368103)) (node (lf 1613893) (lf 1026943873429831776) (lf 1613893) (lf 1613893)) (node (lf 141302345474209) (lf 9298276000423524368428) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023726687) (lf 17180917802) (lf 70927023726687) (lf 70927023726687)))))) (node (node (node (node (node (lf 155653) (lf 115457138711704186634616894) (lf 127555966140476) (lf 155653)) (node (lf 11745435815) (lf 1116999920173121560) (lf 8560289157077627813956) (lf 11745435815)) (node (lf 97926681079912863791333380) (lf 1135030260728823904) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 9298023799943902789678) (lf 1859683) (lf 1859683))) (node (node (lf 927837191354310794) (lf 3178773) (lf 738667307521572876) (lf 927837191354310794)) (node (lf 91277957943849737030778894) (lf 1116999920575774750) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5167947789) (lf 1026915279751708700) (lf 5167947789) (lf 5167947789)) (node (lf 66527500509225) (lf 9298167937122211463254) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 85232590957988797898440714) (lf 3547567) (lf 8781496933888400261134) (lf 85232590957988797898440714)) (node (lf 9076653869361316282518) (lf 900815592314437678) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9003002017000365523092) (lf 9297915704756752678942) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1958121) (lf 1112477078823108628) (lf 1958121) (lf 1958121))) (node (node (lf 35736342749213) (lf 3285391) (lf 8560172040397571784730) (lf 35736342749213)) (node (lf 139100906021045) (lf 963877535526600768) (lf 139100906021045) (lf 139100906021045)) (node (lf 105181121517887267174711324) (lf 8412616109902717845544) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 17249018101) (lf 122055320911886) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1597575) (lf 70927023611969) (lf 140750776959046) (lf 1597575)) (node (lf 1044936279962468516) (lf 102263909990428) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 118210990497927) (lf 1135033559263707238) (lf 118210990497927) (lf 118210990497927)) (node (lf 107598678058756990325784612) (lf 8486403096093294919738) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 46731190542357) (lf 3408159) (lf 8117450174931155845132) (lf 46731190542357)) (node (lf 368681) (lf 900827139132686376) (lf 368681) (lf 368681)) (node (lf 7449731143) (lf 864793387331960860) (lf 7449731143) (lf 7449731143)) (node (lf 1925227) (lf 16577052686) (lf 1925227) (lf 1925227))) (node (node (lf 18143888187405) (lf 3260747) (lf 7305604288900155785236) (lf 18143888187405)) (node (lf 12953526441) (lf 1144021519413788718) (lf 12953526441) (lf 12953526441)) (node (lf 14430150809) (lf 9371846796239801221150) (lf 14430150809) (lf 14430150809)) (node (lf 2007267) (lf 1112511164489383968) (lf 2007267) (lf 2007267))) (node (node (lf 53330676293657) (lf 3219847) (lf 8560136014899087638560) (lf 53330676293657)) (node (lf 8523358271) (lf 963880284506996808) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701911) (lf 9150611973642008690728) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816747) (lf 130851816718356) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074117765) (lf 17249067201) (lf 5460875833932270125068) (lf 11074117765)) (node (lf 33538124898341) (lf 126456924258332) (lf 33538124898341) (lf 33538124898341)) (node (lf 15638012103) (lf 774706000279355420) (lf 15638012103) (lf 15638012103)) (node (lf 8707908163813707907236) (lf 9298185936127558189114) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 5838675991) (lf 3309867) (lf 5903624714399380570126) (lf 5838675991)) (node (lf 93091568007182266614972436) (lf 1144021519011135528) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1843407) (lf 1117002666804314140) (lf 1843407) (lf 1843407)) (node (lf 110016824868412175078228012) (lf 13154803780) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 52229017165851) (lf 3293533) (lf 8560027921910960783380) (lf 52229017165851)) (node (lf 855787295844221082) (lf 1035935128759353396) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711753881) (lf 7895981175048344272936) (lf 16711753881) (lf 16711753881)) (node (lf 8121131061) (lf 1112511166905303108) (lf 8121131061) (lf 8121131061))) (node (node (lf 1017911383462019235) (lf 107213658325003) (lf 1071946878649974820) (lf 1017911383462019235)) (node (lf 17114325151) (lf 963886877818667092) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161129118) (lf 9371783753541599313964) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792889672658419804) (lf 103364830920736) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 352267) (lf 3318163) (lf 7231817308207136849932) (lf 352267)) (node (lf 103915460010125) (lf 878304192522305566) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679555) (lf 954855485616750620) (lf 1679555) (lf 1679555)) (node (lf 131407143297191) (lf 9371909869724328706120) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1261038684137005078) (lf 3522871) (lf 6936696425724523053070) (lf 1261038684137005078)) (node (lf 319511) (lf 1026927928967725100) (lf 319511) (lf 319511)) (node (lf 12544308434414017740820) (lf 1035953265466703900) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 69826438291503) (lf 17181892736) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 122608365609119) (lf 3408231) (lf 9445732846229017837588) (lf 122608365609119)) (node (lf 35738221977645) (lf 1008913531397734458) (lf 35738221977645) (lf 35738221977645)) (node (lf 16846151899) (lf 7084360464600666636328) (lf 16846151899) (lf 16846151899)) (node (lf 16443416757) (lf 108861046964236) (lf 16443416757) (lf 16443416757))) (node (node (lf 125906229469349) (lf 878304192119652376) (lf 1062970465587003434) (lf 125906229469349)) (node (lf 1153027620231119008) (lf 1026938372113596502) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843423) (lf 8265105209906579554348) (lf 1843423) (lf 1843423)) (node (lf 139104664527069) (lf 129753378816036) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 286739) (lf 140203773386943) (lf 108864805060676) (lf 286739)) (node (lf 15503515811) (lf 1144021517937393688) (lf 8781695136252470034526) (lf 15503515811)) (node (lf 125907571875973) (lf 1144037459110920259) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 9298113871936450363438) (lf 15369789603) (lf 15369789603))) (node (node (lf 270351) (lf 3408153) (lf 8560027917512914272268) (lf 270351)) (node (lf 130854635823270) (lf 1144021518340046878) (lf 130854635823270) (lf 130854635823270)) (node (lf 1679557) (lf 1144008871808172060) (lf 1679557) (lf 1679557)) (node (lf 15638257893) (lf 9372081014206750490710) (lf 15638257893) (lf 15638257893))) (node (node (lf 981886983751221386) (lf 3260741) (lf 8707745986390446866446) (lf 981886983751221386)) (node (lf 3825639449) (lf 963865987097739310) (lf 3825639449) (lf 3825639449)) (node (lf 12618104422856248672278) (lf 8264916051025648255006) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105581) (lf 846758101792555028) (lf 2105581) (lf 2105581))) (node (node (lf 53328528793625) (lf 3359091) (lf 738678302637850656) (lf 53328528793625)) (node (lf 139101174472877) (lf 1026927930309902400) (lf 139101174472877) (lf 139101174472877)) (node (lf 123709890928845) (lf 9371846801737359360040) (lf 123709890928845) (lf 123709890928845)) (node (lf 17249018041) (lf 140747018862606) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1335443) (lf 70926620958785) (lf 130856648556636) (lf 1335443)) (node (lf 32438747504683) (lf 109960491499548) (lf 32438747504683) (lf 32438747504683)) (node (lf 7896134315035445444742) (lf 1144040762276560998) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497681093) (lf 8412670162993851039802) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 83418980840616371454885892) (lf 3195173) (lf 9445615748240659480588) (lf 83418980840616371454885892)) (node (lf 1466419) (lf 963877533915988008) (lf 1466419) (lf 1466419)) (node (lf 7449731087) (lf 1035930175722176540) (lf 7449731087) (lf 7449731087)) (node (lf 16040960235) (lf 12013748250) (lf 16040960235) (lf 16040960235))) (node (node (lf 51129505521677) (lf 3391829) (lf 8707556838504631844884) (lf 51129505521677)) (node (lf 16711622825) (lf 878307492533633076) (lf 16711622825) (lf 16711622825)) (node (lf 16711868617) (lf 9298122870339612098590) (lf 16711868617) (lf 16711868617)) (node (lf 2023603) (lf 1062947929356861476) (lf 2023603) (lf 2023603))) (node (node (lf 123708011454623) (lf 3441021) (lf 8781532972581023940640) (lf 123708011454623)) (node (lf 4228243487) (lf 1026930675532202056) (lf 4228243487) (lf 4228243487)) (node (lf 105785658228184424664186958) (lf 9372080988917983051816) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16846119099) (lf 10335109146) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13221798021) (lf 17249050849) (lf 5903624713299868942348) (lf 13221798021)) (node (lf 59927477723179) (lf 138551552344092) (lf 59927477723179) (lf 59927477723179)) (node (lf 15638012101) (lf 900806791724777500) (lf 15638012101) (lf 15638012101)) (node (lf 1892455) (lf 9372080998813587701818) (lf 1892455) (lf 1892455))) (node (node (lf 14429659287) (lf 3326257) (lf 8117234003248553295886) (lf 14429659287)) (node (lf 103915996881045) (lf 878300894926897196) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159128408264) (lf 1026937269984591900) (lf 123159128408264) (lf 123159128408264)) (node (lf 15906726061) (lf 16577511494) (lf 15906726061) (lf 15906726061))) (node (node (lf 52228882915343) (lf 3277151) (lf 7231970434992514236436) (lf 52228882915343)) (node (lf 1126004372998078618) (lf 1135014320561684532) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117010369560772760) (lf 9297933724652820332584) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 7852564565) (lf 1112516666208354398) (lf 7852564565) (lf 7852564565))) (node (node (lf 29139809902597) (lf 107212584484888) (lf 8117450188125295378468) (lf 29139809902597)) (node (lf 70922862567457) (lf 1026937272601968724) (lf 70922862567457) (lf 70922862567457)) (node (lf 70925010329693) (lf 7896107278036934131756) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224768237) (lf 122056528871456) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1155085) (lf 3482023) (lf 8707556834106585333772) (lf 1155085)) (node (lf 103365704188044) (lf 900827138461597726) (lf 103365704188044) (lf 103365704188044)) (node (lf 1695939) (lf 1035920280117379100) (lf 1695939) (lf 1695939)) (node (lf 9076870068535266164902) (lf 9371972920119112007752) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10805780631) (lf 3506491) (lf 7231862345302922264590) (lf 10805780631)) (node (lf 1515687) (lf 1116999921515298860) (lf 1515687) (lf 1515687)) (node (lf 14295916693) (lf 1117019159478976540) (lf 14295916693) (lf 14295916693)) (node (lf 13503584176538181550126) (lf 1112477078286237708) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 122608365592731) (lf 3211625) (lf 6936696432321592819738) (lf 122608365592731)) (node (lf 68723839311917) (lf 1035935129162006586) (lf 68723839311917) (lf 68723839311917)) (node (lf 9224371956933029675162) (lf 7822257249148155150376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974935) (lf 129751768203276) (lf 974935) (lf 974935))) (node (node (lf 125906229436549) (lf 900827138058944536) (lf 8117450201319434911804) (lf 125906229436549)) (node (lf 581699) (lf 1117010364661170262) (lf 581699) (lf 581699)) (node (lf 15101321377) (lf 8412724198492798189612) (lf 15101321377) (lf 15101321377)) (node (lf 9445872513900345131228) (lf 13153894442) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1106053) (lf 9445881518900173848766) (lf 129755526299716) (lf 1106053)) (node (lf 8486285992611741450374) (lf 107213658325020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670170696942895236) (lf 1117018061242564708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139264581) (lf 7084387492795500675124) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 10134659219) (lf 3522841) (lf 990868890009813004) (lf 10134659219)) (node (lf 1071961176664227982) (lf 878297596123529256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832738501) (lf 963865983540641820) (lf 14832738501) (lf 14832738501)) (node (lf 16712016101) (lf 9298276029010826690656) (lf 16712016101) (lf 16712016101))) (node (node (lf 33537319477275) (lf 3211591) (lf 8191345238716696985614) (lf 33537319477275)) (node (lf 8120705081) (lf 1026916381881040942) (lf 8120705081) (lf 8120705081)) (node (lf 14430134471) (lf 9297942726354516951070) (lf 14430134471) (lf 14430134471)) (node (lf 958547) (lf 1062947928283119636) (lf 958547) (lf 958547))) (node (node (lf 2214830105) (lf 3375481) (lf 8781388857392947822624) (lf 2214830105)) (node (lf 1135012671898730676) (lf 1116999922857476160) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1008927827197329612) (lf 8265105207707556298792) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 8523849851) (lf 9932455956) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1089541) (lf 141304359002361) (lf 130856782774366) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 117657073008668) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1646665) (lf 1144050657881211000) (lf 1646665) (lf 1646665)) (node (lf 130307766132901) (lf 9371900854828492554298) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 810731505810817156) (lf 3408169) (lf 8560280119092047478796) (lf 810731505810817156)) (node (lf 1532083) (lf 1026927928699289640) (lf 1532083) (lf 1532083)) (node (lf 1695887) (lf 900825483422728220) (lf 1695887) (lf 1695887)) (node (lf 16846282987) (lf 10738393120) (lf 16846282987) (lf 16846282987))) (node (node (lf 51131384569877) (lf 3408215) (lf 7231844334202947633172) (lf 51131384569877)) (node (lf 33539064422427) (lf 954870335466537012) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711950549) (lf 9298275992726942973982) (lf 16711950549) (lf 16711950549)) (node (lf 1859795) (lf 122057803939882) (lf 1859795) (lf 1859795))) (node (node (lf 1008911880453079192) (lf 3383707) (lf 8560280130087163756576) (lf 1008911880453079192)) (node (lf 12953575599) (lf 1117002668079775816) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862871) (lf 9297969755648862617644) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889607261) (lf 120956614574106) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 11208351879) (lf 17249018049) (lf 7231790286609372577804) (lf 11208351879)) (node (lf 7315234853) (lf 878294296917508126) (lf 7315234853) (lf 7315234853)) (node (lf 876621) (lf 1026907583170199580) (lf 876621) (lf 876621)) (node (lf 108203214782563847118798886) (lf 9371846814931498893376) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14429708439) (lf 3473717) (lf 6936669404126758780942) (lf 14429708439)) (node (lf 6936804533563976614036) (lf 878307491996762156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 1144030862041055260) (lf 14295916691) (lf 14295916691)) (node (lf 15906676941) (lf 16577708126) (lf 15906676941) (lf 15906676941))) (node (node (lf 88521357615255) (lf 3440993) (lf 8707745989688981749780) (lf 88521357615255)) (node (lf 35738222026781) (lf 878307492936286266) (lf 35738222026781) (lf 35738222026781)) (node (lf 6376104027) (lf 7084333443002902364200) (lf 6376104027) (lf 6376104027)) (node (lf 16712114405) (lf 78074720927756) (lf 16712114405) (lf 16712114405))) (node (node (lf 88255274378863047984037892) (lf 878294296514854936) (lf 882808885621522474) (lf 88255274378863047984037892)) (node (lf 141300197744801) (lf 1117009265149542484) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401457348640) (lf 9298059827641410191404) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 139105067180221) (lf 140748226822176) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 918828891447050372) (lf 3178765) (lf 6936696424625011425292) (lf 918828891447050372)) (node (lf 1062952877763625100) (lf 963877533244899358) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794243) (lf 783720896249823260) (lf 1794243) (lf 1794243)) (node (lf 57731273498697) (lf 9298276015816687157320) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12416458905) (lf 3277117) (lf 8781388847497343172622) (lf 12416458905)) (node (lf 1466535) (lf 1144008872681259052) (lf 1466535) (lf 1466535)) (node (lf 16443482325) (lf 1144052852273938460) (lf 16443482325) (lf 16443482325)) (node (lf 17114718439) (lf 1112492471449255948) (lf 17114718439) (lf 17114718439))) (node (node (lf 8191075032088930599054) (lf 3244397) (lf 8560009910810986151962) (lf 8191075032088930599054)) (node (lf 68723570810909) (lf 1135014320964337722) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057749) (lf 9371783751342576058408) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023639) (lf 84671925010446) (lf 2023639) (lf 2023639))) (node (node (lf 8412526037914533249156) (lf 963877532842246168) (lf 8781641074365243818044) (lf 8412526037914533249156)) (node (lf 1630403) (lf 1144031962425442390) (lf 1630403) (lf 1630403)) (node (lf 15101304993) (lf 9150611975841031946284) (lf 15101304993) (lf 15101304993)) (node (lf 9335178535360133824700) (lf 15570108458) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1597573) (lf 70927023841377) (lf 122059079008326) (lf 1597573)) (node (lf 10920940896786378440740) (lf 95666840125468) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 98531217821735768226848834) (lf 1144039659006836836) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 59930430971941) (lf 9371846808334429126708) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 14161240211) (lf 3293467) (lf 7231970430594467725324) (lf 14161240211)) (node (lf 4362461225) (lf 878304193193394216) (lf 4362461225) (lf 4362461225)) (node (lf 14832738445) (lf 1135002771930857500) (lf 14832738445) (lf 14832738445)) (node (lf 16712016073) (lf 9372081021903331885156) (lf 16712016073) (lf 16712016073))) (node (node (lf 51129237069845) (lf 3490121) (lf 6051225691885624573972) (lf 51129237069845)) (node (lf 12953526453) (lf 1116999921649516590) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 9297996769550045495326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811059) (lf 1112511164086730778) (lf 811059) (lf 811059))) (node (node (lf 6509830173) (lf 3473785) (lf 1071944679626719264) (lf 6509830173)) (node (lf 1564735) (lf 1144021520621748288) (lf 1564735) (lf 1564735)) (node (lf 1135030266232471756) (lf 9150593959243499175976) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17114833147) (lf 120956211920916) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2483200005) (lf 17249067257) (lf 140753058660456) (lf 2483200005)) (node (lf 3020251173) (lf 123158389325852) (lf 3020251173) (lf 3020251173)) (node (lf 13490512069) (lf 7084360455804573614104) (lf 13490512069) (lf 13490512069)) (node (lf 130307497435301) (lf 8486511182484352008250) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 954862087049461892) (lf 3162411) (lf 9445732841830971326476) (lf 954862087049461892)) (node (lf 33538661720085) (lf 1116999921246863400) (lf 33538661720085) (lf 33538661720085)) (node (lf 16040845519) (lf 954873077803057180) (lf 16040845519) (lf 16040845519)) (node (lf 13429788191944845590604) (lf 1466410) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 85837127663781805736280076) (lf 3539287) (lf 8707583860102396117012) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665754) (lf 1008913530995081268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711852185) (lf 6862963506918730334248) (lf 16711852185) (lf 16711852185)) (node (lf 2007157) (lf 1112510066856788028) (lf 2007157) (lf 2007157))) (node (node (lf 1335331) (lf 3178881) (lf 846766893926006820) (lf 1335331)) (node (lf 12819325087) (lf 1144024264971190283) (lf 12819325087) (lf 12819325087)) (node (lf 140202699579551) (lf 8264979109117012951084) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889492541) (lf 130852219371546) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 891803995751956615) (lf 3162371) (lf 5903651734897633214476) (lf 891803995751956615)) (node (lf 33538124849165) (lf 878297595452440606) (lf 33538124849165) (lf 33538124849165)) (node (lf 876611) (lf 774711497837576220) (lf 876611) (lf 876611)) (node (lf 131407277777095) (lf 9298276011418640646208) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10330428900450345598996) (lf 3408183) (lf 8781343811501069385742) (lf 10330428900450345598996)) (node (lf 9002857884217955877012) (lf 963877534184423468) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 1035951066443415580) (lf 1744981) (lf 1744981)) (node (lf 9298226494919463764140) (lf 16577822828) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 88521357582479) (lf 3391845) (lf 8191345242015231868948) (lf 88521357582479)) (node (lf 68723570860085) (lf 954870335869190202) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853203) (lf 8412499016312405999656) (lf 14832853203) (lf 14832853203)) (node (lf 16980549845) (lf 90169349013516) (lf 16980549845) (lf 16980549845))) (node (node (lf 125906229436579) (lf 878297595049787416) (lf 891820483057057834) (lf 125906229436579)) (node (lf 869299194305118368) (lf 1144030862913814612) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15101321437) (lf 8412670155297269645356) (lf 15101321437) (lf 15101321437)) (node (lf 141304224719037) (lf 108862657576996) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 81605370723245044522893318) (lf 3326221) (lf 8560009903114404757516) (lf 81605370723245044522893318)) (node (lf 3154436111) (lf 1026927928028200990) (lf 3154436111) (lf 3154436111)) (node (lf 1925259) (lf 900814488306286620) (lf 1925259) (lf 1925259)) (node (lf 57731273269289) (lf 9298167936022699835476) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 50031738724379) (lf 3375425) (lf 1062927584633110542) (lf 50031738724379)) (node (lf 2023615) (lf 837765197531136046) (lf 2023615) (lf 2023615)) (node (lf 16443416725) (lf 7084306415907579953182) (lf 16443416725) (lf 16443416725)) (node (lf 9372022478413690945710) (lf 1112511163147206668) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 8191210140077751713934) (lf 3162479) (lf 7231970438291049119770) (lf 8191210140077751713934)) (node (lf 95509714830349899516968988) (lf 900827140743299136) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 68725718556701) (lf 8486367057400671240232) (lf 68725718556701) (lf 68725718556701)) (node (lf 113643749955258445950943288) (lf 103363622961166) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3154452519) (lf 1026927927625547800) (lf 8560181070686570725444) (lf 3154452519)) (node (lf 55531042054213) (lf 1035951068926492768) (lf 55531042054213) (lf 55531042054213)) (node (lf 2105569) (lf 9372062976718496792620) (lf 2105569) (lf 2105569)) (node (lf 70927023726655) (lf 107764756545596) (lf 70927023726655) (lf 70927023726655)))))) (node (node (node (node (node (lf 286725) (lf 141304358887647) (lf 129754989428796) (lf 286725)) (node (lf 11342766215) (lf 1134990678310223896) (lf 9445732872617296904260) (lf 11342766215)) (node (lf 97926681115941660810297348) (lf 1135030259721961539) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913040483) (lf 9298059828740921819182) (lf 6913040483) (lf 6913040483))) (node (node (lf 7600842271574514024582) (lf 3227925) (lf 6936714439023520940044) (lf 7600842271574514024582)) (node (lf 131403384938639) (lf 1134993976845107230) (lf 131403384938639) (lf 131403384938639)) (node (lf 7315628109) (lf 1035922479140667420) (lf 7315628109) (lf 7315628109)) (node (lf 13282128667113555558440) (lf 9298185951520720978006) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 837756402512576650) (lf 3178821) (lf 7305793436785970806798) (lf 837756402512576650)) (node (lf 1515577) (lf 900827139535339566) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 7379472335485979164702) (lf 1761367) (lf 1761367)) (node (lf 2105583) (lf 806234503185203220) (lf 2105583) (lf 2105583))) (node (node (lf 53328528793629) (lf 3309935) (lf 8117459189826991996954) (lf 53328528793629)) (node (lf 139100906021037) (lf 1008911878976176192) (lf 139100906021037) (lf 139100906021037)) (node (lf 105181121531399715324264476) (lf 8486403086197690269736) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16712114409) (lf 127552879132686) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1204363) (lf 70926889590881) (lf 122060555403356) (lf 1204363)) (node (lf 127554691580068) (lf 107214866432028) (lf 127554691580068) (lf 127554691580068)) (node (lf 127007083520135) (lf 1135033563021803622) (lf 127007083520135) (lf 127007083520135)) (node (lf 130307766132963) (lf 9298059835337991585850) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 46732801155093) (lf 3440927) (lf 8560172032700990390284) (lf 46732801155093)) (node (lf 532525) (lf 954855489308098600) (lf 532525) (lf 532525)) (node (lf 5302181903) (lf 954865381221548060) (lf 5302181903) (lf 5302181903)) (node (lf 7449976939) (lf 12013699092) (lf 7449976939) (lf 7449976939))) (node (node (lf 33537319477269) (lf 3293515) (lf 8117261028144852451348) (lf 33537319477269)) (node (lf 12953526425) (lf 837768496066019380) (lf 12953526425) (lf 12953526425)) (node (lf 15101255881) (lf 8265096195010743402526) (lf 15101255881) (lf 15101255881)) (node (lf 2007251) (lf 98417296883748) (lf 2007251) (lf 2007251))) (node (node (lf 6510092321) (lf 3375485) (lf 7305793446681575456800) (lf 6510092321)) (node (lf 4228341807) (lf 1008916277022687304) (lf 4228341807) (lf 4228341807)) (node (lf 53332690001951) (lf 9150620980841263448104) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816731) (lf 140747421515796) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 13221601413) (lf 141304358772929) (lf 5682236762817187397644) (lf 13221601413)) (node (lf 24741897609229) (lf 136348770959388) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012103) (lf 783713199668314140) (lf 15638012103) (lf 15638012103)) (node (lf 9003056068993060733092) (lf 9298194943326812946490) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5838725143) (lf 3326251) (lf 666610812995141646) (lf 5838725143)) (node (lf 103916265447589) (lf 783720902490964012) (lf 103916265447589) (lf 103916265447589)) (node (lf 1679561) (lf 1135017065582231580) (lf 1679561) (lf 1679561)) (node (lf 13429788191944442740780) (lf 16577495108) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 52229017165847) (lf 3342685) (lf 846758097832984596) (lf 52229017165847)) (node (lf 1126004373065261234) (lf 1116991672963498036) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1117015867253227720) (lf 8264916056523206393896) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8389566565) (lf 1112516664463523908) (lf 8389566565) (lf 8389566565))) (node (node (lf 1351717) (lf 94567328669740) (lf 7231970443788607258660) (lf 1351717)) (node (lf 1581121) (lf 963886881576763476) (lf 1581121) (lf 1581121)) (node (lf 9371954918370892693662) (lf 9298023798844391161900) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 114852675792889672658419772) (lf 107762877497376) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1155211) (lf 3326211) (lf 8117261023746805940236) (lf 1155211)) (node (lf 130304812884133) (lf 864777999202385950) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794253) (lf 963862685005709340) (lf 1794253) (lf 1794253)) (node (lf 9076870068535266394310) (lf 9371954905720602493000) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1261038684137005076) (lf 3359035) (lf 8117288046444081840142) (lf 1261038684137005076)) (node (lf 93696104730989123072213014) (lf 1035922481624170540) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12544308438262509764628) (lf 1117018059967332380) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13503584176538450182222) (lf 806225706555179020) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 87421577519247) (lf 3457383) (lf 8707908119275567382548) (lf 87421577519247)) (node (lf 35738221977629) (lf 1026922978950807610) (lf 35738221977629) (lf 35738221977629)) (node (lf 14967070875) (lf 8412526037910170271784) (lf 14967070875) (lf 14967070875)) (node (lf 991351) (lf 120955675049996) (lf 991351) (lf 991351))) (node (node (lf 99517413499013) (lf 864774700667502616) (lf 1062977062656868394) (lf 99517413499013)) (node (lf 1153027620096901280) (lf 1026938375871692886) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 17248821471) (lf 9150548925446248644652) (lf 17248821471) (lf 17248821471)) (node (lf 139104664527037) (lf 130852890460196) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 548883) (lf 9445881521099734106334) (lf 120959433146436) (lf 548883)) (node (lf 11745419399) (lf 86870746972188) (lf 11745419399) (lf 11745419399)) (node (lf 8412670172896167502018) (lf 1144037463741677664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772475619) (lf 9298122879135705120814) (lf 15772475619) (lf 15772475619))) (node (node (lf 270349) (lf 3424537) (lf 8707601870102859120652) (lf 270349)) (node (lf 130853629116558) (lf 774711504212951080) (lf 130853629116558) (lf 130853629116558)) (node (lf 1810637) (lf 837765192095219740) (lf 1810637) (lf 1810637)) (node (lf 16712016103) (lf 9298185957018279116896) (lf 16712016103) (lf 16712016103))) (node (node (lf 8043618172539877081226) (lf 3293509) (lf 8781532962685419290638) (lf 8043618172539877081226)) (node (lf 8120639541) (lf 963877534318641198) (lf 8120639541) (lf 8120639541)) (node (lf 12618104419007622332438) (lf 9150359766565317345310) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2105577) (lf 882803943187972116) (lf 2105577) (lf 2105577))) (node (node (lf 4362346527) (lf 3391859) (lf 6936714450018637217824) (lf 4362346527)) (node (lf 139100905971885) (lf 1035933476740448320) (lf 139100905971885) (lf 139100905971885)) (node (lf 139103322218709) (lf 8265096200508301541416) (lf 139103322218709) (lf 139103322218709)) (node (lf 16712016057) (lf 84672327663636) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1597587) (lf 14167680482238421270592) (lf 140752253354076) (lf 1597587)) (node (lf 58827831861283) (lf 109964249595932) (lf 58827831861283) (lf 58827831861283)) (node (lf 8486430125394151096454) (lf 1135043454868357240) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497681061) (lf 8486457139288823463994) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 99516071190675) (lf 3227941) (lf 8117459182130410602508) (lf 99516071190675)) (node (lf 434227) (lf 1008898684836642856) (lf 434227) (lf 434227)) (node (lf 1695943) (lf 1116994970222805020) (lf 1695943) (lf 1695943)) (node (lf 15906726115) (lf 16577151002) (lf 15906726115) (lf 15906726115))) (node (node (lf 51131384602653) (lf 3490133) (lf 6051252713483388846100) (lf 51131384602653)) (node (lf 16711622809) (lf 900818890849321012) (lf 16711622809) (lf 16711622809)) (node (lf 14430052505) (lf 9298167906335885885470) (lf 14430052505) (lf 14430052505)) (node (lf 2056419) (lf 1071955128611618852) (lf 2056419) (lf 2056419))) (node (node (lf 123708011454617) (lf 3506557) (lf 8117459193125526880288) (lf 123708011454617)) (node (lf 8523341871) (lf 1026930679290298440) (lf 8523341871) (lf 8523341871)) (node (lf 105784551419033653416149022) (lf 8264925065921484406828) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9372081034554964132026) (lf 103364428267546) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1105927) (lf 17249050817) (lf 6051198665889813790732) (lf 1105927)) (node (lf 59926403964941) (lf 139647305891868) (lf 59926403964941) (lf 59926403964941)) (node (lf 1908937) (lf 954849988058529820) (lf 1908937) (lf 1908937)) (node (lf 57731273482311) (lf 8265042170506912530496) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 10671546515) (lf 3375413) (lf 9445399576558056931342) (lf 10671546515)) (node (lf 134702859460773) (lf 837764098019508268) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167571) (lf 1035944469373550620) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639781) (lf 14765416540) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 86440483642843358226989070) (lf 3318163) (lf 8117414150532183326740) (lf 86440483642843358226989070)) (node (lf 1548349) (lf 1144013270727770164) (lf 1548349) (lf 1548349)) (node (lf 1117015867253129368) (lf 9371720700947792756776) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 7852564533) (lf 1112518865231642718) (lf 7852564533) (lf 7852564533))) (node (node (lf 55528894308389) (lf 711652313336627224) (lf 8560172045895129923620) (lf 55528894308389)) (node (lf 8657575969) (lf 1026937276360065108) (lf 8657575969) (lf 8657575969)) (node (lf 53332690051105) (lf 8265042159511796252716) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224768221) (lf 127554087092256) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 3020136461) (lf 3514795) (lf 9445426597056309575692) (lf 3020136461)) (node (lf 129754989961380) (lf 954849991749959710) (lf 129754989961380) (lf 129754989961380)) (node (lf 1794255) (lf 1116985074618007580) (lf 1794255) (lf 1794255)) (node (lf 9076870067985174806694) (lf 9150620998433449492552) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 101715631349909) (lf 3522875) (lf 8191093037137563779086) (lf 101715631349909)) (node (lf 1515671) (lf 1135001673426501676) (lf 1515671) (lf 1515671)) (node (lf 121510330785989) (lf 1135033558256893980) (lf 121510330785989) (lf 121510330785989)) (node (lf 16040943847) (lf 1112479277309526028) (lf 16040943847) (lf 16040943847))) (node (node (lf 122606218043535) (lf 3309929) (lf 7231844337501482516506) (lf 122606218043535)) (node (lf 68723839311901) (lf 1116994971498381370) (lf 68723839311901) (lf 68723839311901)) (node (lf 1810525) (lf 8264979106917989695528) (lf 1810525) (lf 1810525)) (node (lf 2040055) (lf 130851279847436) (lf 2040055) (lf 2040055))) (node (node (lf 6641602578041397330052) (lf 954846693215076376) (lf 8707746011679214305340) (lf 6641602578041397330052)) (node (lf 680003) (lf 1117010368419266646) (lf 680003) (lf 680003)) (node (lf 141302345490593) (lf 9150593961442522431532) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445872513900345131196) (lf 13288128554) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1138821) (lf 9408965512754617893054) (lf 130855037943876) (lf 1138821)) (node (lf 1384489) (lf 94567328481308) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 1117018065000661092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930162520133) (lf 9297996781644673400884) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 10403094675) (lf 3162395) (lf 999876089398771724) (lf 10403094675)) (node (lf 3154485289) (lf 810740301231980584) (lf 3154485289) (lf 3154485289)) (node (lf 15906480325) (lf 1008901980485435420) (lf 15906480325) (lf 15906480325)) (node (lf 15638241481) (lf 9372063005305799114848) (lf 15638241481) (lf 15638241481))) (node (node (lf 51129505521691) (lf 3227975) (lf 9445723835731228196878) (lf 51129505521691)) (node (lf 3825541145) (lf 1026927929101942830) (lf 3825541145) (lf 3825541145)) (node (lf 14967038151) (lf 7822257243650597011486) (lf 14967038151) (lf 14967038151)) (node (lf 1007699) (lf 1112518860265586708) (lf 1007699) (lf 1007699))) (node (node (lf 35736342732825) (lf 3408249) (lf 990879885126090784) (lf 35736342732825)) (node (lf 1135012671898730668) (lf 1135012668542779456) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1135030266232520916) (lf 9150548923247225389096) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8389615723) (lf 103364025614356) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1409392645) (lf 17249067261) (lf 140752387571806) (lf 1409392645)) (node (lf 90068884532266470469812234) (lf 117660831105052) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729259987013) (lf 1144052853146370172) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474179749) (lf 8265105217603160948794) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 954846693886673028) (lf 3457321) (lf 8707854071681992327180) (lf 954846693886673028)) (node (lf 1466531) (lf 1035920282600914984) (lf 1466531) (lf 1466531)) (node (lf 14966972615) (lf 954868679756480540) (lf 14966972615) (lf 14966972615)) (node (lf 1126030764565946594) (lf 16577200160) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 51131384569869) (lf 3424599) (lf 8117288049742616723476) (lf 51131384569869)) (node (lf 34638576050203) (lf 963869285632622644) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101239449) (lf 9372080983420424912926) (lf 15101239449) (lf 15101239449)) (node (lf 1859763) (lf 135804584968234) (lf 1859763) (lf 1859763))) (node (node (lf 123158188531870) (lf 3441023) (lf 8707854082677108604960) (lf 123158188531870)) (node (lf 12953575583) (lf 1117002671837872200) (lf 12953575583) (lf 12953575583)) (node (lf 123710025162911) (lf 7084387488397454164012) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727732019293) (lf 122056126218266) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 13355835527) (lf 141303956119745) (lf 8117234002149041668108) (lf 13355835527)) (node (lf 4094009357) (lf 774706006654812190) (lf 4094009357) (lf 4094009357)) (node (lf 745551) (lf 1116979577059786780) (lf 745551) (lf 745551)) (node (lf 108203214755541699262988326) (lf 9298167925027583557696) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14429642887) (lf 3506485) (lf 7231817309306648477710) (lf 14429642887)) (node (lf 9002857885867424759972) (lf 900827139401121836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698602707) (lf 1008923970718318620) (lf 14698602707) (lf 14698602707)) (node (lf 15906676909) (lf 15570722920) (lf 15906676909) (lf 15906676909))) (node (node (lf 88521357615247) (lf 3490145) (lf 8117459186528457113620) (lf 88521357615247)) (node (lf 68723839311931) (lf 900822189384204346) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241869851) (lf 7379481348182792060968) (lf 6241869851) (lf 6241869851)) (node (lf 16712114389) (lf 81373255860236) (lf 16712114389) (lf 16712114389))) (node (node (lf 88255274414894044026257412) (lf 774702708119928856) (lf 990895278289027114) (lf 88255274414894044026257412)) (node (lf 106115557171361) (lf 1117009268907638868) (lf 106115557171361) (lf 106115557171361)) (node (lf 12987084341976450695200) (lf 9371846803936382615596) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067049149) (lf 11006197796) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 112161729912970) (lf 3244301) (lf 7231844329804901122060) (lf 112161729912970)) (node (lf 1433647) (lf 1008893187278503966) (lf 1433647) (lf 1433647)) (node (lf 1925315) (lf 810742494416699420) (lf 1925315) (lf 1925315)) (node (lf 57731273498665) (lf 9372081006510169096264) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 828750302635278484) (lf 3309885) (lf 9445471634152094990350) (lf 828750302635278484)) (node (lf 1466519) (lf 1144021519279570988) (lf 1466519) (lf 1466519)) (node (lf 14832803989) (lf 6346436652957855711262) (lf 14832803989) (lf 14832803989)) (node (lf 16040911023) (lf 1112496869495832588) (lf 16040911023) (lf 16040911023))) (node (node (lf 8191210140627843104918) (lf 3260781) (lf 6936714446720102334490) (lf 8191210140627843104918)) (node (lf 68723570745373) (lf 1144016569262653498) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555767837) (lf 7379562412976084877352) (lf 53332555767837) (lf 53332555767837)) (node (lf 2039929) (lf 87970459942926) (lf 2039929) (lf 2039929))) (node (node (lf 8412526040113556504708) (lf 1008889888743620632) (lf 8707908141265799938108) (lf 8412526040113556504708)) (node (lf 1728707) (lf 1144031966183538774) (lf 1728707) (lf 1728707)) (node (lf 17248821469) (lf 9298185928430976794668) (lf 17248821469) (lf 17248821469)) (node (lf 9445872510601273245884) (lf 15838576682) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1138823) (lf 70927023841345) (lf 127556637229126) (lf 1138823)) (node (lf 128104447402149) (lf 107214061027356) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217785703672605851654) (lf 1144039662764933220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 7379562422871689527354) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7748434236364146507923) (lf 3326235) (lf 8117414146134136815628) (lf 7748434236364146507923)) (node (lf 385065) (lf 864783496760524840) (lf 385065) (lf 385065)) (node (lf 15906480269) (lf 1144009971319816220) (lf 15906480269) (lf 15906480269)) (node (lf 16712016041) (lf 12013633548) (lf 16712016041) (lf 16712016041))) (node (node (lf 33537051025421) (lf 3162443) (lf 693635709294297108) (lf 33537051025421)) (node (lf 12416622761) (lf 1135002772938129454) (lf 12416622761) (lf 12416622761)) (node (lf 15101255893) (lf 8265006123018195828766) (lf 15101255893) (lf 15101255893)) (node (lf 111830139851395718072385586) (lf 846775146974248992) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 53330676293661) (lf 3506553) (lf 7231970441589584003104) (lf 53330676293661)) (node (lf 4362592315) (lf 954873081494143048) (lf 4362592315) (lf 4362592315)) (node (lf 1826911) (lf 9298167911833444024360) (lf 1826911) (lf 1826911)) (node (lf 16980599019) (lf 122055723565076) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630683653) (lf 141304358969569) (lf 130857722298476) (lf 4630683653)) (node (lf 4094009387) (lf 125353654517788) (lf 4094009387) (lf 4094009387)) (node (lf 13490512069) (lf 7822284261949826400280) (lf 13490512069) (lf 13490512069)) (node (lf 134705543946405) (lf 9150593969139103825978) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 954862087250813060) (lf 3195179) (lf 8707908114877520871436) (lf 954862087250813060)) (node (lf 93089501971846011145191444) (lf 1134999474403246120) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14966972559) (lf 1008916274136809500) (lf 14966972559) (lf 14966972559)) (node (lf 13429788191944845590572) (lf 2023466) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 85837127663780156267462668) (lf 3178845) (lf 6936714443421567451156) (lf 85837127663780156267462668)) (node (lf 94905178124557991190806554) (lf 1026919680415924276) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711950537) (lf 7084324435803647606824) (lf 16711950537) (lf 16711950537)) (node (lf 8389599349) (lf 1112511166368432188) (lf 8389599349) (lf 8389599349))) (node (node (lf 2885984291) (lf 3211649) (lf 882795691481841700) (lf 2885984291)) (node (lf 17114325179) (lf 1144024265844047944) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918371161194702) (lf 8412553061706957799468) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889361469) (lf 140747824168986) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 106507) (lf 3195139) (lf 6051225687487578062860) (lf 106507)) (node (lf 59927477723173) (lf 810734803673841694) (lf 59927477723173) (lf 59927477723173)) (node (lf 876635) (lf 783718697226534940) (lf 876635) (lf 876635)) (node (lf 131407277777063) (lf 9298113886230101524552) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1261025489527685140) (lf 3424567) (lf 9445426598155821203470) (lf 1261025489527685140)) (node (lf 516153) (lf 1008900883859898412) (lf 516153) (lf 516153)) (node (lf 51132995510293) (lf 1117015860944044060) (lf 51132995510293) (lf 51132995510293)) (node (lf 1957999) (lf 15973376110) (lf 1957999) (lf 1957999))) (node (node (lf 122606352326807) (lf 3457381) (lf 8560280123490093989908) (lf 122606352326807)) (node (lf 33539064438813) (lf 963872584167505978) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846135515) (lf 9150368779262130241576) (lf 16846135515) (lf 16846135515)) (node (lf 16980549813) (lf 9395585036) (lf 16980549813) (lf 16980549813))) (node (node (lf 99517413531813) (lf 810731505138958360) (lf 1062957271447273514) (lf 99517413531813)) (node (lf 1153027620231151800) (lf 1144030866671910996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321437) (lf 9150539918246993887276) (lf 15101321437) (lf 15101321437)) (node (lf 141304224653533) (lf 120957285662756) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 783713206178758790) (lf 3211535) (lf 8707583855704349605900) (lf 783713206178758790)) (node (lf 7449468967) (lf 1035914785042776094) (lf 7449468967) (lf 7449468967)) (node (lf 8634058124478226382986) (lf 954857684640038940) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 66527500738633) (lf 9298185950421209350228) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 85231410240267290920763402) (lf 3408193) (lf 1152999578522697742) (lf 85231410240267290920763402)) (node (lf 1368215) (lf 878304193596047406) (lf 1368215) (lf 1368215)) (node (lf 134705007206597) (lf 7822176178857304195102) (lf 134705007206597) (lf 134705007206597)) (node (lf 16040960233) (lf 1044933529236733964) (lf 16040960233) (lf 16040960233))) (node (node (lf 1318945) (lf 3211631) (lf 8117414153830718210074) (lf 1318945)) (node (lf 106115557187765) (lf 954868683447631936) (lf 106115557187765) (lf 106115557187765)) (node (lf 105181121531399715726983244) (lf 9150449844055423057960) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 13872528070710259515448) (lf 107761669537806) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6912548903) (lf 1035911486507892760) (lf 8707755023276515573828) (lf 6912548903)) (node (lf 55531042086981) (lf 1035951072684589152) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843361) (lf 9372080991117006307372) (lf 1843361) (lf 1843361)) (node (lf 70927023595583) (lf 108864268189756) (lf 70927023595583) (lf 70927023595583)))))))
set_option maxRecDepth 524288 in
private def p42880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20425abc027002e0c8c19780bb06520bac174806b03fe47143258b5725d70bac174806b16be0d343d487a317ea207c5f852e993fe29fc919c0a725852ec6013801706460cbc05d846b005648cc4ff8be9014e14b428b841117624b9e7d08f9925c710dc7cd5233804e005c191832f01760ca417582e900d607fc8e2864b24662d5e2948b5713c643d43d1834c96af029c5ab523385de0bac174847b08e601ac0348b5f069a1ea42df85c90bd205ca5abc2eb05d201ac296852915762e9c5ab8825069a1ea45df51c5865e0ca45c189e70a5a029c5bd8abb8cfa3e82325c751055e0cbc3c48329060e11ac0158017073e0d4417388db10e6233c16182c1014e071c0e481cf13e6275c4fd852d0a52104487a86db0c95144621d806b15761dbc9718aaf24662a7c8e288250ea62b0c3c8879d05d20bac183832f0646204c408834d13a62a5c2cf86fb0dea2a6c0d282af15262adc1cf876b0402144455585230b7a2a9c52980a701864b96070922b85ce48ac44545118ed6031417388e310de24ec90e8511154e106c29c8aa2a4674b8c557876f00d600a400f83290f221c8c394873d0eaa1d4c3ab875915662afc5538a97103a0abc56183b9102620441a6859f0df61bd454d8ab7042a1e643b58607060a030428c8aab099e48cc90e52e38ede11ac0158027002e150c29a853f13a62a9c2088aa325c62a7c19487910eaa1d645598a9701760ff40538f98a5c7150c4e9853f1546005c29a8aa70a522aac062876d099e11ac015841106260684072888b10e624cc28785ff1f9e10dc7e352e184221bdc33652df8ea61e4296ec3b90f3a4b6e9668812a5b304b488d52d780d6293c5458b2315ea2ddc96ac0fb06be45e61169178a5a71ccc18252d1a41e21c44b452cf804e007c28c815f01b14b3623d847300d601a40158029003e005c2e080c9035205ca965c76323714b26035806914062a0c0c48fcd258f3ddc962c14d1f514b0e03580691ee63e7c0a68f8ea58311ac00b802b08262f245fc8b3b174e0ff40e78fdaa57f028c89f52bd81b20c1295dc21506094ae688d812d20954ade95a904d022e415a95ac121022644da957c06b00ce3e3c9578f90a56704440928f58a2b7106c8ad52b188361962957c1131ead4ab64378892a55730bc93e8b6ea55316f40be52a78a5e1504952cc0108f611cc5c9925910561dc4617879d101e20441e285c0a5330ad43b887a90e754a5694a81cb03922cfa94acae3039e2b2a946cb8b03962b4a148c76b0c0e0a42943c2b305ad46e615982daa32f01a48739197050646e221dd28d0875471655f8a9f10562aba87ac9f7140e20ac4f3443b8e0a1c2c22780670052005c94c843b0d2a43d4139827103ea0e2416691c515260a8454f51c5a38a007c239842f252a0a745bd8b8f08362e0c2918531250e0a745bf528788d6005c0158413053a2dec5c58a2913ce0ff40528f98a38b0aa458050f5802e00a40f990f515262c549438ac6a1eb005c01481f300ce0a7c54790f504aa08f41299098a1eb01a487a90eb0502471287ac27904f643d221dd2990e16113c3388abb18422ed43518b1b03fa10ec94f52a3874e247611688b58f320cee158833a8877019c1398271069e071c0f48b47055e0c2c10e88b5117221a443788d1123a0b0415f843b0ea2106c5ea8bed0a4a291c0518a02a5331c2c347868d16364a8494e8c010bfe4a62950cabb253f0a5c575529d80ce00a400b827304e207d41c4838f17264a6e4158c2ea5332aec0338029002e0a7414b8b9315d60f8c94bc271071207d294ac0691f0209e47f7528d8e0a4a32949c41b20194a46245928f849e1aa4361528783964a1a946c069051d4a2e4da8932a5131e74408528780ce3d747eb824f1fc90a4620d8656851f0a3c17c8290a50b17d4941c0f103754a060e0821491132614444527f8ac2042216ac2b305a91fde3fb87230fe549f615a87a3069549ee39786428c8b0ad41a243e78c8a1c9432543e387ce0bac1f14d7f9b0635e44108d7ea4f314042ca5277808e01ca93ac7610c81211e42383b9102549ce1958228a4e30114911525f80ce497a937c517085925be487868710cb21944b7526d80ce09a424f804500e949ae4ba92699326242a933c3250452499617c83dea4c71db42885261893a497e0218072a427011c909525d9336237a217c3f5085d496e0338047093201d292ccc33180220945c95257841219b2113c22705da08aa064c0cb0192170423d8032a4ab01a404152538cf21a1455b5251954619ec5d84ae795ce19ec547524f892649360338072a447019c911423380ca08ca925c9a311794926241861b0d81491e18e83e0a48b160c921c879248326144a1523f87d61884202523d87d6120c31080410809231643288c483af01041f5840503ae48ee48788b1929e22c245fc9a5117d48e6355827b046548de020821b0c3e075291ac32707c948ce38f8935246326ac4c749139346244a917c6a90d8148b617388cf245726d446d5229917a268c43a521b878a1e7490d52279346225a912c979129e21ea911c49300e922be4c988aea44312d4041521f8aea1d243e4495792b2255a90ec4cf0a19486e3b885b91072204a90cc77304120c1290bc3bf069948561df87a90691484e24c8412a42308443374e898ed61db4744520f8c0e19523bdc7670ef5) (ReplayFast.packedGroup 6 0x1c7a754c93324392f1623d846b0b292c3632585070056009c23d8b0d0a72136c29f832f0f120ca4174851106161dbc21d847d08e611ac014801f246610cc9768bc521ea27dc4128a0b0f3a1cec30886d30b2a1fb25e2c2eb05d20c2c157876d00d603149818bc9178a3aa4977882501ca2f74445879d10e60d3446d8b5b073e0b9a981c0c5055e1db403584cf0ea2029c071888b111a21cc434893311a224b490e82c309c60d3c1a885cd0c8a2d8a976c76d16fe2e1c4f384cf0ea2029c06280e3111622344398869126624b490e85cd09c548ce58685390a7e0cbc3c4832905da144415d864b0ede10ec9769232a6034bf444652ed8052005c984860b087e4ba2919c507004e005c15d80bb05de0bac01481f526024bb491986f505da0bac408872f0cd148ce23d847300d601a42df817d260620945e4923314ed4c0e5ee923315154c060138017057602ec5bf89e71716029c0e78f92961b0cbc19482ed05d60aec325876d0a0e1dbc288843b08e600ac014801f002e10b458685352602031498192ff260a2e3c98481f525e62e2a982c473003e00ac21682ef05da0bac23d806b00d24c142df817d260e4c245fe882518554c26305866aa60f0aec014801703ea4c1c3418c1d104a2fe2983c06b00d23e1c7dc90311fc605340e78a7aa60b0bb417582e906160abc035930517fa069441580e5184a222c3ce8873069a204446d8b6b0df60e7c58c81fd05cd4c1637a866ca6072dec5d3882b104a2ee45df879d10221bec14e8b04a603141c239801f005610b44f390f513ee27ac4128a0b0f3a204437a89ff25ff19f497bc41b203d2c363258507002e0cbc194851105761dbc21d80270176152458689ef25ea4bdc4e752fd9356234297bd2f7258602a44e552f78bd2272c05492aea5eb0bbc175806b00d205cc2f4817c961b005c235802b0822141c239801f085a0bac18582af0eda03145868b7f178a3aa4072888b10e6236c17383a5073e0e8c5ee8b5b14de16e4978c7a910253aa617782eb00d601a40bf818b02e629ba5e2c1ff03fa2f449708b08961b141c239801f005610b418580a725ce2c325d1c87311b60b9a586c0c505de0bac3b6806b00d2038c7b98f8f111621cc499921d0b3e05340be8a6a8c971dbc21d847308d600ac013801f002e3aa43c8832f0646192c29a85290a7e02ec2088bc5166e27cc2168ba31577029c973464b88761dbc754879106520bac288864b0a5a2c32325c43b0ede3aa43c8864b06520bac2888abb0a462c3255dc76f0f220c8c19782ef05d611ac03580690056009c00b80bb0a92104455d8b3b179227dc5d380a701863e847cc92f514ed2aee3b78791065e1524191832905de0bac035806925e22aec59589df104a030c5a792a914bd2aee00b846b00561044013876f0f220c8c19780bb06520bbc175806b00d22aec5bf89e716f6029c06192f714cd4bd697a817c9577005c235802b0822009c3b7879106460cbc05d82ef05d601ac034882525fa030c55d8a6f25522f7297ec825065e0bac3b78a0b0f3a204437d92fb853a276a97cc9b512c52aee03580690186029c55d8bbf15164bde0be8fa11f324bd628b92e295771e7440888130b7a29ac55d86f514fd4bc60138017017611ec235806b00d243d42c980c325824bbc05392f1172e2a1c412817d0b7a30da977cbd910562dfa960cb4b10562caa754c511087611ec23587550ea61d5c3ac8ea916662cdc59f8b4b0a5a14a45978b3b0b261a0c2ba90289d5300a43ac80170eaa07d43ab87530a2210ec23d846b004e3aa429685290a62164c05d92c125de2e7e5e68b9f25e7073c3418fe2a5df4bbc0e789fb1832029c978c5751f394bbe5d889fb140e27ac2ba868323a14bae505881d140d4716014801f1022204c37d86f50a324aea754c0290eb2005c3aa81f50eae1d4c391876f0a2210ec23d846b178a2f945f881cf1d522f842c9882b103a15d45c18bf523a20ee433b88110dea2fa2754c75517ca073c3ab8bc500521d6400b81f5004e150c05d89f31763029c7c9464b8ede144417583290c96148c29a8b0d97062f84415882517e22fd43ce88110df60a74586464b8a222ec419482eb0ede192c5e28b7f0a522f24415882517b22f743ce88110df60a745844bb186460cbc194830705d60ba43b7806b13be2cac59b8529167620ac41281a516962d3c072879d11160d344088873164e1bec37a88db05620e7c57c8b4303fa2d5e3b582e68c97009c00b8323065e02ec325876b25de029c754464b86520bb41758511087601a45d88b5717064bac32581fd25e62c325abc43b0a222ec45ab92ef014e009c00b8323065e02ec3c4832908d600ac014852d082247145bd8fa10d062e2c30592e98c8e190436b81eea38b005c00f832f0a5a14a421d851117622d5c97780a70ea2009c19180bb060e0bbc17682eb0ede11cc035806900564714397866b0cd249bc0be92f10dea4ba2978d2c314ed4ba6415882525e21e8c61b4bb196ae009c00b8323065e02ec17782eb00d601a45d8817d25d1471617582e900d60d34294843b0a222d5c97780a70ea20c1c1768069238a4bc45b1864b03fa2c44979c6f705294bc61578825034a2ddc070835111260b0c43788d6a38b0bac3b791c4a5df0cbc19482eb0ede279c4ff89f30a524bb64fb90f5104a282c3ce91c58dea)) (q (ReplayFast.packedGroup 6 0x4aea966cbed180211ec239806b00ce2a0c2e085a722ba462408c90b2a59302947ce51b5a36a4b062bb8c010a82280c05292b9a56e4ae28dac06b00ce3c740ce8c010a82280c052918ba56e449a78ec06b00ce41ec89b811922e52476197843b0a221ed448e8f1d140542d68c590b5022646d2954c47b08d64a7e2f88594a46701ac033915f2316046485a4f1d802e11ac015843508222f5455d8c150ec63c7400b846b005610d42088bd5157630540358067148e474490b8fb91ed604647d052178cfa308436991e38c1619028e8ca4717aa11ec235806b00ce30bc2cd857d1f6a3d9c08c8f9c9e3b005c235802b086a10445ea8abb182a1d8c23d80f1148e3c7433e8c210c16191c32081e9059a1b4c5758c2f0b360ddc2be90009e3b01ac0338fb91ed6044c7e7491d886a036c2a68551123a3c7479f8a469e3b036c21a854d0aa2247400b846b005610445ea8abb182a1d8c33e8c210c1619043698c2f1e3a291c052857d1f39223e4cd888e923b01ac03485f512393c7606d8b57804e005c05b491d8bba4b2406a81748f6b0acc1978511087611cc035802b003e1d943da85370a66147c5018bb5085a2fb4062876d25fe30845ab831d1e3a0b6427b8a471e7e24745b790f587660d1279fc06b00ce3ee47b5812120513c763b2806b00ce0dfc5238b6f123a3ee47b5811902423e8427b9028923b1dcc3418c1525c24c2458d82f912392d5e197843b0a221ed428f8bed0a662ed4239801f005610b497f8c210ee62e4c9708f1c8f6b0cbc2888c010f6a2fb45ab8b9324b220ac617879d1e7e0f0c78e4f3f8eea204479bc6fb1e3b0a7458d4b578a220cbc3da8bed0a4a280c18b877518021d94159843b063a24e4617881d18660ee48e287a916de3aa454180c3031a0394445887311b62d5c40a86f50df6308458d876b12392d5e3d48b6f1d522a0c1d482b10e5e1dd428b85191016199c1828c2103f62d5a754c06b00d203549544939863a1d941598029002e3aa23dac32f18020acc23d847300d6141c3da82fd0e561dc41a685bf186649645b7881d0b4a30bc79b8f1d07160cd479f47b5865e30043b282b30a2210ec01480170f6a0c7449c8c33103a30bc754c38b05ae0b6427b87f70da61b640f949398eda1d9403483b91272280c0628ea910221ea45b7891d051e2c6a48ec2b1062e0c7415981fd074e0b9c46d88dd10e621a444588e9123a0f8416c817f01420382754c3b90df62c6c5868389253d2c3618e83de923b0e9c1a7838b071230bc48e8aea92730ee418e85070eca0acc239802b003e02cc29d92cd05b22ed4216881507120dfc37a86fb15d62dbc6108b1b045a106c33e91e28f6b141c6008765056611cc015801f17264964952882b0dea1bec6178c2108662c6c3ce81ff07421ed449c8a03016614ec16c8bb5071e0e1420d867d15d62dbc11691e292731bec58d83a10dea30840ff879d06221db4600806b018a0694072888b10e6236c90b82e705622dba3dac3110eda3004159806b05d60c841a68a0316de03140d282b10c970b9c46d887311160392197c511087611cc015801f0ede192c28387b5131a0cbc29c87570a6a10b4597879116760bb419492ff16562d0c412866d0dea2d3a197c43b131a1ed4325876f0a222c3459d832f0eaa1e441948b2b258220945a786d30f3a2f143f6432f931a2cec59985070056009c23d84db0ede11f40148b3f065e15144ef80c512721e4417482eb06522cac9608825169e1e7439d88110dea184249cc76d0ede1c8c3a992c1169620745a783b91022204c36f86f50b3e2d0c90e81ff0cee483c49c8b9f9316259a197c98d167e00ac2358017082e2cec599876f08f61524597832f0d060ff43c887531696164c2ba9200961b2634599850708e611ac015801f002e14fc2168411165e4bfc5a18b0d15762cfa586c76f0eaa4c24176879095771a0c1fe9012931b1dbc3ac83230f211ed632585070ede144421d847308d600ac0148027003e005c15d8b0d0f221d543ab841703ea1ed42a1853f017610b45cf898d13f62aec5d6498d839e473c5d889ea8f6b00a415d801708761dbc58687910eaa07d43ab87530e7a1ca4391851106160abc325876d00d643d43da898d17b22f3440e81cf17ba0ee41a6881116b61b7c37a835d17a20b040ff867725a223624c6c43b0a22192c3b78b0d0f221cf43aa87530eae00a415d801703ea1ed487a846b0056105c39487230a0e007c4c68c19103a30741dc881110261bd437d92cd042a0c1496783e4931b11ac23d85930a0e1dbc0e791cf131a15145dc881d177e0ee496d498d839e0c2c15d8027002e02ec4c68a0725d615d41dc881123a219dc5d3c6f513fd2636157876d018a029c1629143119e17344398ea88f6b11ac23d85930056005c20b830b05760abc3b6802717922fe460284cf039e473c5d38545017627dc05382c5228645148a088cf0f6a18544c650f5805611ac00b841706160abc91992ef17922fe460281cf06d20b044688869111a473c5d3854521ea031405380e2a5df48cc015846b002e105c185882b25de30640e7930521ea15145dc91cf8d060ff48e75305855e031405381a5058a4c0e98080e0a5db26ac446523388d611ec2c9802b002e105c15d802716fe2e1c5c58b97039e15d48e683fd16f6151405d90f5014e450a4c6c873131a) (q (ReplayFast.packedGroup 6 0x19c8908a17251f1b64139512180ce00a400b8aef138f09b413986d703e9073623d846b00d607342cc927d251e4a9c4e383e32551271e0358067167627dc51c8b6301460d6c4e3905302264482953c06b24fa01a415982d905d60bbc18e8173255227dc51c8b63170e29dc0cb8355254d4aa6410882d17362b4c3ce86d90fdd4a3e035846b08f6166493e80690052005c11d928f05660b7416c81f305d60bbc18e8173255220844168b9b256f1e74955c6d30fdd4aa603589f714722d8c5c38a7706d6065c953c0fb22d94a3e11d806b08d611ec2cc927d0052005c0f7928f254b2abc59d89f71472072489d92bea51f20b41f18b2b13ce28a40cc80a3138d44ee1b883591449271e0358067209a446c08f9132839b13740338029002e451c3eb87eb039a274c5578a13105a066454f838b071a2a5c54781ef014644bc8268247226107361a783192276462c0e68b3b13ee2b7c51c82af0e8a028c1c682c3170e23440cb92c8839b0c643d880670052005c410882d242e0e3450b89d7138e2b2c0f78199014644bc8269131226a44f40e681cf090a1aa4361926b0811485e1a7806b00d22cac5698b9b13ce28a41578745070e028c0cc8b530586446c46880fb10d2299c44683c502e60304070518b87160e3c569882d15bd44ee8c5838b070a44ec8e8c2a3170d44ee159823b00d6019c0148017104220b45cd89e716a628a43b881990e7647448dc81f30c56182c5c7867b227645d408c907ca3a31dc4035806905d60bbc40881730df6299c58080fb231b08b48b5518b84760d3c014801703de466c416918b16560e0c8c6519b96763084338868107ce2fe28c6c0671042462c4ef8b2714422d3c0cc87710772204437d8af9045a46348cd826120e5462e0e48c210ce21a041f38a3f13f60664051912ea28f11ec23585989e1b2abc4138abe865f30bc1978c20985f2cec4138b4a98430c643b382af0e8a07243dac7810582144697e899688770cdc6028829170d0cde413882d172d0cbe338867b0d020cbc4138bf923162ff2197cc192316309215fc3c502e50866297917082f330bc288832f0f6a2d1c185843b08f611ac523890b02f205fc2fa85950b3213cc27a91d11406028c9558b4701460c2c157806b24fa2dbc1ad91511e1a451c8908c21066e2ed42908bed018a0384445888d10e621a446d88d105ce086415f51d1985e11ac23d87b5121605e42fa91cf8b2a14ec8b8c47308d61332485c027002e218627b80bc82f30cbc5238c2f0f6a2d1c21d806b00d221840bc84f3121630040cc8187033e280c5418b93019627261db8172921711cc015801f0a6e14cc28f8a03176a10b405192e682f3291c23d846b00d601a42ca85dd02ea060c541417582ea0bec0bc4861865e30bc3da851108764aa45a38a4722e201ac88d8067209a047c89991312276272423d846b09ba13cc27a9135090a00ec6108bb5080614cc485859910c21ec43f58975251e44f2610c67d0d06308460a918b8c16485a8b8c47300d6019c015801f0152028c5ea8a0309e6149429d842d176a45c408c907920fa10dc83b5171a2ea45bc21b9170985f0cbc3da8b4700d6019c8e891cf185e291c79b80a3140614dc600918b23473c740999193823a41728c5c06b00ce174c9604f3780d6019c95c918a985f144419787b523a2473c6178b4708f611cc0358069004e005c52380b50a6e14940758c0117da3cdc95091930b7e30cc93e81750b4a2dbc541835b030e468a79bc5250a6e2e4c9528f3724b1464e5f68c01168e11ec239806b00d200a400b838d15d607bc0e492a10b7e30cc0ba85a51506061c8c952a18ee24b72617c027002e30bc05a853701e6300440e882b18662e4c93dc3b907c9473e8e8832f0f6a473c5a38bd524f6009c00b80bca4f7291c05492bb2315473e19787b523a2473c6178bd5168e009c00b8a47017a02a42be918aa42f00a400b92e8a39f10ec288832f0f6a2f545da801708d600ac20891cf23a22d1c013875b242e02f40358067148e02a495b912aa3a31ed41978511087611ac0158017254e03c493d85250a5e2f545da8411239e474494ec75b0da6190439787eca39f2d1c0148017182a07d40e791cea4f74a9c197843b0a221ed493d8c01259a2e4c92c92a5105630bc37d879d16361c043f6875b253a4a82966c0f1180211cc23581a9148e4b342bb8bd525a314ec26652a7865e10ec28887b524f6291c501817f168e0c2c05192a725574aac46892c990d222340734ea9878a3aa2955c34f06160abc15f82c303921d2c5758c2f071a06ea93dc17f168e0c2c1578a472592280c05192a7069e039c446886911a20afc16181c70392073c39e874b15d6305461786db24f61fb2953ca47168e01ac953837506b64aaa964c5e90a6e06ac0788bd5150602a496152a7948e2d1c0358067004e005c50180b50146414c8dad1210242453a3dac32f0f6a291a48ec75f0fe11ed6197891d176a1ed45ea847b08d601ac0338027002e46d405b80f10a8230042ca85771f6a3d9c0898fcaa36b1ed423d846b253e0cbc48e8bb50f6a2f540358067254e46d2960c1250222419a8c5c06b00ce462a95dc06b00ce4b02953c32f0f6a2f5495385770bfe3002953c32f123a2ed43da8bd5056600a400f92c914061504190852f01da4b340d492a724b21dc41e286f50df6) (ReplayFast.packedGroup 6 0x4c1603580690b7205d2977c067032a01bc7ad52eb944a283c11681891f854af63b88027003e204440991c5042a16e495e52e980d64b3e15a87a9069941ce586917713b6275c14b89d2980b41cc84a811720c12c361dc81cd00d601a40338b0d070230144f189cb0bfe0f9497a89cf01f644867ba808b1eb1301658681cd02f2005c0138389016a0e041a783b900d6019c8bb8c050bfe0f9497a9121164e297c510818101f63cdc78e813320b9448618d8767055e1d146178a1d144a283c0fe83a701860b9c46d8873119e26541618781014e3c363428a310a6628b2617c0a31e6d301600b8027016a2a5c50980a30bfe3cda586c3b9161a1fca573c0c5018629ca3f9c0670fe609ca4e3c17f01c91fce0338029002e1b5c0fa826c839b05e40338029002e07344e38ae7155e27dc56f83191e1a4b243f9843b077245dc58881fd180a09cc13683df0dae0c740fa4c05980a1cfc21d8767069e0e241c08c2f14722d8c15780a3074e48b416147f395be3c344fb8aaf0052009c00b879d0db21fcc3f6918b0eb62cec51c80b503ea2fe405181cf23953c369608c0b259e466a573c9c7039a05e4413882122422a3c5738f0d15ea0e349544a8f957e2a3c967c38d228b1b643fb4ae7a2420ee40bc8827138e1d9c035831915ce2bbc5039177163e07f47549145259e222c43988db05ce0e9c5b992db856a0e041a252cf81ca0664525514580d60ab415782b1185e2dcc1c483449d5303140618bf11d522a1a573d12107721dc43ce8811138e07340bc87770052009c00b86f5259e152c3ae89390fe21fb41c686d30dfe02d450b89d715ce07bc565929501464512967d12107721dc43ce88110dea271c0e681791d524b6c967875d25bb1c043f652db87721dc4159831d23894b3e0148027002e02ec96787f70db21b4c37f8ad9142e2b9c0f78acb252a02a48a252cf80d60e0c1c68ad9142e2b3c52b8acb242f02a42bb80fb224d44860bc882d1042271c0e68777004e005c21d8ad3153e2e6c36c83190f3a1fcc3f6918b0eba02d42a592171d5206d24e3c179138e466c89092cd973620b46055121938e07343029120a51b24045d3c99b133118160bc843b0f3a08ec035882d153e1814595895d18420d3c1ac927d16a525763b886710cf61a045c78b8b0dea182c33482f91021181618c879d0ee21d9c23d847305661d7c3f686b90da64a345c586810e821e044cb886912ba188c30286070e762e3c37a8811101e0f1428985c0938f05e44e38ba725814b2606280c317c23aa453b52c19e1a302c40d8c049e1b209c4108c36974f3c345d3882722ee0a5c58f517780d246f25d3c069052e46f458842158052007c37a86fb0429271e0bc81cd22ee0d3c11d8029002e0e2c0f789c7174e005c01380b5257e4b2441089f725822cea964ca0b169e4b0605181c923954afe51c8821149d2e9e00b8027016a1dc41dc879d10224afc6108ba70cf61bd452152bf8df60a5c57c47138f021c4c32a4ba78392308433d91cb01462e9a8e5c06b00ce44768a1911d0242413a4e3c017004e05e40e69177071602d41c189d3155e284c54b882101462b0c79b83b90f3a0f5c4e35177847600a400b90f5257e209c41091cb157e2a6c56187f70f3a1b4c3f881f315661d7c5098a9706be07448bb51cba57e209c41090f525822dcc5bb83b923954b0611d92bf104e2084014801725820ee48e58a4b06be0f7c18e81ef185e07248bbc06b00ce45da8e5c7710476019c01480170fee1e7436987f1102207cc3af86f50dfe4a548e5867b0d0230428e5d1cb04ae4232960c23b00d6019c0148017149e30dc1af87f70da607cc60e81cb22ef47248bb8121210d4afe87a8b6300d628e41af92bf063a0f7c1db83b522f329dc58880fb22f14afe51c8aaf047600a4013801703de2cec05a81c925754ade1168fea839b11ec23581cd0b294a960c491d180f63dda785d2ad133d0b7615982dc865f0d6461041cd82f213a427b84f309ea073419791470fae1fac78581baa33720844118b869e170d3c0bc87670052005c1c5838d07060f4c1eb81ef1e16285c56589d715be028c157830f0e8a20841618af511a21dc44348811132e1bd457387809e1705e4785882123362aba785c069138e0a5c7858c21169e2be48dec6fb051d3c2e03486710cf61a041f38c11162a307437a828e938f00a400f89d315362a5c5618a130ee2204c0518811259e1bd437d821515260c141168f0a865f00a400b89c70476474495381ef21ea4a944138821065e2afc54b8ac3257e1e7450987ef25761b4c0e88ab2865f08ec014801703de019c19792b7257e46f41209086865f4b0419750f580d60ad487a52bf80d649f489d92bf14414b060358b4b186e0d641dc864516e54afe1af8b26a56f08ec0e49295256e2d3a95dc06b00ce44fc8bb8119210d4a9611d8029002e07bc95251d1887606d4890806b24fa08ec0148017104220b45cd8a9f16a628a43b8879d078a0d7c3f788110da61bfc0f9928d17161a048e55121a3a22aba4e3d12115be06ec0338029002e4a9c4e352b9916e262c4ce512188f611ac4138821066e4a9c890859900d649f4014801725521e743f792b9151e275c5678acb03de028c1ad86d3252a44fa95cc0670052005c13686db03e94aa6033928f15e94a9e159831d05b10cde9548336a243)))) (q (q (ReplayFast.packedGroup 6 0x224c439886f1266267c3c087150e82143c60c841b0d1a3092435ca071036282a142c1cd02f2009c00b828510d6232405a8939016d23264e5806b00d221b44ef85ff119217742c7817513de273c054892b8306211a464c86d0bfe277c4e589d31e6e02a44f7853313d61a141f1834f071a30844eb486b82f20c6c14281cd004e005c435892b1192028405a80b701c60e2c18e851f07c20edc57348c9839a0a140bc831b10d624ac035806910da232407180c101864abc4e48a0e919307341428179063621ac495806b00d2019c4ed92f502ea0edc2ee817307c203041a7838d119203944f189f3824a0444094906693c7288450b80a71e1a30824edc31b13b6283c061818901c9276e0518a5f01860604072492b82fe06b407380e50142030c4368a0f0146297a435c179050a0734446886911a221ac2ff874309ba0c6c0138017016e21b426e8027002e02dc035806913c617740ba89db144224ac52f49e389ba0ab44edc2af014e0b0c1a783e290d70a144f1886b004e005c05b8a3110da2ccc05192ae90db0acc1c5831d0ebe0b62435c9e310da05e414280d9039a163c18d89db149e21ac49c8c2f169d276e49c8533112621bc4cf831b0ece276c5108a2d0e8a1a143c049db8a3e14cc2c7889310de267c445887312660c6c3b3806b00d2009c00b8939016a30bc59b8b2f018a1a143c0871513b614342cf817490db0a140e68027002e2a9c2c7893910d9278e2ff81cc93b7147c49c8ae714be2cdc2d5850c850b07342ff828490d702843b385330a3e13ec4f1428581b207340bc8767050a21ac0508b570a66147c27d89db10460c545618a0b13c72efc5fa8685018a038c445889310e621bc499899f0f021c543a0850f183a106c94e868d1855276e5cd89e7153e0c6c3b3806b00d214cc28f8b7b17061a1406280e31116224c439886f1266267c3c087150a1a167c2d5817514cd21ae142806b00d20b6c4f3886b14ce259e2f2817485b7019c03588231416293c0cb82da850b01ac0348027002e17742c78175016e0a144118a0b149e2f744b38a8a850b009c00b80b700d601a40ba8a2916fe279c4958a6681b307340bc828501b124ae0c0892a92cf062c495c0a5108d23264e98027002e0e2c436ca13152e02d4617486b80d6019c514818105b7468c79b42ad96664bbc51042858bfe1e740359305050a0ab439e87410e861d1416d87f10fda1b4c5c58a7b13f62cfc0c58385147e2d9c389c0fb1f510b6e982879d0ee201ac01380170bba163c40980b7179a2dfc4f78a6f14622ccc17582f3077e0f0c0c582db16b62c240f480fb231a2b62156c285260a1e743b88027002e0ab42ee858f1026203c05b839d077e0f0c37a871310d64bec4f3486b90d6299c14e8a5a90d721ac0c58181145121ae061884711920ac4436886b014a2dfa464ca25014a2d6a436c0c300d60ac4435835501f60294051916d22d62c24599838f045a2b62435c3190ece287452181fd0cf621b2423c06b00d2431489c814d22351c4e0138017016e01ac4e98a9f1536294c5098aa7031603ec052911a855b1e743b88777055a193c2f2880e8c9f0bec3ce877108e6007c40686f509961c0421787ed0e4e1d7428e854c855b0a14982879d0ee21d9c974881110261b7c37a86fb0b3e16d4327831b15ce0ab44b382b116a60a7457e42ad953e2a6c5498a53156e0ac41cf818b04020b9c46f886b114e01ec0a94285a60a1e743d887710ece0ee4423917725d220442cf85dd0b6a1b7c37a864f06362b9c38982ad151e2a6c5498a53156e08b415883a704020b9c46f886b119201ec14242ad8ee2211c2da917707724ba42cf88110dea193c573831b0dbe259c15682af257a0c7449549678ece259c58c8b6b17d207f41d382e711b6238c439886f132a24ec3c0921d0d0a2f44299925092cf1d9c33d81ff0f02265443988db1266258c17386550e3614345af83a914e524ae3b38af916862c9c0fe83a70cf60ac4436c2e70f02236c38ec9b513291c4e39e87410e8a1fc43f6838b0da62cfa327c76713a6273c4ed89ff13c627cc18c81fd074e19ec15880c705ce236c471887310de265449d87810e2a143206cc771039a05e43b38b0d0772295c974856f0bea17749828847102a1cc439987930dbe45dc37a82150e261cfc06c89d3139e276c4ff89e3063207f41d3867b05621e044ca887311b6258c17386590182031c20c851d13e503663b3864f14a6296c53f8a6301b207f41d3867b056221cc436896301822b9c32c84190a39193e3b380c30c9e2a6c57e8b6b01b207f41d6867b10e621b44b1871d0ca9193e061831b0ece0ac41d4886d15262adc10082e711b62374471887310d221bc4ca898f12761e049298aa30a66149c5538aab099e1c7c327850e90db0c6c3b380d910e6236c17381ff03fa2c6206cc31b0ece009c00f892b132a1e04342867b24a214cc2938bd101b22fa426784e3060a029c18e8b428e271d9c55f8a071d5241cc5b98a87184a0c6415883a90cf60b9c46d88e110e621b44ca89670e2541ce03481fb03fe07f46128b1f0dea0f0c14a4b0d82f245dc5868829153e0a7c58048b7931622da586cabf158f0aa45cb4a57839a2c3483992eb22ee2b1c03485ff260a4a9452b52eba5d645dc1528a92a5d741cc97581cca5df029479b52eb8bfe0ee497492ef25d6) (q (ReplayFast.packedGroup 6 0x1a045fe8bf90c161d6c369864303de0e343f949ef842a08644eb892a865f2abc59d89ef21ea1fcc5b1832f15bd27be1a7838d18422b7a495c179039a2abc46c89ef170d08660e6821912562abc1548b8693df0a748bb8b10925708540bc81cd0432236406c882d1255278e0a882e724ba229a495c79d153e257449549df9dae0c12495c0f108e611ac266853b089e2dfc514847b08d615dc2ca923291b3466c966421981b203c410a81cd02f211ec239846b0052005c43681a911b20e0c1c681ef1256086495084cd0a76113c224859513be4a7494a91cb13c6208459d80a91791278e5a780a917b924ae10a81cd01b205e4239846b257e236e4ed92a091b303640d480f5042a07340bc847b08d6236c95f92a107721e7429288d90b2a1fc246dc0d9042a03c443681cd02f211ec235892b2542473c3fb89e311b62b0a4f1c82111b62aba495d0f501b206a410a80f110da073423d846b0a4a165449589df80d62abc5538a9714a6485c54d492b842a11ac06c81cd08f614942ca87f701e221b446dc06b00ce00a400b86d30db207d494a92bb2396046c0988893826a419a10ac1cd01b205e423d847308d610ec96083270ee20ee444988db1256278c0d48215060a1ccc4ef8812842b07340bc92c101b210ec1dc89e303521dc423d847308d608524f1c0d902f2073421d886b2581085610a881513bf17044edc52f099924ae07680eb0509236e51c882714950a161428f3691b31dc423d84730e461ca440991c50b81224e0e6914690e30efc974484790e22362161c2af0585073606c852b0a8214dc0bc876711b6284c5188a2d146a0c643a186850f0226544398933039a167c2f4921d13c6031c50741cd93b6073406c853711b628c42958a35099e05e43a18a1306321d9c2a08a2d0d0a1e044ca88731266211c07889eb13be292c449841b1036290c52787730dea0ee440a48478a5628d429b8a31108e24aa4edc17911b6284c18c80d90a6e28c43a187670a8228b43428781132a21cc499852b146a03d419389eb1125211e06080ed019648745078a07108d24ae07b92c30356283a46dc1cd01b2236c07889da91b7073406c852b0a8214dc0bc8027002e236c4f7892b017a1d7c4ff85e50be2282c52f4a638ee21e744074a0b8ebe005c235802b082201a40c18a571416298c38587050fee0a3c1c78a6b10462b0c57a8297164529ae1c78ad305362c02531d29d14c6208c2d58a9f16f61a148dd4a6395862efc55d8c1c94bf2e0c4118bf514af1dc43ce92dd101d27fe06c81790a6e150429585e513fd282e5ee882316fd27fe3b3806b00d205d45298a6f14d629cc53383190e861a144118781151626543b8879d10e6204c407896307861b7c37a8a5b14fe07f4958492b8ece01ac034892a93df073406c852b0a8214dc0bc876700d601a44f7892b9e6e15bc2ee817513fe0c644958a6f14d61d0c3428781132e26ac53984cf125a138a503c06b00d205240a290c293ff01ac0348f370bba05d44958a5293df236c013801701b214dc05e89d787160f8a46dc1cd01b214dc0bc847b08d6009c00b859b1e6e03cc05e88db17b220a440d8b7f24f62f7246dc17901b214dc79b80eb01e60acc4eb83190a5615043b3874313de236c414857d16f627fc5c148db8e860c643b38bb917e22e5c34288230f02281c4ca930520e621cc54388db018e06141d18eb105cd27be0bc874301b214dc79b80eb01e60acc4eb83190a5615043b389ef140e206c5dc8bf10d0a133c3c08995132e21cc434893312c624b427283fd18323cfc3468c2503fe106c32c87fb0a15281e3a183190ece30dc5df8bf50afa27fe34284cf0f02138c4cb89f3935624b24f7c0d901e649ea4ebcaa7157e20a440d857d153e2b0c1dc91770ee24c141828a9314a608540c19196839b07344eb8a12839b036429585410a6e05e43b38319039a275c5188a2d146a1d0c3428781132a21cc49985ff13d7133c3b389df0836290c3b989e3141e031c90e859f0b56293c3ce86f5101d278e035806902ea032c2dc8173149e0edc4118a2893bf01ac034850f0a16031c2cf8175141d275e4eb85f10509275e2fa806b00ce23247b3811d1eb1232609981191f69073606c85410a6e05e423d846b0b3607340d78893158e01ac033882916fe15f47da81191ecd224e525882914510736235847b0b36005c0158411039a20a440d8285149e28a4435c32724f50a16050806b00ce468c035806713e50736235847b0b3601ac0338bd9149627cc050806b1e3a137c08e916e81b305e40e680d9050a21ac46488931046206c5cb8abf1496275c4ed80a316960acc18e876505b20e241528aee93b701ac03392af1f1e3d5c2fa81211f39275e525847b08d62f642cd80a51e6e17a40d692c3150d224e435831b0ece2b0c61b88290e7e2e6c4ed85330a3e275c5df8bf50d0a03143c0899f10de224c0728a4f00d6019c95949db97ba276c0528a4e93b72f7461b847b08d601ac034859b149e15f479b9127219a17a40d6915d029a2a2a464c17901b20a1443581cd004e005c05088c9158630dc39f80b713af0c6c3b385330a3e2efc5fa8685018a1e044e9cf0b01c5273e0138017016924e66108af4919305e406c828510d6073440d8027002e02dc55f80a106361d9c299851f09ee2ee45f88a4b0d0a031479f80e31116) (ReplayFast.packedGroup 6 0x17fc4f14a038cf219fc60849e382f2147c2c785370eba0364553801714ae01ac034817510d6009c5018abb24fa1fdc1f181cd156e1c2c52f8abf050a278c05a81fb15070c7c1144a0380d601a40ba8c331506280c5578bec957f2e6c1538af49577295c00b806b00d205d40138ab7050a02d418f838b071e0b341c28a5f044607ec10289e317362c8c14c8af493c7208c4f38a6716a606542d589e2956f01ac0348175139628d45278a0f155f16ac0c48fcc954f17940bc4aa3841219aa535c027002e03c405b4a4b80de03ec8254a39876a29aa4f7c3e105f603da4a9d13520aa044c89148db818e133c28748d18a220b0a434c76f065a4b7a34dc0a3066f4c0c161432f8ede1a6c3c8422b8ede4b7a0bcc17901b200a400b8a4b065e0c941c6838b066e08ac388433782f20cbc1c5838d01b20c945258029002e0cdc115c6d303ee08aa19bc179065e0e2c1c6838301b20c9446d8a4b069e11f423d847308d600a400b833702fe0f4c1138229038e07dc180820504121d6c37e879d10261fb42cf856f0b2a45c429d88d1144a2c9c157886891a30ac44f7886915f20a6c5654869861e1d1416088d110d222344a985d513ee4b2405180e093df28e451085d5061e1d1416092fd12a5278e15883a901f61d9c18d80c313c50cde06c832f14960c9419b83e491b30bac19bc2f904510cbe19782f905d62a8a197c0d910d623643ce877111b6292c0bc847d08f611ac015802910221bd4197875f154e27bc96e432f90d62364438832f05620d3c03383910db209c40e381e1155e0cdc3a08745167d2abe557882d171619cc5c74aaf97f219cc5fe4aa78f3a1dc4159875f154e2aae39d86d30c212a9e3ce877105661d7c39d87ed0c22165427981e507cd2a8e06c8a4b04512a7e1778a9b85fe08a254bc4e90e75236e06c886b11b62e4c03488d905ae29be1508b1a94a71d6c36987ec91b703644358179064a0e0c1c6838b16de2bac5238b4711b629bc54b8a0b0352294c8b880a90a762f5254bcc33180211ec23983e5076e0ed42e28a83163616a40c38a8f845a4662537cb47148e0c940138017140602d40518a5314de2a1e1db83e494df01a403383d300de41148288279163629ae102828a94a730cc600847b08e601ac2e28a830b5203ec89448db90d62d1c523832500d2019c16b83b916360f941168a0b11b6280c051806f20a1236e239846b11b50cde19b87b58ece0c3c3da4a4b81b21a848b84a0b804e005c4ffc0f1016927be23d846b09d2165216bc3c30df60a56102829482f303640bc82d70fe31a7c4c642d781b205e4159831f0ebe0b6423d846b05ae1e743f889d789ee1652197cb6f16a620b45b142d782f20364159831f0ebe0b5c0ef806b24fa23641ef83b7076a0cba485c7310fe10cbe239847b0b8a01ac96b890b065e4afc4108adf14ee4b54588490b96de20845b1432f80d62bac6008a83148e0d7c197417981b205e4435c76f065a1d4c4eb46ff8eb64aaa0bcc0d90052005c0bc82f9039a0bac11482230d3207da0e6c067251d05e606c81790f3a1dc40e6847b08d600a400b88110b2a1fc43fb875b0db21bfc0fb822682f3073406c88d900d649f423d846b004e005c2ca80bd10d605e43fb48d991b2496210ac3df05f2088a0e6c75d00d649f406c8029002e08544f7879d0fe21fbc48589ff16de2d1c523835b0da61b6460a81cd15d527fe3b889fe93df03644f79259140f1dbc4ffc32d13ad27be06c832510d61dbc4ebc69f0f2121ae192847b08e601ac6008b6f168e291c619835b07be0edc54185c5065f16a407d9180842b1d740138017042a0cbc05a87f381e20f8a197c75d065e1fc43fb879d02f10cbe06c875d042a0c94035927d00ce1fcc3ce87d3257e0cbc4358b6306b60f7c13983b7076a45e456f486b864a019c41083df04e60edc1da92d68fe71d7410a87ef0fe605e695f8179065f2cec4108b4e82f301ac93e8029002e0cbc4108b770da61b641ad92a903ee05e460e432f80d649f4014801716c60d6c19747f381b2181619283b907bd085646c879d0fe2242c10a8337967620b4595421591b21e743f7806b24fa00a400b821516c628e45c38351065f1b4c36c81f717f205e456f421580d649f40148017105a0cdc514823b22761b4c5c581cd83ee05e60e892ba81b301ac0bc80d9039a0854197882d0fe621ac46c8a9f0f3a181493e8b5313ae2cac51489ef06b61d74610833693df2dfc595847b08d6009c00b8a290b2a02f41ad85770152453a4ebc47b08d60acc3af832105b21fc449cc0b30b29181610a8179039a21ac46c879d0ee20cbc4168a9f0fe6086406c847b08e611ac033802b0052007c00b893916560acc3af832123160e3c51486050b2a13a427b85250a761cec8dc8b83085a2dec0f9862b0c162e3c20d9159236204948584939869e0c643b38067055e1d14610878115a6265c36c886911a20b040e3827090d71fcc0bc832f0432085406c886b13ae208456183e3169e0d3c1c6893892bb1d9c3a1921d0f0224ae38e89328fe705e4197882d1042086410a81cd01b211ec239806b00d219c43f9886b15861a1433d8681177e30ac60e852f0ee6182c3ad86d30b7e2fd43208175087e2a2c97085a71646064403d90e88fe7236454f879d12b90cbe10a81cd02f200a400b8aaf125627bc19786710cf6))) (q (ReplayFast.packedGroup 6 0x2cca50ec55b14392d1e23f8b438d6a1acc39d4b3b80d2021259bc27318f524b6976892c9667123c2fc84cc965f00bc23f4aaf8bde2aba595c6f308fd2c9e24a927896471e8c1a34b1f88fe2c6e1fc873a963302347c04b11889e1c42586c37b117a268c4784b09889e1332582c5cd0b052c0616580ba95fb492c4b84af992ee0dec47ac98511e921f647d887c95eb13cc2ca4aef917a268c4654941934a2502573c069158600540404ad992ee49042c14ad38eba1fba567c06b012e49fa563c0970ace0422561c49d00d201ca2e4c7750ee2172255fc7750ee216fa55dc2f50e6e19a24b7c96f08092ade432890e9137261444d4aaf900e17123e8c7d10fba1cea555c78d0a9d2a9e3618a938b8e2512547c3d507b60c12537c2b9056e00ca533d2250d8525e64a789790d85297e02584950a02104252dc15d02c20c1252bc1ff241d293e245803700e2489436045c7929e25e22e1c5c708de170a51ac47108f217022d9c7a70ee2210c2d9880e8df31be4378847e94631dc41df92f090271dc44094a29870e1e8c3f74963865a08a21a2c06b056a0d1221dc96308764a6c6004a258bea1662510c2ef05d605f250ec5e30b3124a64948460868b0ef41a242198ede1e4434f8218941f0cd408f8a2493ef01a451c49b3859a089a38ec71d136525ce4d28972850b01ac034828493d71d5c50349c988f601ac23980690b8a16fc28c89c893cf0ee442283e4867b0ac407d833c93c70ac419e49cb80d601a44ccc2ef05d605ca4b3c9b51365258e21d8b9292671dbc196879092130bec1f24903934a2422469c7eb0b31142e08082d7a44e21d2156c87d11f62442142c3c105160bfc0b940c981920aa4150917715250326438806905ae0a1406482ad14de142c49942ad80d20b5c438869f131a240c4b182ad0612234a4b1c2a115f1240e1508afc91a703244b1806905ae1dc434f832d131a1e4439e875712660ac443882850f32259c46982a11611234e48189051362234c59d882b243d259e1e8882b05422c42469c9011336234c16081c7044d258e03482d7019221c414287710bca24cc2858a6f0d3e0cb43c882290e460be4409450b9052142a499c2a1163d032603482d702fe00a4982818f0542296a014c17f00d600ac0148017003e11cc034893302ea16f41e28173019206840d389f69267063c0d38a7691cf266c46942ad86ae0ab2437c0a705851de64da88e6855b019c1a7835106a62d2c1568aee8a170c543b380670e7e1dfc4cc899b12020f441a7835706d20db45938acf055b077c1364285873e0e8457e417982f217fc15689e302f203642f884cb0a162dec1428a2c8a1701a44358bb510462efc16b82a116090ab60bc85f113c6005c235802b086a104406c886b02f201ac03382db055a2f5460a83fd0a162e4c2ff8a47033646a483b812122dd193e09091228a1721ac52385ff050b009c00b83e3050a0e2c05e42ad81b2278c00b846b005610d420882db02f2009c156831b0ef20c5418785ff0a160f8c1c580bd050a2882285c01708d600ac21a841108e601a4033801f13ce2dfc295842d17062e2c1fe850b0d262e3c20d91a721460224883450b80d2019c8d590a70112442a16dc69925390ab64f1817901b2009c00b850b0a5621bc16d8325016e17fc436806b00d20f941f18285055a0edc1da83b3071a28c40538a0f143a289450b822d2262447c0a190c685b705e4285852b0eea278c06c886b12662d5c1428a290c9e0b6a499c5ff02f121ce3498aa290df05e4285852b13c621ba327c79d0b6a204c3278a6290df009c00b80b7154e272a285c43513c603644358179004e005c2a6832b0a1605fc437887312c60f941f183b507160e3405e8285143a0a6c50b4873886a11cc00f802b085a009c23d84db002e1dc43fc879d14ae2aec4ca896710e602f44998285146227ac51a496788fa00ac01482b30ebe2aac3f6496392c628a44118a4e92c7060c0cd8a6690df05e40bf806b00d2259a285c0d913c621ac21a854d065605e423d8473004e005c28581af07ca0f8c1dc83b7076a0ecc1c5838d0b9202f41428a35149e283c50e8a25142e16ac547450b886a11cc00f802b085a278c06c886b0a9a1d9c00b846b082205e44b18b8314522dfc3a18a5f157e2e3c3c0841b133e21bc49d84cf00d601a446d850b14ce167c0d5817494bf01ac03387730d2608249848ab71715258e21a8473003e00ac21689e301b221ac2a6817900d601a44118abb132a21cc4b18aaf14be2a2c0d5896694ff04847d44a5f886a11cc00f802b085a009c23d84db0ece005c235841100d21e7416b921b14ae296c5078a73157e297c53f87ed083608043ad86570c0e29ea557c933086a11cc00f802b085a1d9c5578a31146a293c46d8a570836290a55dc767002e11ac015843508222aec3ce8a57157e1e0439e87410e861fb43698bcc957f19c494e8a0295771d9c00b846b005610d42088bdd0e861e04338867f253a3072557c767002e11ac0158435082201ac0338933155e2f745fa88db083630ac349929d183a2ade33f83fd2402461409090a6955f10d4239801f005610b4013847b09b6005c3ce8a5714be1fb43af80bd154f17fc1424a5f8f3a1dc400b802b08fa00a401386d30c221c0453192890bd20bcc142873b0ebe02f252bc7710d261bd492b49e382f2) (q (ReplayFast.packedGroup 6 0x472a403c8070b7d48762e38862986710d407886011865485e049811d0201034e06780d3006528960ac810d120a289290ac49d00ed484e24387bb0d8d484644b918aa41f06fc1195209920e155c47051f38c3a1a1a8f6c4870f761b0a8edc5170855219e35481bf10ce24a28e7c015010147168e28232a3971b04935918aa38b231c4944f3f89323cfa308c1c30c2146ee1418232a363155449451a3838200ca4ddc8ef1375466e099803700e146660258416a32f1b0c8c6c45f0b0518fe318863f0e75266e2b3899aa317137c20450f5809243d28c4c9870dd145e6913855722f204028c0d2270aae04148bcc00f11c145b62ab9167812604125dfc653083d2e6e20f86e91233261c48c4b7f812e04225a7c4950096140420b465b8ab2142a315c0e901de0c12308c62b0cb61842595c4c116752c8e25d8057010d2abe04b80b694af15742af86310e75293e35482790469270e35382810dd5197632e842e938312ec02b8080936b13045cd49ab897e2d3a4b7c3eb12dd26a63958bbe934b017c527450b806e142a4d1c4c116551ed63a287b48433206410c499b897a2aba46dc76d11b5264e3b58a569323046495a498f896e49ba118c065046108de032823693171dac90746578ed6195a32cc76b0cb119563b5865488070fac201423980ca08e211ac065046926160329238880f0fac203440987d61022200c3eb080110161f58404867f0ac419f433985620ce2286c76d0a1925663b6921c8eff1d9c3bf47838ece1e0a3bec7670ef91e063b387808a1f1db428748058ed22012400c7691001200e3b4880288430fb421040ff80c603fa082c0630209040e0318102883b0fb420e441f87da107a080c06302010b0615782c0858b0abc162407d80c201f2038c05f00e1241615a8b2291f712fc5bf48ef920a23ba45dc90511752256482889491bb266c46e486791f6219a47cc8fb11f1231e47d88c6916723ec459489f91f6227a441c8fb1105247e4d2891e8027269400948ad934a22b249dc959127524be4ac892e91432564450495f9316257a4bec9ab131d253e4d589a891d326ac47448a3936a228a4a4c94f138523de4a788f6924f26144e049179326245a470c9a311c121764d1885c924b268c4be49239346252238fc9910e3d118649284609243248c230491f92421182471c92708c1238648f846085cf238c17348df91c20b9a46ec8df05cd217e46e82e68027217c009486790ce004a431c8630025217642e8012a28f01ac0348174a0e7120c839513fa49a119c0844aa38ee62a8a439c77310e50cbe3b89288865b0cb4197513b8ee64b8289cc773261118164228604a26301ac93f410b80d6042a083c06b020d0436035810c821f01ac087443387ea10ca215c3f5085501fe034807e810f01a4043480f8ee2203a1a6c2b506990d2e15a834a902f1dc440b48118ee22042084c06b0211136e1fb84da80ef019c03b47918ede1e42208c3f3082120563b88814813f0ae404f42d985660b62335c7730cd544a63b992108cdf1dcc33746678ee6199a334c7730cd119b63b9866c88630fd4218442d87ea10b2308c3f90c21103e1f9840e882f0fcc20b441587e61052209c3f30825071615b81c4810301a404050e980d2488203ac06700e914763ba851c95770fcc87440838982020a396c72d1575297e1f98a5e90d721244354179903205e206cc81901b13a263b38e88a23f0fcc909511b8dd616c44a6c983130a2532285c05f0232024c2858070a1eb0c1407782cb016943a6026849509fe18fc20b50d98bea2bd2710c55f1c412bd624a8af4a18f118c2378594930f253c4c350c580be1aa41278a4ea1631fec375407380ce127403950918d4e1baa839c40520d349ac3605045892a3cfe03392769e6f00dc01c913e9e3b0fcc24a84f3009a1042786c7c30b053c2e173871f246223720fcc221060907c60fc801b03e1020e0348055050e020a754c31d064e02d20b3c167060938862ae873a986f231444e48e585ce24144724c338f16154244cc9a5113130be1f9848d08212dfe034856702d62dfa615cc2b20ea418c08b909e985730ac089812d22fd30ae8d0812122d930961fb847e9843096c12091da98030fcc026841297fb47b43dd91f297e3090c8484bed97da048c09a90c297db433408d90d8958f01ac5634be9856a48525eecb89173a20845ca4943928626144864bd98ab616525bfcb7f02112f565ea90b3024641a25eac11f026e46225e8c7a710252e4e3e186c296a736ac6cf88211b592d2e8b384df241122f65a988bc810b01a40b180850bda156c5a585c50b922e6c1e18b929793023c7b44ad995b204ac08a812f20cd2b6656c81370246417256cd07b023e45ca228c45908ae11443e18ad8977f1cbc35a866b0df92ee619a8e20976b174c2c14b2b80d20204042802516550d2615a834897372e6c2e24347856a0d1a5cdc6fb01092e5e0478f6e972720dc9444b8f81e206ca5c3c3cb06f5233647d88cc970706dc0d9832707bd275e2ee89d695b32b64361498f931e1c7a5bfc021010122a64ac88a896f7019c9304b77a44e23c25a5c5f9091e156c5a5859296e7012c1f9848d082d2dbe012847e96d710d42664b5f8a4216fa443c993110d2d5e5d38954912f225c5a9c9a3120d24de4cd8936969f14842e04b4b8ab6177c0b185c10a42) (ReplayFast.packedGroup 6 0x187c3109118a21b443430e910a9b631d9c18d80c311b90dc631f804d082d0dae1b5837106be385263bcdb11b6631dc1a88c7a9e6f3cdc7b04db39b620d541ad8db29b6f36dc8f3826323b136de127824b23ed218615982b910c10b5e0498037020a0b5c0384db585664ff49ff8db506c631da6d8cc791b620d9c6db53ffa7fa0d741ad8c8aa7fb0ad41598dc31b620dd463c53f7856a0acc9fb4dc7a7fa371c6da83511b854ff69fe8db706ba36ca9fec35706d236c29a1c06526854b562d392d4a7d702cc9f546c787b206da35fc6bf08aa1b1a9fdc6f7085d4fe63f18596a7ef0f643f1839483b3086c15e81d8a7eb48ec0ec53f384363e829f8c7750ede152a9f7c0511ec94fb60688032a7d71d948dc508da11a188485f471992ce1da41d793970e322e8a9f4c4f51c414f9e423871ea7cb16944ac440d92ce25420f5c1eb081a0f9a9f1c051094e01f29f0c21b1fc9421e12d825504b2421a994c74526514f7e3bc89a6a7bb046c63553db809202d204ac09501694f6612d86c2a7af015c4c753d58242155c08053d3a48616022cec90324c1165e2cb84670b394f469208586a79f1584926859900324f36086936702114f2e25a84cca7931fec2d853c7913a231411a53c580324932533c48b14ce01c29e1c56702b617029e0d16d015a0d742c253bf8f86161290bc557242d4ef64a1858491f323e44a353bb8c020f640dd53b9913e251a9dbc16503714ed619a8929118e08d29d9c87500e14ec625a8157010128965128108a75f0b2405a53ad8d5208da482c01500421584086913100ea16641de838712094eae2f884cca75307fc33b821ca74f07bc0f9869513194e963a0877aa7471bdc9d0c2110cd1256e07285d9112a256a9cfc0c5061a0384445888d25164bf4286871505854e762b3810aa73700cc537820b06094e66061818d01c91e863cf87a108fd4e5e1d78802a72b19cc4c553938512058459d539184f608d29c7c49d0b2920e63ce88390fd94e363a28780a7171e6c4f1434987660d229c4c7490afa1f22944c05725114e1e06385a724c54e163ca8802a7071d24189836910dd4e0641b83c30df60cba9bfc81f074a0f42735c6f5102939a61d183d09b13029c0704d879cd236246c386731b0939a673586810cf639a2735ce6f0cee39aa946c829062a1dfc94683d0a6fb1e744094b058aaa2c129bdc55b097a11fa9bcce210fa6164a9a9c3ed26a54dde1e28816a6eb1ec42c953738b2a16742a987b126e323849b7c9710d854db6238936b946a16fc1e28810a6d322dc46a5319a6322dfa9b3c3bd12094d962b08594a6c711e42ca53618ac204329afc0f501da0c129aec7b10b31201e25e8806a6b749042bf535982b62dfa957c567255d4d5e25f816301014d5613b8b3a802706fc00948678126155c43348b3916625ea9a9cbbf0d4e4cda9a8c1bf03a948e60499238a4a3058c92848bd808222f491f534f8082187c91b923b080941ce1f59072a69b159c0bd523f890648fa974d2e908fd2b1e0b58ac6a6671d8c999534ba312238a9a4c3470f5611fa996c27b26594d1e12a9346a4f3010493c53478d4e4d04987532d80c61aa4494889f118e4cb29a2d23b03a94c1e1219306a5531294954416f82de0202996d32d02014d0e35482430d824d062e388e2a67f23944d0533d8aca11fa99dc0410c42102299cc6a911c14cde48b8920a66b146c21649d78ab6275a999c1e9250d08ce354824304654cc613c932f8d5208ca996c00d04654cae3dd85d30b0d4ca6187877ca64f0bfc1465279a4f248ec91b50738c3641ca992c60f08654c8e2418402a64316642ca875d0f3e1cea98fc4470cb94c761fa8447131d4b7e04992dea6371ea41df8810a6330ef40865261807e498298bc05b0cd210aa98ac62d0c721cea989d24108c122064c38880a62312a4374530f8c424c22986c5dd0b254c2e43e8070a6131a9c3604b1f8ab6126c2ee85950b3213d427487d325662c7a983c6a924914c1625488e0a5f70c8416c52b5a56a01c297ac4f125654bc643a891310f623145df800b13094bbe0b78171060948ce2e79232a5db09dc92a52eb812e0432974c10d0f560d1a314c411082618a427552e183ba00ca96fc1450ab20402580c5f30b2503ce0798b00a5bb1aac11952d7898202025dfc4a5177d059e0b48166a5ab133c28684e313e624d2966c0f301d60c12964c05b06094b0e28984daa5830814146465d8972197295fc5cd0afd10c63308430a57b02d43b280b6a57713dc05c441d894a194c20e52b5855a1012959c6b10d5e1cea958c76305b94abe0ad8108a3771aac0df91baa557388439d86b108fd4aa6355891ea54b19fc63752a1923e252a912c4a5244902fe24b80be8c7b00b40f940bf8c7a300205cc0bf003202e2367c157010d102e24b862d0c72102c710859b0d9e11fa94dc5690e7530963f287d31c42309439d529582ae2dfa930c48124c14a2625d9254a4ff137c0555279886e49ba93bc6e912fe260445f8917130a107e005841ea4df187c202526189be100a92ec04d0c7a105a92cc3bf0f52205a92bc60b0cd1494e04080530609494625f85c4a473156427cc929113e0402275c4eb09f21cea919c5550b01489630f8437244948c64898906a44b101432989071226107a908d211242d488631081bf0d8a2bf411951cb807e))))) (q (q (q (ReplayFast.packedGroup 6 0xd5c60a8029251909fe0c9887116ce0d5c0648819107e0ebc4e58c1512021cfc10ccba70efd064e10c8b8b068a2c540c9834f06ae52020c9c345162a08645c587b1019227dc42d878d0f16064c1848311167e2acc1028a0a832727dc13f8bf9068a2c5410c8b8b183a4dfc0bf8193050927de1a28b15183a08645c583a50f2a032440c8069139623f44b388030dbe0a3a4e5c0c90bce18048a38a7b075e20640c78e68875f0c541898c150a8627ea1a2c21905422e2a13fc0c904321ec442d8bf9183a2e2c1d288fd04fe259c5e6949d0a4616945f2427f983a08645c583a50f2a032440c88fd11fe259c4a7949d243e16a41a7835714f60d145b34219983a1da4064881904fe2c541d78219060e0ca4193831d07b60c944e58c1513f62cfc5598a7b0e7e1dfc15781fd01864cfa13fcc1d0f2a032440c806b00d227dc1da8ab310aa3054147828b0e7e0c6436f82ff0efe26544b3880310020ec42cf9492843330741d787950f62032440c806b00d2216442a8bf9182a1cfc10c8ab306321dfc4ca8967100a167c2d485a514f62f941db80d502f908660648855182a21645fc881904322cfc13f9397136e2e9c49b877f0ef60b8418d867113f6282c1048a03175a14ec2978bcd27ca2f92505c22503be525c571427f88fa11ac033806904f60a04372904918221a4c104822503be2b8c36e825b21f908661d78769019220640358069055e0c3ca07899512ce200c402827f0b3e16a45d18a7b01820edc0be40c988fa005c00f8473004e01a4a5780d902f230640648c1d103e206c40e8b8b182a2fe451c83250fe21a7c2a1853f0a6a14a458a8b3f0f2227ec5d68bcd01762f942168725014e21cc60886fd0dca456a064d4b5295e05e460c80d908f611ac034887116ce032451c832507722c541f2949715c60e2459f8a0b22ee28fc60a82190eae2f342cd857d0152452c13c90cc819352bc0bc80c8a96b52bc0bc94b5183a52dc064c0c9171552dea5a8c1d295e181406c54b5a95e05e460c80d9103e206c5c58c150d3e499aa40d48116cd52be0348f8d011652baa59c53d016952c606280e0a95f019c7b84285850a29ea431c8b110c552b63a582c2a2ef2cfc51f806b002e009c034881b104e30745fc917713ce06b458a81af14f627ec05a807b01f6028c86154ab8e8a0b02a54c31d294f1d7c94354a5849241fa90ec6a9037e487436054a38e8a503aa40c06b290152863cc89e2a93f0f0c40a549d903e526e3ca8804a9330eec1a6549785360a9c1528b15171627dc559549580d60e1c93e549382fa29ea433c03d10cd08c69259227046a08c422f800d020952464a78996948719ec521528d8e7e4a32a47c7e30b3152363cd8804a9170c7c3b181e5237152263cd85a91009521e19182d8a90b0c8c3ac9286a90711ec23585f90b2952061dd8644a8ff093ca3ec48b00e151ee3548a66a8f349a44904a738b4a16a4539513f82ae44fc926802108c60202a3bc80902ca17124a6c6ed129a16b20aac557066a055461b9390a8eb0f2c3df882ea8e706fc4c254718fd21ceaa36c55b096251b2a37c2c7044207baa36c5df0b8951ae249925ea8cb0114a3254698aae0cd40aa800d285d519e23b86fca8cb099403a53d787ea4f5a22dc3cb08b54e463559390a8c7050459d54618bfe1332a2fc5ed099951762499404a8b312fca2c545b909e06eaa2cc16315cd515e19082d4a3b712dc8ed54558a2e5022a29c019021951460288bbea303018c19a86ab2301513e34b83e6a89b11dc019544b84ba01c28f7d1df2152092c8f754498dd226264638988a88f12bc5995415895e5052a22c5070dce1934215445b8f7e0dea007c45b001e11740aa833528872274462823682ab0cd409181048137026c0aa8108a8830b340f7465d80ae19721cdc3d9073550fe31d862f0e75446e0409255028209dc88d543d861e0b12a1dc7c30d4e299aa1cc2b107522392a1bc1ff0cad070602482cd03ea00b415b81c121e9195e3038656a86b130402b8663085d2cbe035856b06862cbaa19c4910fd617e436e85990c7618bc7104c01891a300291fc0630d52093419a846111c6226c4628105001a4eb20ebc041247e243c46285c70c42120c0df82490d52075c9d686c505760ccc3d88398a863127c1358076a80b1794a024f0d825e173c2aa84871e1950be913924b020608c40a09354a85b121401d8402a857113427993fca853126c23c86cb0b35509e25785f1282950962ef84cca847100c4a1857ea84302040dc805300aa2a3aa0fc90f0b8e1af2a0ec51f0999506e9169382a833123421e8410a82f119c26653d3a7a601c2a0ac4430999504e0b189c0a8230fd421f898e9b130c346c444e7818e2562073c5750e92139a06fc0e705c2037aa07c30f0efd10c602d8430a5930164964540d89321042a05c9a10f0150262ad84b70b7d105e02384169c331124207401b805a006c05d4cb78cfe1e0261fc4cf09c530f69b482c4987732dc61d80a50146386261dcc3b187a02a461f4f0b8c0e3c2aa03c057097610b2597cb2f0219501625884cc93df0c9c4f745118a220b12a01c495082d500601681f4a7ff1a841134cb79876328c0538cb6a7fb125420751f7896a02028f3c7eb0fd2190288cc7430efd44362c7875d0fd943ce2dc83c5102943c688690ed21e2186c879510da21a) (q (ReplayFast.packedGroup 6 0x6fc8e24a038c3e08f45015537923e25fa99cc065267154d607894e8aa67257c31155318aae3d62a97c83b065d54b648785c7260e3d7aa95c28505b21d7c2cb5529840a0892a93c3b507bd54961da828caa47120c202926b0d89548635389f6aa3f1a9c25288e0aa3b1a9c252891eaa3721641f1551984b2545e3e19370aa230ee440a44ed89da5442a8ac4f729d151a609194688037006c0f753d1a4c2137c09493d11219544e3d5834aa973045419a94b8aa230264961550fa87224f2a86c6a904861b0a982c0652609201e289880695f30f2c57c550b879e1fec4175509807e41caa83c6a70d85465e12c87c3025e465aa82c1f5005a02f2a81cb9f133954064be8965132546262529188a9ff539c48748bd917a53b2a7ec62129cd4626329861b0d4e120c202906912de243c14b9188a9f31a9ca7c532785f64c9aa7dc90f0b8e1afa91cc063247148863549220a78f4f1c07f54f98082188412a9068a9ef1df4a7ad2b9043953ce15982b703e953c62a0853b0b25534632994d0a4df010493754ef92262efaa76c6a90492483a57ec61b0d52090c57e800720d153ae3539068a47f155c091923e95fb4c1c57e823287770eec14654d18d565342a74c2cd0171531625d94c4a9cf171c91754e584b22e4aa5bc4bf02d652dc087522f848648baa71c27b0dd553864a285c724254dc6353937095f309643de8af90d853c3612a86a91e194d1e1f59346a50312745ec41f9843e07e2786cf0d29a9197e32f9280a9af09ec12194d69e1b2bf49074aa79e1a1f0c55354df91d2217aa6dc12929b5537604b93daa9b7137c91954d98ac2042aa5dc0632975535e96e8afd24b9535631082550d81534e990847ea1b3270486c9288a9a309ec37454cfa7d216543f48e20a7d316649f48596a5b31584975499193224b64092813322e54b664c892d9224d4b860f692e08c7b006431e54cd859607c2a65c48500760484a6394c9a48601c20b7c05302dd531e2ab81210b0553163b9877500ae10caa14c1570215468624d94290db944ce8d08137026644ca8d0d1a1026244daa61c11f02623e3aa60c071055a100aa5fc5570aaa3eda44bd261112e485aa5ed261055a466a501c1bf14054b760df92dca557126c95554bb8ab22382982c5550d564c12a5cc559028a040a8c8c2b9056a0432067c0cf01964f6a8b4d191024245a2898c157226252de0108080a96b10d460854af812e012416680bca53715ac94d54ab88ce52a623c86dc82b3056442490f4a93b12fc0b18b3aa92f007401881eea92b118c23886dca9271d8c943548d8e461cbc323525394b6494a976c04f25d952263ba80d50609520631581b0a877126c3f58a1ca16312a485853d9886e1012501c0411405460609191808c53098ca1d41d9807a0762226c44d0c51484601f9210a443092491051cb890e472a4dac069136945e60319178907f298c41f43458ea20d120aac23f02a936ce24593d8920b1274482436b86d636ca16bc11905ad4aa603292a8a44b010491254778bde51da007c011001d32de3a08cb6a4bb120c92e4a4f8486293a8c5c03f23151ed615787b4a2b7127c8ad545f861e52aaa20c3ab291950de33b9436a87b1d14a1e542b8bf64fe2a13c49300ed4cee241933aa71b0c3c9c6538b87564e2a9c9c4c127254b0e2b192c293af12744eb519b8912466a4cdc15b133545b608e916c932719dc4c95069890641a4202540f893a5192a06c38b29511266023940c882f126420b53eb86424faa308c6b30c210cb63aa832ca7cb25fc37553c9886e2efa9d7c5610b314dfe1da8292a6b325c436245af8aaa16ba9a2c5cd27914cfe0ac88fd076606d2987c7630c81263e1fa898ea61b18ac9d752df8ab6178c2ca528d8092510293ec48f0be24f2a92ec255261d473e2ad930ca34715842cd517786820564083515b84d601d28a3c48f284d43f632986e8a1b30f0414650498ca625ba734cba711d530ae25b847e983b04242378080983348dc60ac8af118130462ff93ca97f312a49a54be5815e00ca2c5c58b08fd2f3602b931e975b11fc58dc3f7163505a62b0849300ce12d49278019003a44c40b492e8968f044496f458987e613bc2c48b469717184c9844637889618dc6004b6787da155425188e0967f16e44094b158892447a571c613081d2b662b393588c6718cca154ab38ac2436253dc5550b0928fe24b925c941712749b24a03a68a1012490c553124127ee28b85488087010c03a49f78aaa4c124e5c4b128bd272692784b5239d23f604b810690930fd402d91a2907f205451883b9072d200e3cc87c88f1b1d3c16140c98e8e0322239cad918550ebe2d384e6868b02a42bb8c3e850b1d9405992fa84ff11ec23989c9035217120e6c7410d02067e18c877c81931aec3cc83610f8d00a60358029183203241a7927d16ce067c5718353050a2e2a0cfc029183203241a781cc819303241428b8b103201a413f8b67073e067c47e877912ce0d1460e879b0676200c36f828f04f62c521a2c029183220dc064429989ee0b62142c0c90052213c60c419f873e272c5fc80291832032440c819f07a20c544248c1484ff00a460c806b292a1e8c1a68ae307760a6458a419f833e28fa0c9c3ab291100a60648193005221145c540298326032441e802881cb0314072402984fe064c4388b67073e) (ReplayFast.packedGroup 6 0x591e12a81d49407086c2408a02ac8b1b5c88f5643879e402a6d9c6a71b65587e025961eac831234a30563f895e10f4599563d89ba4dcab1dc04b2831297e2258a5eac73113c93e5637886a172c2665131896a44c22b8c61b0d4e120c1f589731206247c2b8958cac6b1eec3e1900aa387096c8e156338f76532a922c133248a466ab18c08b2195459e09b91669233514448c962f8ca61a9c25286e8ac5b1bec1e18810ac570c2c9b450b3a22a022c85951bfa37e4052b14c61b0559589e1e08292a9130f04a445621864a549a905c3fd2415500e01d9402a11b58848465403a80601c28dfc261237d589680a82552111588eb1090150c3a4222b10c61b0c3e423ab0fc44909f630baa6dc48129b558761fa80670ac217c4a77847f120a4c84307842ea8c31124a30561b89ee58662f89364abdb0f5c0dd52d98ad657b28d1d2d92345503694292bb281a55a2615c56700d60fd46155617802a016c92b8412ac2b01541dd8b3aa9cb1a9c24394e4a84b12c4a12561382d61712a63c489298d584619a82312b7723c41bc52d9812e56ec96c5539847a54e2b07c0c32872502aa80c8550d2a1e429b4c2c126d20872652c30d014e0b12651c76b0c0e5402650c25704a6471a63bc11f0262430a1b5cc7706d632946508353194532961b283591949583602482cd03ed582e0458f74a0c7427c829811d20c55826b048d470536356ab04c29f054a36bab03c5230a7210b2ae3d2550782020226cc79b0675034626c80d1013d227e44f88c72b8d58162369254ac07015c25d842ea57703c495d5601856a0ae40ab8106abff1fac2cb55fd8436280aafdc2b70566011413481eeabe7099caf955f984823ce2afbc6ad09364deaafac23d1de557ce15a82b30fd60e62af8c25304823c9a7a8cb9f11a93cd67a8827b1e6957be128823d1e65569e45781d294df019c1f9804714dd52de2b394b6a32315848c855858496569a8c3c113230d4606ac2900088b3489c243824d08b24602af6c09706860432af5c48b04c65682aeec60f0cd154ae09490a4a9df1454a954001ab5655ac00094ef12e1102e24b83f30fd6297c2808b4f08165736237859aaa570274ae6536b864254aa289c4710bba144c9b55403abba21da9bac49515760134a0186130c621af47109374abd3126caeb4899828a2d1c2ac8898a587473c9619470a6174c2c4bd559d890e5672433c48700ca219a20fc6a7094a1ba44bf8981117e245c20f932eabcf4accadc55b5806e56d2a25c8b30d81459e01c944a986f30dc8b355e58b4a1b9aa24c6ab28924b725dfc00b177d46fe12791beabc72b340e78ae4a887156408d8335037e1aac122944322cd578612493508ae315c420055df92fe26044818917080a00045df416f897e05ba779cef31de20c1244cc899129616c2824c61f209157769348408a7eb49bc30f93f4abb704648bf5169825a45a2aecc55d0a39242e393890aa36b46d408f8137224d575e3f593aeabab1f8c9d754718fae51c2ae9c38302194b4e39592d2aba3320c62285a7190156deadb812d02263ed2a61d4c31f5e04647cb41038fd655a207fc0ff0206003422f8236a69b4d3408655cf8d563fdaae6c4e909b5572e2ad957caa2b03c4a8a55c989ee4fe294fc4f7253d116619a845788ae1164ae3c105001a08daae2c4850076532609b94c92b81570e44a80e0ab831efc58249fb8bd227eaadfc4790b3556f62f2957c8b0f1efc2c34bd98bbe2f62addc385017947968f2824723a556e63f5849b0db956de53f8fcaa3431fac8d055b5824a01c2ad9c2b3056e07baad8c3c50b7d56be09681251f394d9e3548ff8959f2b3c96c93672345555e15995568cbf015432f55ad92e21b02ad5c6a720e556a6ac79068ab4f4c1409b93b2ab4b3fd421b8feeab47110c21754ebab1e53aaad0c7bd2a0d53a631594e8855b12148cd82ad2315567e0ad957cab3b1eeca83446188c2566e9208584ab330ff4ac655978e621fb2904d20924c1277e76c89deab2b17fc94155938bf2123c2cc55918d4e1eec35e558f8c42186c7f1558d8d4e1af2ac5c14101fd56262fa8596ab0f0acc15a8390ab0b155480150f5812e43d2a7dc62129f648f2ac1c7bd0262299a0acc13100e1026e2b0809b009201ac2b08b7f012e0562abfd57f03755606964898eaaff032c0db4629826e18a2abec517096e1702abdc6210d8955e619a811f04624ecaabbc593152f13d454b4bb58f762ed2abacfa509be40b2a6ec2cd29b955ce24791ceaae30464aa793b2aadf48a49d6556d866a08c2ab5c6a724914f66242803b0c364f629dfc4df0aaa4efaab4c5f52acf13dc2cb556581e217d42cb81b5281a02e2ab1c0f109ee02daab0c1330f76299a079c04901e5557e25194baaabb0fe40e18032aab72014aacc40d0bad555e18e8304aaab1e3c2a751c384a609048e152118aae48425fcc0630ab22fe2132c04504c9554e02b84bb085e5546944821121b144fe93591ec983b307489f554f895252eaaa6c38904dd552e19a9390a8f31554a3c9260aa7b1a9c9a553b9aa7a4ee490b55498d4e1ba2aa3ca930d7d551693089432a79550e13792148b5f141c0a085aeaa8314ec0dd4c1d802a00640ab8c1caa7f020401080b5063a06c2a9ec55709be04742c0426584ca488aa8bc0630aae545aa9dc7750ee2170aa9cc27b0d56))) (q (ReplayFast.packedGroup 6 0x40bcb63c827103a33ca8b2d1650162493a62ccce118b216a467a56ab99aa33241fe8cea998b32a4b558ce09987330c66252a5ad8e1a0c95256c799ce1a14635516586420accb4982fd151e03da85fd4571d370114926409dad260edc62d809d08f2042a04ed693076e316c04e8467021536de6db90bf04b24282660c6710cd6361a31ec5610b250276b4983b718b6042c237809d2a3613322b5c77b0e3a51021b8ce9b19810276b5c8c5b2d260edc085846f020e0084043832111fa0b643b18759050a02742b582fd0566515c1b8856110da4e743679697086a14bc31e926d0dba08ec07b83b7035e0f547128c51216645943df8cf12d523382b61ccdf19b61a04634463d98b65a4c1db8107064223f416c876300324934139844f045218f2367c6cf2a3706bca8d55cd88c65732367d693076e316c14286cf07c65b0c47e96c708e6213c2cb4bf184b62fc273cce790aee15e473f4e799cf215f474756c7a8d65b0ab62c183033a349c2be8d2ead871b3cb3d536ba6d6515c9ce96bb1b4e224c03a81db006611b423a85c48d9f5a4c1db96b918b603c4a2b967726d6576c083810b004211bc36796c1ad823d9c0458f82ad835b0409b81331f2d5b067ab81351ec15afe7da8f67023e4002b5ecd8f0afa367ab5dc46308ce17125eacbd520055a4e1909692ad730c841da969387ba5a4caab52d785164b5c1465579849655e2b5bc1a92d6b0edc0bb56b398a240c2b58c3b5041e555a6d3c321015e369ab57c72705b15ab60d48cecad570d8464156a9904233d2b53ccdf19c25a9640d8ce2a40f54ec6288ed4a2cb42f48b294bd240d576e9b58892a2df04ac08f916e8c7b23f4083863d28ad46d623284750b29418e07888939126418c8da81332bb5418e4499062ab7f11a4adf520398fe329c1b08cd289cf16ac27351dfa11a429a663ccc717fa401a663c7bf0f7a480a65fc24b04c6477a65eccbd198e15d465f56a388525a72b50c855131933b61db8cec9c4b170c62890029987330c33c868518d9330e631867b198535ae712867b1ad55a7e59d842b00b95a7626d87af0e755a6e1f996998da61902b4bc7710772555a74ec821104e3a7295bccab190a326466c92b69657109c02e8b2b0cd93bee1da87730422555a676cefb02e533166628c6f0cfa33b2b4ac84f0fed5a4e390969181e20b62b47d09d049a424a449d68f1126412c09190569127046c449568f826246d2b46c81b1b415a2eb458c6118e20d8462e568b8b862f54685837706be35cab44c8270af240ba74dcc630d0233126c3cda51b0d369e16c8727013d36966d286750d0619fc6d34da59d3619e433e8da49d37368c3428e9aa69b33b433b8c6e9e7b32a4657882119653bee9a6810699b333a46558361190908361068cd89deb15f42bc8bca99b3084c5f24c5b87660c8462d83dc99af335c7768efb025e3bd266bccd71e7a04ac7914cd7825a04dc7904c5b81e25a22628cc5118b6335c2d58ce298b716a42d38cd898a3314c62885a518b547de02a91f686931e8c1a4568986420ecc16c8723068d5a1e0458f7ead0b015403f5683a6a64032b40c25704b242eab3fcc83191615d463f567d8a5e10bc28e567b864203dab3cd2e129252f960588be48407081c101479b8f361de44b384d904f64e5ab3bc045249d218e0df886326a14cae243932aaceb4fecaa956738df60a3235ac6b508fd59c621a9404acdf17ac388566d8f762c129fdc057095e4fec944566b8e1a401ab34c4850809569e9af9554863f077c18f540986561a841144203840600ca479c35b01461e321bcc1bf066a58441bc829f2b4e23ca985c7a5101d263e1f5848126090afe01d848b261655aa02cc5dd0ab6145c4c7957d2812016415f536388d24d8ab33cfdf043640a2b32c5fd2829598e80a90130c3a3f6a0e2c60d03895986acd8976acbf12d459d565d863652c29a4c7230e5e19225d6c0cb0b7205da5b7c4b516de43a25bfc1cf1fc522ceaf088b3245d05b62b38b7f25d605b4a3293488fa71f4c36587e51759596e25784451665183e30786b6913f227c494559f876e0f7aa44c5e90ace567a99ec44928094ca62ff9414a39f124c4e54e1589ea473a226c46707e64cf42264043893e09ac0214deb8b82170c2b2962c98174f7c4f1431f863e529a5fac20529110a66191829897c30acc18f8304916b0ea445a4a8b907a58b21b9c37306c2385253bcd0f1bfa16ac6f348d18e8a23449944a7394e6302c5f085ab14ed29ce5398bf50b4e2a2a685cd0b1bca34342d58df29a1737ac68585a51a2537ae2d385a91bd5385e1a9836d06ca385ab2cd00504363f62ac8c12d024a453a9dcc4812771308612b8c20a8071214a015565890e5642000c4370001197e10f865eaabf0fb4aaf554589025512a80c4f72ac94aa61f692a8a423120490849c3895a270a940c5e3250151ce11e9472a9df0ca4a805319812e4c62652c751194913661d584d8a84b123ca12521d8ad253ba8c5c4812315446e032921c8b1b12a488d45898b1a1622974c06b25d1471603291c4929b12a44a6543384ce50ca9a9c4a526a54c8623c9320acaf1e9423f4f1d88923c72b2ac6f50b7d594e2f593caaca3169c801564f88ce1702b26c4c101064e4c92953118d4e4c42a8fc3ed2a3d592e22193d6a8c312d4a305649890e4d0635393412611) (q (ReplayFast.packedGroup 6 0x332c6688c650e7e067c4ca89670326211466a414b864201fc17c83dd035e118c21480e707be06a462d8845029515ae5ab85d682971ec4b6488190ad631246598ca9195e0ec40a5456b8f625b240bf87990ad6314c66f8ce318d20ea40cf899512ce20149c286df0d262704147829f192d1a4e628859f0642147407896ae8ad715d42b58c5719e616a4aac81928ad715d43d896c90ef6130e4cf89570bb5118e21480e7064201fc17c83dd035206bc1ef8c5b050a213c6588cd32d9221146234429864201fc17c837107b9039e190807f05f20f7407383718eb25a42073c0e7064201fc17c83dd035206bc1ef8285084a3becb428371084703c44364371a54a0dc4b61859709861a4c62f8c71188631942ba807b108a14bc21485c32229039e190807f05f20f743b19690813b2d5c2ec407f81ce19c4b5080e7013a369c3679693076e5ae4b4b828506420cfc2b5807f08c611ac23284232cf2021ca8d85972d865aec261869318be31c46218c65085215d403d911488470c841428c5b2d2e5a4c17e86cf013a369c073833f0ad601fc235846508ce11a42118671076e5ae4384842516560dc2384c321050a316cb4b969305fa1b3c04e8da701ce0cfc2b5807f08d61194233846908465ae499984c718c6324414b8c7c884719c41598435254a330c3b196792272182cb514029948200a40194191945a28bc019407f867e039c33886cf2d260edc17e96b9050a0acca8d859708464a94b618371084a2cac03f84c30d26317c6388c4318ca209c2ba807b0322445c54790e68d271a0414f8c988987326c14f8c6e884b10949a68ce6884b1094635867318d9109633d868119c9108e04e90bf067e0a14a8d859701ce19c46d386cf2d260edc17e96b92d2e316c19093330d26108c384871d09862cec02e84251c4a5b44b45867b195a33bc1b08c868e3b0c843b1949303da0a1415996792aba11d423b852f2d391c265238a431425109e236946688471d8c15991390c16495c1fa842708461bbcb3c847b2d391a4e1908763292607b407386710d9e0a142088cc323c61c0492b456b8ce249ca19fc86d109e1fca073c0e7109e039c3f9886c828f21441f140e78d9e5a4c1db969718b60a14190871d2666546c42b80e7028d052e2d4814a828f32ac62a8ceb199a339c66d85a92d9215aa073c8572a361b3cb4983b72d2e316c142814701ce3cf462396c72d4a337a0edcccb104e3342073c2850d9e215c07381478e821d3466840e7850a316cb4b9693073a0edc367809d217e1c74a8d96b906424ccc3cd88570d26076c1f180e703be0894384827481cf0a140738147067e052c62b433f850a1f14653833f19a51f160a58caf19e2064c2ba89b912ae06442eb414b8ef615ac4ca8cb112ce526a0a3ccf319aa32cc67a877b0aea1e644cb894f0f8a1ae413940e7850a165c62c8c510a5e10a40fe80e70b5233cc66a8cb30ece1dec18c8575056226545d18147029645ca073c285189e315c62685750ef60ff44ce899712be27cc07384e101421c6ca2b81c70c4910a663985a91885076e1428c5b2d2e5a4c1ce83b70d9e027438e951b2d720c84999879b10ae1a4c6d383d501e2515c16c81e703b6077c3938c2f08523252617c29f18c110a662884290a5e0a7c3518c2f18c6482c6324c95853e31cc2b58c6e8853167c628851d053e0fd42148a1300651a4e1908ccb19be3384671874d0ef626544b393850dca3374b6581df0d26089219fccd1067e3192623ccf518b233842b58cf090af546c19086cf2d260edcb4b875905b25acc3f9479b9926311c6478c9f193a326464b874d0b522074a4d856b136e326c49b83af0a62325219fc79905621d9c0fe8319033e26543bc89671746526c9c2814b04f60cfa38ecc5b2d721b3c85f96970f365b3c14d871c8ad720842b5471d90ae0a1462d86cf217e5a5cb5c879b24061d34b4983b7073a311466c96d10e3a546c641471d9916323440d85a90e391e6e14296952142322c63f8c8d18f231d464487991036402c3cd89a7243e5b4a850d6d72142546cb6a56d797e2401a850c70921415b56805829b193e326c4108c96ad2b0c843ac82d910aa1fca66cc32118ea0a7c62e869f0451215e85f86cf2d725a5c62d885719b21d64a778cab19323214116829723b21a7c6354cd9850a0c8466c8c990536321266cd49303ca33645f890070c6a4286850824123b133666458c7f191a31e463a8c8918ba1d2440d879b132a067a42bc6cf18b60c8466c876305b203c4190949303ca1b3cb4983b72d2e0f8cb4a88572d671e2c29885c32d655a561f1828518b61b3c9019693076e0e74b5c96972d925a52b68ccaf19e20d84644569590325b3cb4a96d118e20a5c64556d1ada2311464685a92da7216464156d186c20a5c63056cf991e32741b08c74ad2b1c74b4a8c8f06c23272b64c7430e9233c2b4ac71d2d2a32bc1b08cf0ad2b1dec14b899518c231cc4b394408e3b322c6468c8929361c743bd52b9a572459618c81fd043942fe8b2849d16f642faa53c319223145961909165294e49b4b4a51658d9e5a4c1db96b92d2e316c8b283e3035e05fc14296c9194e313c6658cd319aa20742d481932d9b26e44ab85d8ad930f8c0d7832101e2515c16c80450eb2488c0ef96cd193a5b2464b56cdad965b2414f8c70ad970a7c63456c98aea) (ReplayFast.packedGroup 6 0x1de43bd94a7043219cc6a08d071ba20edc90c420980fe0e241c581db08fa26ec1bf8209145a0ff41068a13201d28b623e8ddb1bc236ec6ef88270e8e4e945d38c7f135a10a2509c0e71007123420742098ce219d433f86831bf2352c104927283b726ec073820b00fe0dfc1c5871b029601bc65e880300de03241fe8415142503266698ca719a2076c33f80c929224e92509c25b2029200e03f838b0e36082c8e181e310051c6e106820b04b640aa270c99d132e257c4f986250e3613824edc79904324f7c214447188de11c4b4e49bbad42150c036820d041601fc1c4838b13760b3407891c308fa1c724ddc07f07121d642a1876f041a0e2c19082b301ee46e40d483d303f2555c42bc7c508fa200e15286ce81cf1514073435fa16e092484a40e7841a01fc1c4837f07160c84159835f03520f4c1ec80e71da2555c3e287f3a84e3d9a3e2c08b23ee3e0a073c54108fa0a9436792190536113c939820501ce1e6e3cd8e110aee38323cdc57d0af2382a1afc541041a01fc1c4838b06420d7c91180f7059a1c7423e82a527fe1b3a38ecfcb011e3d9a1afc32106bd052e73c814a88fb59fc38e847d1be11c762be85791bb51b3e38e86cf0af215d4632471d9b26367c2bb8c708e13090c84246cfad7a31a223ec5771bc111ee23e944c806711ec23a80328d27470c14d82a52c4a35746ac83fd1aad195ea529070898735d41168d6288d711ac23d859a841b17c4106420f9c425a72106c07f07160c842cb80b301ee14ec1c5959308de2cca068d0b501a241ac096917481a3083485a409f81a2027c26a85468417082cb4b807f07160e2426181af03520f4ca18820f2aae1dd476a8c510baf342c0378ea089b70a3459d44c380fe0c8407b838b071252ac05982d1015e525415984c305fa124436e92b309b614ac4ed44c386421c341f2435f816203da106c117024241f2105c07f07160e241bf83210e165a841af820d0415108e02a8284841b0be438680f107c9082e17c8193292a03dc0d4821f092206a4a55810b07b24684a1894950dba083435686af0d6214bc14788110b82110c333820b01ce44841b8c121023a3d5a073d67f01ce052a105d0b3041631421afc07f07160e2419082f9032614ec248820c867f0cfc090811d20b50cfe85c811922c50a1617c830105090cf623284770db90a16034939b24a9087e02a8080841f5254b5d94a90b890836a4a84cc841742cc685820780de3d9a0c9c1af10b20f920a5cce9199a15d466d40e781ce052c2ba829b192d052e6538cd103b6324c667822d0ce647a2073c29b193901fe190828518b601fc17c83dd07be06bc0d480e7040a0824b42833f01e2515c16c948b043e077c0f187592446052c95b81930e1a59fc6db96d7198a480cb6885750ce633ba0c9c32100fe0be41ee81af0352039c1029685067e03c4a45945703be078c911814b0326369c103820b041a1b740f3420d88d61194101420b88fa11dc1014207942e286c10141e798425b5c12c8f6c8327316c190807f05f20f740d781a901ce0814b42833f01e2515c0ef81e32446052c16c8727050a165c104820707be042c9ce846f2cfa10cc4228693204d052e14285972d81039e190807f05f20f74211832100fe0be41ee8371064201fc17c83dd035e039c1ef881902fe316c0a5819303ce39047248d730aee08320f3c0e7064201fc17c83df10320f740d481af02fe316c2be81e71c7e346c422820b1c95079e073857d064201fc17c83df10320f740d481af02fe316c0f38d6f19f6082c4228d7484171e542d483b12ab5079e2be832100fe0be41ef881907ba06a40d7817f03f6316c19e835f16ca2d8c152829f1b7a380499988451df6083c1058e3b1c8638f45f28681039a0ec4a2b82d9132a079c39392f912ce4dac32b949b083216ac28e8e3686bf0c8403f82f907be0f740bf857d1032083219ec819041a34620c9c14b064201fc17c83dd035e0a142cb80e7032615f41b1900084330ea419e4193864201fc17c83df10320f740d781fb03263a546cf80f106320c84a2b82d9038e1d8c747868129ea07320c9c0e7029615dc190807f05f20f7c40c83dd035205fc0c98d351a0a083626194a68327039c0a5832100fe0be41ee80f118b60c8403f82f907ba06a40d782850b2e0f7ca2b81932cee576a0c9c577020e042c9ce8019004211bc2338081249a42cc2d485a7099a14bc4228e8c8297039c190807f05f20f7c40c83dd035206bc62d8285029639f47408e331a56364c07d820d06be37849998e7f039a26544b38193108a3a0a106c819108a3a0c0c989bb2715052e190807f05f20f740d782850b2e039c1ef88190352316c0a58d8f1cf6349c715873f075203ec1b1879913c623ac47782a5174e26c46ed81cd08524ccc73c414b81ce0c8403f82f907be20641ee81a918b60a142bc814b1a5238c41d480fb06c61e644f1917f11de23f44d882d90e7a10a20a5c0e70af20c8403f82f907be20641ee81a918b60a1439f814b0632175c340867b041a10a410c89ac841b0a141908b5d16b638b47178763041a0b622ebc73f0af220640d4819f132a265c4b3894f0852345c4228e3508c716a41d8949a88530d8c401414b99fe35b41d480fb06c61e64605880281cf0c8403f82f907be20641ee81a9035e316c14280e70852118c0a58ca7189e)))) (q (q (ReplayFast.packedGroup 6 0xdc60f1807f07120dc420a852b1bcd10560f1807f07120c8442c837f1b821e6438d81af069e2a1c2838dfd075629dc68780fb0432031c47688a9030605421b8c415035e01fc1c4837f06420dc469e84d313ce3712269c07f0a6e0e2c1a7881b0f2a134a1b8c4150e9215f403f838906fe0d3c19087990bae1c6c6a7881b09aa4e244d3877912ce0dc238dc1af13cd175e3cc82b10ece1d242be807f07120d3c18c85d70752086447588ef174e26c4214881b0d261c6cb4b852b03f6237406385411b991c6e03f83890a82375a349c3190d0a1e022ebc8590a6e01fc1c4838b069e0c8438d85d70d251c6e42c81af064249ea349c1af150e344a2ebc7991036134e2eb9388882b21640d7853703c601fc1c4837f07160d3c1908d431bbe36ec18c879909a6378c40d841504322a1c6844415882a23aa269c53700fe0dfc1c48dbb0562078c6ef876710b20d3c19096970a56134c0fd8dd91a120ea410c80c729bd175e4d68415974e105226acd3d13b633da269c3b9035e16e440996b725b203da211c11702423bb220ac3190a821dfc3c187430e7e1a1472f4371a716510407c859f2d6d0d7e1af908b047a42521afc25304824702123d169025a0484123916a85c346bc8c390ae83b70b840ed91e485c30d7c84542df8772204a142c3b52d624e6a130c3b910820f92105c26120ee54ac82a420393221fcc8339057022241ea0f1c0890ec653ba0a5c4bf043d032683290a5023a4152044c0890a7a02249f580b3041a082c03f838906fe0e2c1a7832124e2032407b85370a7614940bf81a907a60f640a581e304060a1416f8cdb19c21aec170903286734d5c14742e1a80a12c4b2742df854a0a6c16f88272d8e31bc64d82052d2d0b7e6788c71193a2084102969719e90a1614290c10486426a142c25b2081080e3b2859f18a2204c3988c010a09078eae88c83190a322c63e8c89104e19fc04e93a4829705fc938814b0af20a140fd81e31a1a36f46f28def01f60ea415887990eda031c10c88eb11da23744548319029e351c03d82051b5d078e2bc876500de30040f185050e62134c40984b10b81078e2e189bb14e61d941528c010a0a0fdc26a829103c6080a148cd011b2a16ac6d04285ad2e555c2e185d71da9052e938814b1be234bc74282852d2e555c2e18e990b563b52142c2a50536367c1028e1082970a141b8814a850b0b7c14283a907620eb47138e491c7239147268e03196e5a5c77d8995040a391c97c8d73083650da142c2e305be34c469a8d231a3a34b465b867f074e265468a92f91df60a44699414b8566052c6988d351a22348c68e8d2d050a23ac9c589e3067234dc3c9822d10221bec68a42858cfe2e9c49b8cb7274a0b8418c85cd1a0a498c90c841b1a65052e159814b1c4e392471c8e45018e169c0a888a7174e24dc65b93870632106c6b992191c8d052e0738de91d163a1c731867f029623ac4768ba7115232dc9d282e10b9a05420a5c21927160ce43c98e8d045a204437d8e0e81cf031c2d380e6828b169c07d83a9018e039e0a888a7114a24dc474850d0e2e0862064c07f071202249f5927101ce032404480b3041a01fc1c4832101ee14dc29281a907a61f14b4b95571a16170c76a40e780fe0e2404493eb24e208347b340c9841a082c38d90b704864252044c74d016201fc1c4922301ce105416680890416051406480f120fe41dc31090708193082c044807f0e9a0b3407380b1082a0e24911814502961e6c1bf838b064205fc14280c90bfa0c8403f838b06fe0e2410580e701121d3416680b1082a1e6c9118145029605fc14280c9056602bc0b3854302fe0f941dc83b50846422483290a9215a045c12a87bb1915108e0bf8423022e41b4310905e88475aac2118c7d07fa31fa211c9af05361aec64d881b218103260bf847d2d8a588c8ef870f07ca58941da80c90d3e1a4a142c2b3064201fc1bf80b1015e059c1db96ad096a555cb5b805507ca0a14232965282973c0c77786211ded05163a680b100fe0e24911879b015e0224105837f07160c84159814b035e17942fe8423150e23f40a2906d20de1eec698818319d1051608b8ce918aa05144ddd0bb0f7642f2211d07f1dda420c0b387bb2d6e41746988ce901f639120b3c8fd25d65ab40b3846f08ea108a3a6c3210e9a03da4d7c29b1c1a381c64e8d1507fa060c83b47f38fe6464c82647f38252045c825474d8e9a022403f838907160c840d783d30f36509c509847d02961aec12182a5053641448498ef30d9e137c1028e0c8e130954384479b80fe022410683890fe51d36044820d041601fc1c4838b2cf606bc509874d08fa40aa3a6c3d307120e2ca138f03216e42a482c955709be0a9414d86cf040a1e6c649426184c2454c09291a884c304b40999134819332f41fe80c883b7098412791c08113076c0d7832101ee1d340ed80e70162105403f82cd035e172c105837f064217f41f283b7076a23f4b2f89bb01123de47bf8f891f1a26bc7ba49bb9f823f1c7e88fd51f5226be13096328e9b076c0d7820d00da1c72104c1af2cf5076e03f83890716076c23e89bb06fe08246fb8ddd1b7e37d46f68c85104e1d240ce84290bb6255c4d7420980fe0e241c581db08fa26ec073837f069e0c8415982091b9e31f46dc8dcb1baa374c3cc874d104e1f244d689a7174e) (q (ReplayFast.packedGroup 6 0x1740e282f505e60a34874833f802a493a19dc3ed094a4cb2148c2b5056635546b48d7d1aca360c6c086e506ba3d0a142c4432c05081e00a828d24a9039e36b95b280bb01741488671050a0bcc0e287331dbe3b6c38688111dc63af419f95fb03c6083475c405d867e0a4433881c50d721c4414282f505e60a4c39b872905ee124c10380e70c8229bc02e84af087a3a8c04684cd0c063aca103c671040e071475186b90ce21ca439b864303c60cec6ae429185ea0bcc17482f705221c3c4ef42919d46071419d82f505e607141498edf1dae1c2c76d829101163a7c79f8ec51d7a0994a6b8eb886770a0476f42919db63b8c399872905e60ba476083df0fde0a42142c2f505d208a40e28edf038a1c3c38582850676099419fcea301163a7a19dcedb05ea0bcc14987330e520ba41ef87ef1d463b8c760828105230f2c3de8e04850b0bd41748222848f2bbc155420f8af21f22106c1c505ea0bcc13d9473051a34e46b1924b0db2232c6b0881f055508261e583cf1e3d081e30982f505e60ba417b89df0c3a186c75c8ec5009a53ca0f6c679182d071638387050e520bd417487910452071425987011d3e022c0478ea31d66590476d8ebd0d520ba417a82f70e0a0bcc4ef87370e523b14320861b007641a421a8da519821bdc94441c5838a1c0476d41c58e0a0ba417a8229038a039c0f182f305ee124c4ef8eb90c3a497c7538ebd007a22cc24384831d9e411476241e385ea0bcc17482f713be086c75c41c585d20bd411487290f221cdc39982f305ee07143208643092651943f783df1db63b0477189df0f7a0f2c72e8d810d0a112472941c58e6e1ca4afd86d724b6191a0a2c4b32c81039e02294f2816310f4b3a40898b7a0f1406a88130e62147203fc3ad01862e8a021c07f07120c8404e80f70162488c16680b3041a010c044838b0e3a11f415286cf0d32089a04ec08900fe0e24190809d04ca488c05892ca813b01fc106804301120e241c580f1291602743ba8525028a3d9c07386ce828b01fc1e995570112522c0d4820d00860e241c58856813f39a43c0409d813a0224078948b00fe0f641e981a9041a010c0f183890716027c0a286cf18d231bc1238c70828b0514152847d1906322464587c5104e3d2caab4145854a11f46418c89067e322a04fd48b07b205fc1c4837f07160d3c04f80e707a60e241c5806f08fa1f14768955681cf0a9423e8f66813f1b3c107820702890276044832101e24b2c0f6948b00fe0f641e981a902fe083402181e307120dfc1c5834f0a7645c404e833b0412051403781c501f6039c1488ab108ce042c04f8eeb050a58220e2cd011a0a07146814291869e051403783a901ce36545588d9f018e1e6410c88ed115205442cf829117a21be441f40e78752039c6cc81c51b2d0cfe41390b8828b351c6a2814519ed0826104833f06320a941af8685073a344407d8370873b1e64413873f1a1a1e04734821886bf341c6e781451b990cfe1528def1bce05146874209867e0a941b8835f1bde379c1048d0e86bf0c641af43719be237a41048d1086bf1e6439f877f132a265c3bc894f043210a42bc8d0c8677083c1528dc31b825a246de4247904e40ba107cd6f1a7a35c46b9806f038b209c2bc90b8813b071404e8c79054a31820e2cc43054a311204ec2b10752071404e8c89054a31ba0e2cc8b054a31c204ec1c5013a319c1528c80838b330c77d81c4813b031c39f820f18d2209c2d3809d0ef5083e3b383190f0226545d181fb2d2e481caab42098752039a0eec24304b6424a0edd0bb0486425a0e2c1c518ba0a6c62f41c5853e0a9463a416787ee0fcc23285990a0900ce0f681dd0ec60acc970847b0066034209fc41513ce1c4425986fc81a31ebc58d4043864202240d7885900860794057c69907ca0be4112404380fe0dfc19082b3041202c4057846b0a82059c235832100fe0e2c0d7853710b2105410480b103b6010c16680af06fe022436486d5041e04fc19d83710ec60acc20883e513ce0be41db81c501a2191c346852b2d3a11c4b4f803281a306bc1f283b70c16189c2f880d106be1a1433d82471ad6348407d839c83b706bc19080f7016201fc1c48321035e488c16680af0be20cec1b8837f056611ac0b381da88d70c840d7885905fa0f920edc1db048e301432b811720be0924836420f835e0c842958541041202c403f83890a6e216420a9223059a02bc19d837106fe0acc1f289e705fa0be41db8167041e0f941db835f048e0e7414d84d2841f02bc044876300fe0dfc1c582b32b7e5734235820f07f2182c306969f17c9134e6a980fb19f10e7682f823d20c104fe0d7832101ee134c0f1807f071636ac1b8834f035e14dc6c8837f1ae20cec2be839d1abe4a8c47688a110b20c84050806f027e03ec5438d0289a70a941b8439d864221640d78414867721640d78321082a0dc42698c5f06761504648433b80fe0e2c64e837f191e1e640f18c9b0e7e06bc42c834f06421a4c4ca89970ef2253c1f2839d07720cec64f824310361f1a269c29b06e301fc1c4837118ba06bc42c8321082a0a7c63a4415876a0f921b8c859035e01fc1c4838b06420dc46a68a8700fe0e2c1c481e31bf614dc6f0837f1b860ac43a18767063234441d485410a5637546f486850d26031c4ca895d174616ac0fd96971bfd) (ReplayFast.packedGroup 6 0x15cc2be94b50806304426589df1f6e1fec254890f120e261c49185b102822cec4e082771f66194c37649db896a26e44718fb1007619b47c781c31f6a04dc7d784890bfe133421a89df00de276a4efc163171d276e7de8819297e3edc2e687fb284613740789595017254441c583891bfd23be4718fb10cda3e3c4dc81c31f6a04dc7d7848900be26bc0458f750bfe0fac7578ead11de3ef4ace86a712e227dc7db816323ee06dc0d983d30c5523be25a8eaf1d5a23ba1cdc7e1059a099c1cd48e38cda587c7c741c3a81a070c7dd95151f5e095c7568eaf0bf2276c7d88485091e017c27b94830b2e4b7c86391b50b2a3edc3d0855311c63ef438387ef0ebe4aea471c3eb0d4e12a447193710b8e1ef49248fbf0e1e3ee20e1d5151f5e095c2fc848f0e161c3438084f71f5e3efc1e58fbd00923abc756859725be16543f286d90da63edc5318e210ff6070c6e4926703e5276e5a78b271576295a4ddc2672bcd26e60478fa88c7f2d3c04c863e8f43157c3d0859a935f093c7d649a789e656222fdc5fb291d19b608c81330cda3ed24c8c97f216119b609281191f5200dc050866d2986123c2fc89912796582a4c8ceaf1d5a096c21a844f08923ee47d895ab2c163ef425a88efa726020c468466d8cda01e408c960a8cdb049408c8fa9006e04c47d7866d11de3dd24adc21b209123be2fc848f279610d402e84b51f723abc7dd88b30e025054b208fab1f7a3ecc7d8821b0ca6121430f896e8cdb1c2c7dd42138cda44ec10990e891a3494c9af95ec91974fa4a6784e928e122ce3f5943308f2564a277c4ef1c42534a453c7750ee610aa452c2ef05d605ea42bc0a90585210602584950a02468a41fc31d064a07d23f9c465003a01d23f3c79b04ce0cf23e6c4370e591f2618788d08f8f22ec10e47c58f9a1f6458d479b8faa1f9c58d46bd921a490448785c7026a1f0c2c2845f0d791e5e2aa87bb257d0b663af82d88b1708f42c5474d8126155c26f9261120e2434913888924824f0239cc7a115a51cde30f93508e5b1aa412190728e370804372898a82a30ea44f18151115223b2304c7470f2e182438f46d58ab6523a02cc5dd00b2241498e46cf890e1eecaa3966c8d6f1374571466590822042278c7990431026604c8049059a13c405e45638962158c23f465784823f0a321d5c70519189e22480be8c1b571c0bb460b84f22bf22ebc05b0cca10ba2c8c6530b1709eca24441f8ca609ec20f45899312261227fc555090e484c3dd85cd26b625da273c6a9049a2e4a271c4ff0b1113561ba80a9040d134e2c8858a89870ca43c8447d859a0124a82447b8e86133c4be44718e960da41604429994a4c046c444258aca16fa1d8c1a312b50e762d583b109ce526c19dc93b13710bde021832701da098217ac83b07160f7a15bc759290d0ad63ac832323710a463a0878081af035c9f6420d8716212c1ef418d818606346c440e3818a038a104c74f039e30f410e42078e920b0c46b8847125e26c427187170f9107c600c810883c71a9c2568928838b06b4040405d83c601740f881c5047a1c2c79c41c583e207140f1870b1fc507c60e2805d03e209541218f2683e307c402e823b284e3c020f8c1c52be201720e2c1c524da1c2c0f1805d2bf23bfa0e2c05d038a096c76d41c5838a017411d82f505e60ba415b82f70566081c34c81f103ed081e02e823b05ea0bcc17482b705ee0acc0f781f1808a3c041218ef2838b017411d82f505d207120f1c05d03c6090475e41e38ce207c40f1820700ba08ec17a82e9038a3c9a103c20704860172103c05d04760bd41748f2d038b08a40e241e383e2078c793926d1de1078e0f88e9f0ce20ba4394870d0f220bcc39987011022017417a828d056a08a49368f2f1e62078c13d84c31abe1fec4108f2b0bca356a0f8c1f12bde01720f8c1f12862017417a82f305d20bdcafa41f180ba07c411e8f3a83e3095402e41c58e6e1ca415b82b303de07c4026864081cf19dc5bf405d80ba07140738ede80bb0174238928881cf0bcc0e2805d096a0bd410382e905e60cec386820d07ca1c2c39981c510221cb424882f50452039c0f1842900ea456c1468ee30db20824148420d8676124402e8c110e720bdc0e2805d06760e7428e84cb0e160ba438682f30e66204439682f5045211c487480151dc6039c0f1820d084a34e4b048d4f1a8a169479a44258e6e1ca438584b52c820ba417a822921d2005407386470e1a1e4459d8157092201a4399873905721b345b7856d1586558c2128ea71d3e0464756420d85e61ccc0e2833b0e1a20443858f39041a3f8a073c0e729e511c617a82f3038a0a32235cd7f16a6207c414882b1d2d0e7617a82f306d70a34a4e433b86763b6a1afc03b2b550cee02e82f3038a0bd4146835f096a436459d814106d611ac1ce8e9f1d9e3af42ab8121038a3b7c19d8eca88d7122c2438ef8873b071402e835f05e60bd414684b516760e74214ce9f011e3aca1cec1571d590dae1af836b09163a7a1b5c35f00ba0bcc0e282f5051a12d459d87330e6e1adc034848f16de158417b855b02ee2ccc874801505d20adc15982b906d606a405a844f0e2208a442793f704e607bc6da81e31e523cdc7998f4106e31874459436b856e0acc1b593f72b0e1c4413886970d4207d21b5c2b5056609cc1b58ec086bf))) (q (ReplayFast.packedGroup 6 0x2e3c5604c4387e60fd48518653215531061f983f523d6194c8f84c3d87e60fd48ee865323c130be1fc83f3006200749d387550c8d302e3398bb697cb0cb40f7472985d21ca43c84b7f96fe309a5e0caed0cf22ba25cdcaed15d219ec5484b938ca616c25c7caa110522af25bfcc2310522e425b7cb7d176e20a45dd4b6387e63d8a5adcfed066a3ec20aec9f31ee2057449740ff866a03fa584ca45083628da497c08f1fa90de63af81f486af00748ad435386f20d4c1ab8af286f32b541b08b988463276450d80a31599074e19a81bf06f20aa415081d3046222aa0aec46507f20fdc012846d07ea17fc49784cd089e2c24812903d16b6199c821865317fe1a0c874808126ae057481b949f0a3a30b42d28bea96b740f401d846508da133421a870120821cb47fd4b099ee227ce00e924e93d711942368b088e9b046c3a6492f87e640623a6c481007e1d32496ca2b16aa0d8c5cc46b5897e01a42b286b492130bbc48448f3896217e424784cd0ab62d7a464c15b273918d631a8f6a91234f34449488d80a24f22425c4810aaa1734a11464f9192193c8a9433789024f42103c337040e04ac097812720ad20d624093bd23151e2e42584c28f1326e488745478ede151a36dc25720151a0e0458f8c8c13121c24c911f09ba184caa385848b6312945cd457b8f3a1d4c41a87ee841f1cfc3ca820e89cb029c53b43af864a279a1a2c38b109e0c74a934337a266081c826813520f50b963d187f4858b2c844148b1c841320dc1974207840e56444f5909e840f44cc83a418b8636274c07541878ace12fcb0940dd861a1d3c0e78683058a082446b82e5255a0372076c3b7076a2cea075c7430f01037e26780e3125a1392065c73f104e1dfa04ec3290196215404e84151c11027606f818b10aa130c065809d18820ca42d88d8d062e53bc3478e6d1ce60f8c1f2838107120edc6648e291c3a349415888f314ae233a06fc18b0a1e0ca406588551bae363420a82971c11033618680a30e960dd419b40cb82fe0274620818b10aa130c3388a070d1e53bc6c68e731cda0c5c0ff80cb01be08244488e1d116e4ea40e381cb290a0e246eb40cb813a31040c580a11992028c70e92a707120a946eb409d819606a46928cc90a86399c298853d01da3994730809d075e387449a89f30689032e2a18e67040e38740218cc90196033469285c31cca169c0c3853d01d6398443685770b2e46ca103c8550c1216c46c6830b040e150c73383290a7a0f842988e61069e39943a8857b058518262d88d8d0616150c73383b5076e0ecc7048d251c5207f429e853116c6398473283af0eda543a103c53d040e0c2c6c685b18316143e42a8a06840f062c10394ef1cd9081e730818b040e21542614207840e1a7c6c642078142073c3a883290a6203dc2a1878b1cca032c73389ef1a4a0d3c1d782c1108e24f20c6c0c51b11062e3ac8e1d0eae39843a98e770f0a16c40c58e55031a0dd4664418b8eb238742d88c41061a1d5c73080a70f0a1e1c15787551cda1d4c73b818b06d24e0c46788d7108e4a2c497850f0a52399c2ba882b040d16c63ab8e610eb238742d88d250ea639dc2a18e670aea14c4732873d16c64b540548cc88b631e143c485b11caa0edc0d483e48b631d5c73085b10ea639dc3ac8e1d0e7a0c241b48857199116c62988e650a86399c3ac8e1d0af7235c4978345199106363c38b5b1c121d6470e82af0eaa39b473b874909ba0ca462080a7061a0b0c46788d7108e4a2c956892f031a34941db850f0a52399c2ba83e52b1202e47ce450f98821d2426e8bbd178239942a4876d099e03144ac850f187e172c30484a30aaa16c42bd92a0831b4a2c3ac8e1d061a1e1c157872514ae06347398e670a5239943b688db00fe10640fd866a8317263470e8b6303161b6c73085350a46399c73285a7111a4e7c0518cc8911b0d9c66446db931a387418687510852362444692fd10de4e0c1b283511cee375c714875310d228a46c686db039e39b25b1c0c3018e31042988e6496b7263470e876f076a0ca4261822b0e521c943ab87551cc22d6c6c6820507ca0c14112935f02fe03040e3842918812d6e7368e611cee0ed470e8217039e2d6c7f1952707ca11f4ac48cc90afa02a48af4b5b8cee4e8c7394b57818a1a6a595c84d22890b8e171821c964f0314214431f871e0c7a580c1ff0cfa0872577c55b0b311c5618d8821018a52c444588952516268428687150efd04eea50813b114223b2571c41b20352b4e9648432951f1db4173893b24c52a1e893866d20cd04f609d866d0279054607d815094ef0c34a564a6f815202944f0495392a619b4537907694e71d3c0e7936894df04448324a578ed6295a2b5c56b0efd295e100807e8cab540c32a4a47912a502a34dc7450d35290e0619438945b0c741c483de942703a402149eb825204bc82945878ba6161a4efc449091a4f2a4edc48f253d1cde0208736937309e414091e08e131c248e19099047a423a4d7c03f0e591c268e1870891df123c58048e38a9227ac2a7457388de505a0e1c8e31f620fac3368f8f1372070c7da848900be15cc7df870d0e1e1c1c7dd8fb91f7a26bc00086a7011655ac7d98f7512e2504c4fb8fb68ae723bc7dd84910e161c04b058fbd1f72238c7d8803b0cda3e3c4dc81c31f6a122425a89db0af2) (q (ReplayFast.packedGroup 6 0xbd61e983d70fe6037c0ae83f907e600741fb802f15da2b8450d8821104e2bdc579877126fa1e7417a9471255e1fb4064875d017921a616787f301be05741f98c8510d207141da96212a4e0c74a4b8c8915da2b844108c990df62bda64cc821104e2bdc1048af2990b08ac62c8c850e0a4dfa642c2cf0fe608ac06f83f3190a2f0656487050f112d8e0618428859f0b3c06f89ff88ca0074335d24d04e50b3e23a802f07120e041c6810d07a608ac0ae847507e600740178705249e564c4ff84752b2605741f9801d005e17b40d78815016a03245268a4910362942115c15d08ea00bc33589f304562d8c167838907020e3408685ff08ea564c1f9801d005e27fe55189ff01912a8e5268a49104e28f2167c0df07e640544f981dd02ba19ac4f9822b01be0fcc80a8b6300ba11d41fc83f7005e286c5e08383021a0b3c7a390a7230a51c40909200859f2bb41fc83f519362a8c1678c9899370fe41f98ae91736314c8f382da97832bb423a83f32b262bcc40d87bb15ee480462a8bc099332a443408ae496c72d8c1f98c95811e3f1a5b1c9f316c5324e2dc8a3099230fcc6438c8f819217d44a94c87803a00bc05a8537017908ae194822b0cd6321c1f984c30eae119423a859b13e600bc1c0810d003a263405e80c9149a037c0ae90150f76403a643c4c30eaa26344f980df07e600c400e81f7190e32268df9624990f26342618755006200740fb8ae501be0fccb314c5587f20fd462a466b87e6404c06f8c892a4e0ca44f98c8707f20fd462c866b07e609cc6428b9a99130094236925508ca0fcc00e8f7f011649347b14c8787f20fd45518c570e2132168f7968f049e32fc8ea464f95822eec60d92f316990b3e1fc83f3006200741f38641059e07ba064c64f01913206589829715c131fe63f8c81181e206c6044c819042209c61c4c7f986230d440e8c02838b009423681c498fb0ed496b4c798186033263ac75d0a091bde1fc83f50dee44a2639c0fb22f9072eaf181c903962d02638cc6f187220946044c6f9056207c6074c6d877e4b3a633c82b105a30c2621cc43186220b46044c65956220949c08ac485230c6c1484c6388362e12630cc35103e30c2197c3c5065d317e0ae8c431052207c8798c34937305745cc8b951036209c5ce90f317111e263c489b904f643ea62dc3cb079e467a06fc70b01bd313e4138b88988720a44158c02923b281441489e881bf037c1f9901290d30094b0243658f5e50fc3f342a387864b0206fc3f907ea19c415180df06ca1b646218869123a1a0433f8bb315462a92621c3f907ea308c576866715461bdc55e8297163924761b286d30db20174151867108ee11941fc8031003a00ac23683f510d21a0462787710f3a30943cd891d03ee310c62ac6f50ccd310e23283f3003a310c5744c4f80ba057462a88231042314462d8c4e868b0c94018801d068a07dca944c5b87f20fd43b9866b0f363166176926498ab0fe41fa8c2d15462b12628c3f907ea2e445518aa090d31b4c02e815d07f20fd460987730cce19ac37a879b05da0be460f83df10462e321b2c0df054619c41fc83f510d20d940ae8c23184e1a144138bb3189f132c5ff486981be0a8c338815d10d2308c5bf8c271572206c4138325185a2ffc2ff89e690d30fe41fa88690ccd31061fc83f518262a8c55a486987f20fd455186f5157a2b0440d8ac481bf19c41fc83f501be0d96380866681bf19c44c6876f00ba0a8c1f98031003a2d1406f86d90da621a43a9879b03e62ba455c878b03920d945c840df8ce226341518b4502ba309c3a58c41185a20745ff85430a6a14a45008bd301be2faa620c2a3184e19c46208b9109860ee439187010cc931064c68b450e960574184882b06d22ffc2a1853514022f4c43788d7255a0f3c0c6852917d50d5e3b8879d16350a8e1ab82a30ce2313c19e8869188231141538c52988b2e543398b8c98830d5c62782a30ce20cf44348c5318a200c400e81f70c9a0e2c62b8c451881313e1ab815d0db2313c3bb8c55099607b2238c30908e1315eb108605084d313e62882670db20a8c1ab867102ba1c0462083cb18ae499c6274c5798ae499c5cc4c57899605743df8c5918ae300a62cc4cb08ea11941f985390b26403a62bcb95103a181461a4c558ce62fec4138c1a98a72bb43398ae4981711dc23683af064a105437e41ed981607b45d74c0b8cea302a628c671044e0a8a627cb8d0cea2df2626c3f307ea469c32991ac81bf0c3406f42a386ae19c4018801d05461b6462686770cf619f460b8baf131a14e40fa8677179e19f45d78c1b08ea11941f984cb17f6164c10d8575239931363388ab50cea19cc5528abd0a72263454c8aa9158211d423283f3003a00bc29f85450b262ac405b89d50aea029c8a942a386ae017433883f30062007419e81f3189a0a8c55a8673157a1dbc4c6822b0f362a6419481d115420d961b291c6854719c433b867b182e08ac19482a317193136572867715210d5e326867102ba1b5c3698357185e2e6c1528ac1157a209c33c8ab109962a9206fc0a701bd312633d867d176d0d5e3808356988701d4650909d04a2422261ecbb71776206c5e14357865a1b4c36b864d02ba2f046228c4106ae310c1208c3c988f0b145814c45803a095c9118c4297832f045798aed15ae209c2658ae0971f) (ReplayFast.packedGroup 6 0xfcc647411381be32cc17a822b02ba11941f9801d02261fdc1c782cd199e01d4644882315a9044e159875f06ae00bc23a810d08ca0fcc00e8c5b173a2d544108b890b1e02dc089838f059a2b5403a8c8882272e24232925f07e6044c434916f20ee0454832486987e606ac4348a6882270fcc8be909d01f6044c53481ab233d316e159875f06ae00bc23a810d07e600744118c6716f2163c05b8ccf18e6316c5464ccf85661d7c1ab846507e600741c782cd00ea322457b43cd803a00bc1e68ccd817a13dc4af4ccb8ee21e7402e8b1a92bf007401780bd0eba08ac06f815d0fda321c3ce8c6712be2e221e6c2f50456037c1f983f706822cb4187874502561fdc1a7938d132e4bf442b8c75170104ae0ae822b05ea017423283f3003a0f345ce88211712163c5c080a90e2645342fa91350256493482a43cd8f3a1dc423a846507f20fcc1fb802f28e22c6c3ae8b810b2a02a490d914d02120d6c5f48b54868305741fc83f307ee208c1a0875d0a0a163c63387710f3a017454b434185ea11941f9801d079a0d0465e8cc5249a082a662c2f508ea00bc65f810d19874abc518434185ea11941f9801d1952037c1f991550fee0bd423a8465003a00bc0868341070e452403a820b20aa4abc127937d15ed32fe1f98465003a32a21e6c2f502ba11d423283f30b2a32fc661914d079a0d9c1aa913516a22ca42f18a30998711d41f9802f197a486c0848be9198631cc59480a916b931ce1aa8c72998729840548a70997f0fe41fb8713197a1dc45e04cbd97be02a45a8471387f20fcc1fb8f110e25077617a822b02ba0fe41f9801d07ee00bc5ca8ca703ba163c5eb8cb1169202f41b380a91e223c3c65f4cb182ba0bd41158b95194e163c5eb80df08ea0fe41f983f7005e0acc659810d16e20d546588cbd140a02947888cbfa8e2453265ec75f056611941fc83f307ee0c8497d91b928e2519478d8f1102323bda658c01d005e32c405b4cb38ebe1e8c1c287ee9963329c23a83f3005e04345b88355193245f407d8a8518b706ac62d4c9988ca0fcc00e8c9883bb057417a822b172a329c06f846507e600741fb87f703ba1d742828c8719330e3c16680751931077606f87f705ea11941f9801d202a32bc3d18cab071e01d40ee8aec9957007401780bd195532be5eb80df0fee0bd41f98031003a00bc3f68a530ebe305c5a480bd015232ac1c381f715da32b60e8914099570fcc23a8465003a00bc0868ca9a49a0322653c47508ca0fcc00e802f18ce300c3b8879d00ba2c6c3ae875f0b2a02f45eb8b490aee32860549152993b0fe41f9930e993717c462144d987f20fcc26c4be5806200745f281f6993332245764c6798ce303c4118c0298cf20b44128c3497830174a38495f90422e72312cb8d038e0fe4018801d07ea2cb40fa945f10e623545c8895f0ce6181c3124b0987e60fd48ff87bb23f528be20d852917cd25e634f822692a70f0c37d92c08af743cc54442c58ec61922149c8231872319c604802508da15ec16283c30df60814879808105250b160ae82a1058920e6012846d0102495437d90f28af70aa456044d98eaa1a5432042f58456037c0ae8a2b05ea15ec52484d9105620945268a510ea61e743f644d98af6292417a80df02ba0fcc1fa8a3d09b2288c4c6853f0a5228bc41c8a4d202a1a3c3dd8b0923f520e626c8a230af6292451e8543005e007429a80b7056e0ad4232946501be0fcc1c78c851435136651e857b14920bd41158a2b01be11dc23283f3003a0fdc236802f05760c244a989cd016a2f0452687f70ea60d3c28287ed107228cc59787a314a21d44053886f0722289c8aa91532246233c11d84870aae1de42c184d9128a1aa44bc4bc1857615ec52482f5045628ac06f815d07f20fcc1fb87b1103e331c5288395202a4a643dd875722a6029c51949538af6150c524457b845628ac0ae882910462934528938106a30a8450f418f831e474217ac22b1456057423a83f907e60fdc012846d005e254c2bd8a49105a208c51e8a510ee24e0490d879d00ba021c50f8109142251c458d8be90ebe289c511835105e915ee1158a2b12a6037c0ae83f907ee1dbc2f88a3d104a294402e94710af5254e0ae847508ca1664526859b105214d4524486981f6070c832416788ea1d5c0b347139e1e51c21bcc535016d0bd603d9100859f00c400e875b06f109861c59246845727cc13082cf01be0fcc80a815d08ea007401783e305ea1054193831d04560e041c6810d016a254c5268a491546206c3dd8a510df654442ef871c84570b3c17a8415063a0c9c19282f10dee037c115826107c601740ae83f30062007464c946f15da1c4c579882710362b8457b962d09964d24351471387f20fcc00e83f7005e1c4a17ac02508da495417a4713a8e2286c05a820a85eb0b3c06f822b12120f8c01782f5070233b40178475021a0fcc382878914ba2bfc50f81830e250bd61f98c991781098616789f3004a0ca420a846d24aa08ac34f868f0d2a037c1f99015006200741f18261084e07743c4929715910b3e232801d249a0bd406f82cf04e600c41158695003a1a7c94b42f584560b3c34e87f308ca0fcc2368f6301163dfc0e284cc859f037c1f9805d08ea00bc16787f310d2326450d82f5035a07140848f630bf2403c090960a99330fcc642c1dd2029)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ac1498341079a0d0c80a813918721eec8a98535197904e606f811302ba0d041aa84d907e60bd414983cd025611d4017881f169a306c184836706f228240cb80a3226a1e3446b88a1197e03e408481572c6204e21bcc11302ba082c1a0822b0a860d0a1aac2f502260d0414983cd025608ac06f815d07e62e6459690150f76454c05180a913d214f45c0434398e22e745cc881d17110d061a081130ede0fe41fb8bc102261d4c14982f501be11d423283f3003a00bc3f787a3021a49341a1866d213a046c8324343a29a448c08f90548683044c3a9829305ea037c23b846507e6007423687f70fda2cbc65442938256044c00e802f0a1104ae08982f50456037c0ae847508ca0fcc00e802f025632cc08682930fee0e3c03a80c9199e0b34644834115aa20945704341803a00bc2a18378852704ac089875905661dbc23a846507f200741fb802f28e20adc14c80b70a861652095c1130416057423a846505260d04637835502550d060ae820b0526044c4c6868f0d3a0fcc1fa8c391776309c4128c090a524a4c5f9412b81be0fcc0ae820b0526405423b847502261dbc159875916361ebc17a836f18de2ff41a1812a8527044c3b782b30eb22c6c105822b01be057423b847508ca0fcc2368b9d173220745c4812b0a6a4054597859b0f7a2ff2105c11305ea08ac06f815d08ea11941fc83f307ee00bc1fa829304162e641a08759131a4a640868b5502562e242cc85791612460c07d869d0d1e29a45be8b910112318a1a0c113003a00bc1a08509a96602f21a0c22b0526082c5968b9902260bd406f815d07f20fcc1fb83cd198e0e5494c8757170215f4650429382261d4c665420b8226037c23a846507e60074017820b052614f42cd80bd06820bd400e820b005e044c149853d017a119423a859b07e62d345ed80a922a615dc604831f197d0a4e14981130416007401780b5079a037c1f98341868240521e6c47508ca16641aac5350b350d060ae87bb07e633141e791a885270bd4105801d005e02d4115846507e628245a6819701460d9c8a69135072a28c49578a1d197d082e08982f501be057423a846507f20fcc00e83f7005e0fd43ac898d2532043409585990d1e1a7414989f3019202dc291820b17e62eec9498c2685270bd423a84650b32044c06f815d07e60fd429e853104162fcc5ed8bbb1812309c20d857723f5082e4158b0917c62eac20d8bfe83bb0ad4a3282b68257044c17a8465003a00bc2a18535016e0ad415b946510d1044e17a822b01be057423a83f3005e082c086812b03ba044c5b8839f06aa0a4c6218c31202a27cc3dd88690142066c09d80fb150a43cc37d82a1188d0a4e0ee82f50416044c5b88355025600bc23a810d02ba0fcc653862524362a1407d8f1906ae1c4c3af8a5282270774095829302260d04159875f06ad0a4e0ee815d10520a4a0eec12b005e0bd423a820b021a077411580df02ba0fe41f983f5172a2d543b382b1079a2e64496901518aa1cfc3d987bb104e2dfc5c48c7314d226e41e280890b721b7c37d8b851026311c39182010c822e346228607131647f490289650a1225f21e6c22b172a04ac0ee805d06ae1d6c3af8b8d079a1a043398c50822700740178113199904ae01782f508ea082c086822b02ba0fcc5f48b95173a206c5cc89f3189e04ac4af80c8825708ac5f48c4f165a2e540ae8b9d10362e645ee801d005e163c05e812a989f05741158be913e62e545ce881b1732044c62d4be982ba08ac5ee81e917d217c4627895f0681313e01782f508ea082c08683f313e6044c0644be982ba07a41158bdd005e0bd423a820b021a037c23283f3003a2dc41aa805d0c4a1c4c529838f193231b2529c3f307ee32ac3ae8c870a091c4e17a83f907e600741fb802f1962163ca388b49017a2f5c0548f108c4b0bd406f83f3003a00bc3fb8cb10b1e2d2405e8bd701524532105c2f50456037c0ae83f3003a00bc1058bdd0c4a07a43d18cb3221a02f41a08bd7169202a41b38caf0e264532312c15d0456082c5ee82f501be0fcc00e802f172a2e7440d8b990f4632cc8868b2d017a2e043a2812b01521fdc529834f070e18945c68cad15a92f766338bdc841708ac0ae83f907ee4a645188be90416310c5ca8c4f1731082e17a80df08ea11941f9801d005e32cc3ae80bd0b2a1fdc1c3807501924abc1054c6d80ea03225f4c31f18d90776115815d03ba2fa45ca8b991036209c5ce8b89063e31b417a822b17d205740ee8b99172a209c5c4881b173a0c7c06f83f3202a1eec3d987bd18e629a438289b898e72d5423a846507e603ec10c918311da166c450813d0302318629b89e897d3119400e924d05ea05740ee8c4303d20c7c64882f502ba077462181e9063e08ac06f886909c22fa41cb82cd04e12fa617a815d03ba310c0f4831f17d21c148794be987e62fa44148b7118e62a125f4c3f316ea31cc54444e187f20fdc5f482d125310c7e23a802f021a324c08441e998c220a44118c3883bb19c417a80df02ba11d41f9802f03ba0f34159875f196604341ab811303d2319c4f98c8e83d30acc3af83570456037c0ae8465003a2e744108b8918b601d418f838f15421fdc16e83190ade163c0e381e917022e34075874309c1316e115815d05661d7c1ab8b9d10422e2401782f508ea037c659810d10d3) (q (ReplayFast.packedGroup 6 0xc540d280eb171e0a74623432d8d1a3152188c1ff03fa2dfc37b8c4681d705741fc83f510e62dfc075820112a6311a075cc3102ba2dbc1fc83f510e62dfc33c80eb065a0c445ed432d8cf21d0c3c0899525f24a2c2958bf30836196446d86df0af503ae618815d16de0fe41fa887316fe19e43b38a0906222f6c07589a10a9a0fd42da808914622a245218b7486231a641fc83f307ee1d8493a92990c8e1b5c5ba81c703ca0d4c3da8b4c834b054c0ae84cb1885054e17080e11836037c0a98c090a7e2eec1fe853517b5054e0708c39030a309c60d80df07f20fdc188869f0d3a2b045dd83fd17b614f43ab8a09253206940a98b748623038461c8185184e1dac4c68b4d055e0c240ee8bbb0a722f6c0738a070a5a15143918bf314122a2c06281a5164236241d082012455039e5a68c1b0062007456081f501cd07764c68c1b01be00c400e843507fa2f6c3ab8a0703ea193a0c2c68f18a9054e0ff876b073e0ac429e8a090626148c5f980c524560392070c15d1056038451e818501c2054c06f853505c214fc37b83550a520f0c37d962d21e6205439187930f52167c2a18a0703ba09f41d1832d15522f4c4f88bc706222d72196c3fd156a304c4fe8be716d20c4618881ff018a106c1588a8e83bb2a945d08baf13da2e945ac8bb3062207fc3a480c50eda133c158839f1e150616070815301be06141a08535065a077429f82e106a9077606f8529192643cc0ee87930a7e0b8436f836f154a2e845d78ba516b21bd43a484cf0562328c5d9436f86de0ff458b829d15690dbe585829d15510cb606f832d0a7e0d540ee8723140d0d565e18c1f07fa2f7a1a0c15d1056037c1fc83f518e22c4c04483a117c61db41a0832d0fe21a7c499887317f62cf43ab8bff055e0c245e5820107fa2eac2a289f9018a506a0c2c0e102a605744158185162629e41aa8341853a2ac2170c2e106810d561d0815d1056037c1fc83f5065a1fc434f893310e62fec59e875717fe0abc1848bcb0ed608041fe8bab0a8a27e49c180c324590d061968695185d061607081530a7e17fc0c242e18dae13620c2c197030a0094236808701be0cb429a827d031e2c5c1fe8b0a84fb29f41fe8a70832f00942368087160e063c536418585420aa454a415382ba20a4524413982721bd437d8b7f0402311a09cc1fb02ba0fe41fa866f16fe08040ff8c4705462e3a089c83902e903860ae882b10520f1c00e802f06de044c05081390682310c0f4831f02a602d450280b709c20c4c0cb8b7105620e7c0708a85078a317c28f85b91cd61bec5f78b7f1d12311c062820125c9038606184f111d6223c070415382ba20ac09c8341188607a418f83c701420dbc414822b150a06141aa83a3016614945a482e117de0abc18494ad16e21db406388cf0f5228c45d188a32c5a167c0a9827d188d0d560c280a106de007401780bd17ae13842be8b71073e03ec09d4341868214f42a1854506aa2eaa1a0c0a102ba0fe400e83f7005e4af405b85350a72148c63889f911c62f8c94c868f0626065c558876d018a2d945ff81ff01c20ac41cf922a82730074017813906822634a594341827202841b7815d10520f1c1fc83f7188607a462a8b7f0ed613f429b851f253228145f78b710626065c06282b1073e03844458779174613c41008a85188e1bec62f42e181420dbc00e802f169202d418494ad119e1de42788a8504570f140d58bac83bb0f1459f413982ba20a41e3847508ca0074017859b017a02dc4c68c4303d22f5c18f8c550afa2dfc232801d07ea150429580f116de2fbc20d924d05c1044e09c81130456077217ac4cb16dd08ae0ae8c43105208ac149851f169214dc5f78a05032e033606280cc83bb057462181e9105211d4232859b17ae15f44f99057011620e4866411382720bd41a0867103ba0f34089836f02ba1a3c34f869506f21eec3dc857d166a2f4c5548bcf061252b430381cf2a6623521bcc465003a493482b435581be2f2c34a83fd17f50d0609c81dd0226037c1fa83410a7e0d549718fa086831ca40ee83cd02260dbc0ae882b078e3bd48a7915f06f20e5217ac13903ba0f34089836f02ba20ac1e380df07ea0bd4394834122ae453c8af8395086e0d5429f83798ede037c0ae83f907ee31c494c875517f6186c30f91610fce450a1aac36f02ba20ac5d58b311742150c18494ad0a5227b446b8ba5032e4ab40c6434181be0fd477a857d02422f7c29f831f1742449421b912a85eb04e408983f505ea3bd42be812117be1a3c34e831f0a522f4c5d0912508362f1a17ac3cd1f3907761e6876f02ba11dc232846d05661d644c682b5056e2c6c59781dd1f3a1dbc3dd8121225a1a543f341dd88ca077415b876f0566263433882b502ba415c3dd90590c6a1f9a09cc47708ca11b409c82b305ea1dbc1e681130eb20adc0ee8b1b165e19b41a08ef51ecd0d0623281dd08ee11b415b876f05661d6458d8b2f0bfe080a17ac15d10520f1c06f8c4304560a4c5eb80a5123a0bd43b18c1707fa15045b742f5864207a41e383f907ee4a6497d91b9072e077c1548b8e85270fcc1fb87650a0908ae64d815c827305744158139022604ac2a1820b967a02a45e5413990520f1c6218b49014602a448e853717ad04ae5378b35014627c2089c53502cd037e0ae83f301be08ac17a81130416) (ReplayFast.packedGroup 6 0x28c043403381c205743fc815318fe00cc40d8b9501ce2d2403f819382fe06b40d78a85140a31e45244087a60652b203fc15d10361e5403f83b316921d2c2328031003a00bc1f183e5069e0e04192832715da01d45248abd03de281405a81930392028c423912f209e26c4096825b0f9501fe0ae881b16921e543b4847507f20094236802f07ea2dc41d58a49021a01fc55e832510e6302c20a83e518462c741db86e5150a021c07d917b04f2437203fc90906ba1d2c157830b06822c740fe807f07ca0edc542821901f623ac7d488e711ba060442b80c7140a2f5c2928bee80ff0abc1758327140a028ca5688cf00fe0be45d1434186160d7415783b50dee1054611832703fe281405194ad119e1de45d1821905f303145428bef03d316dc0bb4193860e0c9416081c91579039e0a980e102ba00cc40d8b950ff231fc18e80e7082a05440ae881b16e22c7423a8465003a00bc524810d07c60e245768075045a01bc2f88c0482a30c741d9837f07c1039e0ae881b08ea00bc0bf81ad035e2a140848a051492030c0738b7107660dfc32240e78f2a0d8c10c80fb02a223b42d588a117de04f42be851f17ad00ce0ae81530ff231fc26581e917b603845cc80e7063a05740a987f900ba31fc06f8c3d07fa306c3b181dd032629343b18bdb063a00740158025005e282405b80a5254e4b2c1bf8eab006507a63fc805d01c22e64073876503ba293418e847708ea119400e83df145a0dfc57980750f5e01bc7508b1a83bb11dc23a82fd076603420c6c37f07bd039e0a98c3101c22e640ae87f918fe0fe41fa8b4d061e1d140ee832510e6309c07386710d321a8460d8c3d196e26544cb92f925fa1c6c59083b52c42064c1a78a090586028c52640e782a630c40ae87f907f20fd40ee8873184e31fc0738bdb0a6630f433c80e117320c945a68745061e0abc0c681fb045107760738bdb02a605743fc8c7f07ea2b040ee8533187a147c5f992ff03d2309a0eecac101ce2f6c0a9815d0ff231fc0ee853315821a8c0f4c6f703d1077633880e717b6054c6188b4d0e8a0c3c157815d0ff231fc3468697184e30f40ff818d8ed214dc28f878114122fcc4ca80c508364be45d187fd0cb1039e0a98b4d02ba1fe463f8341184e039c0c68ac105f21a5c0ee42f9958230c418787450ce21e044cb92fd18361a8c0e78541194a28220c6c15d02a61fe406f86990d42306c1fe8c3c81cf0d045a680e1173205740a987f918fe039c17c834281cf0d046138b4d02a630c41f98ac101ce19ec0c681c703920f9c36b8af2831b2d3418787450f02265c97e818d28790d0e0708b9902ba054c3fc805d18fe11dc23a83f7064a08940e38343027e0f941f182fd07660d921a1c17f035a06bc5448b6314110be617682f90bfe0f921a0c3f907ea21cc37b8ac103d30a7c59041dd987a054c61887450d26265c97e899d116e0c3c232801d1602071c0e48af30dae0634161834f034b493413a418d815229320a9c7f902ba11d4232801d08da00bc0a9818d0a8a14fc34e8539141214b4604898d17b6164c5f985bf169a02ec2d280c5014e0c344ac915d127a174cae1418d85c2054c60d87f901be11d423683f517760ff40ee8bdb06821a3c2918c09184e2fcc2df85a5083640720a9c2e100ba054c3fc815d103a06345fd85350686150c1708b410a7e2ebc29a8bcf003a00bc1fa89fd0176029c0d2868f182628bc7cd41a58a6a2f3c4fe80a7175e0fcc1fa92e6831b1e540ae881d0ed2037c23a8465003a00bc3a3818d0a8a14fc34e853913f214b44c68bcb0b262f8c59e80bb099e029c0d2915f1dea28f20c6c15d103a054c3fc876908ea11b41fa818d03d20d045e5853d0eae148c4fc84c30a1e2f8c2df868f156203145ff8317083607fca1b8ec9203a25a43ff88e4868301740a987f90a6a0d0c2a18535166a0d040e381cf12f22aa21a0c5350a522f1c00e802f01760b841fc83f506822aa434f887317a619d420d9159025628ca1a0cb35006200741fa821703ea3f74979841b0d1e2f4a0f4cbab0a6a2e820c6c79502ba207402e815306521fe43b480df09ba0ff45d581e90ce21a3c34f8bb3154a0d0c598818d0a522e920c6c1cf0616057440e80df07fa2eac3a38795099e0d04423818d058227b41a7951a86871dbc23b8475003a00bc2a1875916361ebc1bf80b7056d0d06303876912d21c7c38d82af05622c1c5988b5906fe549a0f4c0df07fa13743a382e100ba1dbc0ae83f3003a00bc2a1898d0a5227b459880bb174a0abc05384cf034a0634498871f187e186430b87bf16963f8c3f39150831b211c44a84e5031a0d3c0bf83e2834b0abc30f861527ce32920a9c7f901c2037c0ae83430a6a2e04075c2e10a7e2e341fe8b7c81c3037c0ae83c701c21fe440f834303d214fc29a82e117762f6c1fe8c1a81c3038461c815d02a6310c1e38c31062a03ac60d82f51862037c0ae867f07fa2f6c65b899513424be494581a521e62a2498d8b750682147c5f943418ece031ca1c829d82ba0fe41fa81fb0cde2dfc100841b188e498c2cf949e834b1b7c37d86f5188e2dfc100898a81d70a740ae83c702a6038461c832d16fe310c6188315034a03ac5c7831116de0f0c37d962d102a43cc3d4859f0b6a2a245ba8bf307460ac420d80c7151d0a760ae83c702a6038461c8c431862))) (q (ReplayFast.packedGroup 6 0x31c51884cb16de11d401789e9107203f4534810f0272062496340fd82ba00cc0708b9d07ea26e41e288a502f61bd438282ff16fe08a497f8b8e818f03840ae8b95104e2e240668b2d061e1d2c1578033173a167c2da85b9170a29a4063811316aa1e641ae80fd13d204e45b7815312b2053a0a9c0e1172a0c3c49a92fd10de053e2998b80827303845ca82af061e044c5aa80c70ece057409c893d127650e44cf8311271a19c433c8c50827303845ca80c70ece00cc5ce80df24c6106c21b8b912c1e1bd414e4113818e03845ca876702ba00cc5ce83f907ee1ea494c931b2c5a1b7c37a8c4716fe0eb410088df05ce2e7c49d939512b22e343b08b8081fb03840198b9d02ba2e544138b890b6a2e142dc8a69018e167c0668b2d061e1d9c1578537170225644ae8935127a19c423d943918aa19445bf40cd806603845ce877102ba0fe41fb82b3019a2e544138b89145603f458d92990f262d54496814f170a044c2cf85b914d204e410c80c7030223ac4f489370a6e25645c0411381c200cc5ce807f019a2e540ae882717120c7c0a9811314d1054e1fb83f9006603845ce80fd253203345ca8a2b0282060c09c414f87ee0fe401980e1173a03f494c80cd172a05744138b8914560fd4044852b14d204e40c089e881fb03840668b9502ba209c5c480df0eca1d8c5c08b8d07fa0bd2066c0e1131a1a745be80e1145601fc06f847508ca0b840738b8d13d20ff45c08535171216642bc81991f9501fe01980e108ea11941fa817f00fe03345ce85ff171206145c880e7145606d42cc8579011203745c2898d0d3a2b8c5be40e785c22e3406f853d17020ff42a28b7c81bb2cb41708b8d01be007401789e901ba2e0405d857507fa029c5be869d0a5a457c5c2861f164d03761708b8d07e60fdc3ab85390a0a281c5be80a101ba2a82066c5ff00fe00cc23a83f708da0fd406682fb05e60ee41db83b303ba0f4c6078b79151a17143ac851d16a22fdc1ae9650819b017403f832907be04f400e802f01ce28b428489f300fe059c017838105c204f41a780df0062007401280cd0d72099c07e814f144600a45138a330e961e642ba83fd0f9606444d6854511ce13944e6414f847611942368579099a0fd42a2869d0256457c8ab90572286452c24281bf24f103f60b3802f08ea043417087770066038406f815d07ea20c45fd8a3d16ca2f2c4df820b1dea0ffc8939157229603f495487011f490336170832902fe11941fc8031003a11b41fa827103ea1a7c4398a070e221c8c1148205084e0b7c266859f0a8a14b40a78b3d147a27e40668be2829f053c2bc812b1f39053e4e68a23146628dc053939e827b11d4232859881cf00cc03f82e1067a1fcc07383290ede11dc23a8031003a00bc1fa8399131a1d643f8868f0d3a2c6c0f987af23721c2417b80b715c2286c5748ad70a4615e45718adc81cf1fcc017818d17ca1c2457b8cc301cd021e0438a1b06c62b42043c37706c2289a03fc15d010e209c01980e100fe2e745c4813d0bd228c209ec15d010e209c070807f171200cc5ce876702fe0fd45aa82b1027a26e404481ab0df61bd45c289e9188e2dfc062831b074e0804325413d80fe021c0bf8139805e11d408780e114d22d543cc815d104e2e24515892d043203ec47588ed114204f42be8b8118c20ea4158803301c22e740ae81391b6101fe0ae8087104e01fc0a78a3d0ece00cc1f981ad035e28445288a27139a054c0e4831b0dbe1bd450f8a450402290c4b4829b053e4e5450d8a1514821a6436b81e183c20f9a0a7c03308ea00bc51e81ad0212039c528407f82ba021c413803308ea00bc0a7818d00fe31fc59e837503fa0424073407f876611d401781ad02124b6c0d7818d035a0be40bf81c9151a2bdc50683770636030c03f418d87660c740c6407f941a01fc5a842f9805e11d408483b305f20d343d48af705362c9217cc3b325b5053e0ae8087104e00cc0a78b6516f206b40d783b914ca279418d81c915fe054c37a8b6d05362b445168b29055e0dd40518a57119e29da0e4c6fb02a717b4a88414f805e11d4086815306c60ac4043876702fe00cc0ae8025039231fc0d681af151a28341d480fb09e20c6c06188ed11d2217c45481fb029e01ec63e8b2483930d8c0ae8087104e009423683b9145a17fc59e81fd010207248de8b1283fb0c3c0bf83f5035202244fc8b5717c50726232801d249a29e407d807b2c16411a0c9c0fb00f6411c33690c282a70d8c158815d010e209c3b3817f006600940a98ae115ee06b40d783b914b227641d480fb09e20c6c06188eb11da237445481fb029e4b5c03d8ac882a700bc23a810d02ba00cc0a9829b18fe2c940e28a39054a2b120a9c465003a4934037829b02ba021c41382a50326054c07d8f5883272c4c4a98ab082a706b40e291bd14b9021e01980e1172a30d41dc8087145a2bb409dc02505362c7437d8339293d021e5a4808706ea2922043c0e1172a2d240c980870276281453b80a3149104ee60180e1172a00cc61a817f08ea119400e802f03522a140848a490b3249342bc80e716e20ea407d8a87014204ea073c3b9259d021e0708b95006630d41dc8475005e233c3bc8087140a06a45428109149213c49678b70810f00cc61a83f5010e030c0628a8501122fba043c8d7255a2d2418689c680ff) (q (ReplayFast.packedGroup 6 0x19cc2d4920c875b0ddc03f870d037621541ff83d50e0e4b041d643ff87f20fcc39e873f0e8e190460b439780fe20640f283a9184630d46018b1d0bb210341cb43ad80fe06ec42283f907ea21cc0bf8855079a0eb21f0c3f307ea3d3c7a98f4d1e8a00047a443cd875628342d289f887570ed403f8819075626544cf896712ae0f345ff8c0f16261e541cb43cd80fe20642d285db0af229421dacc350b4a300a1d6c01d249e0eb20f2ca01141a27e40f28a04875b11b4012925508ea01fc0dd88450a0e16fc42a832502fe20641bb83f907ea21cc02e84650b320eb41d48a01141a07944fc43a9818a0ea41d543ad980629242bc90b287570c6c3bf43a9932a267c4b3928b12ae14342ec871717fe303c1cb8b12874f0c6c1898b9487471d2c39f8b4886e70dfc3ca807f103216945c48bff13f20e9418980e51116259c1cb938516261b7c1bc41ed83da31045d9867f1845079639f807f10320fe41f98373136e2e9c3bd94a30ce627844fe81e50ec6191a1b9c79500fe206417389d1072e27741b98bf50dbe27d42d28800872f1b949cb43958c0206ea1bfc37f0342068c5c4437f93d2069c4fc4379840a0eea1bbc6a106ee0c941bc402980620074012802f182e2d041bf8028871f300c59e8a3d06ff1f24050820286f31194387870500fe00cc61c89e70772272c40a43778e1e03821b9c2052c4d0dbe321925481c3038403f8b9886db01fc0198c3886cb2a641b48aa086c71bdc61341858aba06120c0c12303010d4e23c936c82cf098c0b3414f826a053a1a1c84310710d0611f954a867b121c3cb43398ea2215a196c3f70ac50c8e24384e6841b0c8c10643178bc21b52188c25917e10c1e243966c85331d9414c42f986da0dca17bc48324410a4633f829085eb00ecb3442e7903a118a158c4af2b450abe1dc8664853b1d0c3494297840a5022143c5dd2b9509262478bd88457123499e4219850e197a105c7530f1507f625c85d683bb0ee4a97407f8f6201fa0ecc4432c390746124911a8357120490440ef81de54fa0ccc0372ae106462439196831b489ca34418980ca54e20c2c7310a250606925845882f701049fa4167806e560a0a9c4892b09054601b9560829f121c9df413f890e2a9a09cc483268d044e2349320821f591492d40eb8912491204dd191013503762438bb481a3120ca6a40af89063c3204fc3ed2a39027612881d880ff027c03f815d013a02bc63f89e705da03441d783b92ce603744138abd053e2c7206ecc811561034604f815d013a02bc63f83b900fe11d4232801d005e28b44f383e3154616644f98327070202d40868202815f132c04e809f00fe00cc06f815d08ee0fe41fa805d01a20c941d78873082a0f9461a8c3d185a2c941db83b303ba1d9c39f867904022a345bc80af06aa1d945a8830f2c1e043a057c325015e1a6431d813e81a3027404f807f01a203ac1968113157a2a9455c86790e7e279c1f18307064e0c741a789d5153203743c04113822603f414f8b068227044c19389e682270cb40898c23140a19f418b832d184607fc4f383e301fa0c741a78b1d16921d2c14b936915da071c36b89f304e1044e14f868506321cfc4f383e3063a0d3c07e8afb13ba1e044cb92fd14ee028c50f40fd93ce0bb437d883926fd03ae068809d013e01fc019815d186a30f4562873f06321a140758b5101fa2c9420a83e3064e0d3c5068781132e4bf453b80a314a103f6019829f158903ae02e809f00fe0c743b1811281a3017404e809f00fe00cc06f815d01a230d41aa8c1f187a2b140758415164a03f45a88765022707741f240fd839e03f4087c537141903f633f92b9052103ae60f8c350cfe2b14018801d064e0c7441f8a0d16a20a4497981cf133a1a8c45b86f722ca2c92068c09f00fe02741f1834f003a279c19383f907ea0bb46608031107e0c744f980d1157a2ad454c89d5052203764cb92fd14ee028c50a40d1803a00bc068831f016a288c2f8820281a300c400e8025005e03440e789fd016a00a405181951f2103467ae808f1f81027604f807f0066037c194809d0a6a0b8429f89e706a902ee0e58ab515320744548409d813e01fc019815d08ea119400e846d005e037406882bb01d6303c04e85450a722834296859317be02ec05385bf0aea44dc2e8915c81d70ca44f340d1813e0ca403f89e700662d44068869d13190376232846d16d50346170805d0ede027c03f803301be11dc23a835516a21d5c0a880d0819b119423684cc813f00cc07080df07f20fdc5ce80cd165a027c170818501ce2e345c889e9061a03741fe867517021d5c94c8a0716aa2a841ae81ff14e50376070809f01d62e2407389e9019a11d42328b7d0a72164c0d180dc81d7027c07080c78a6a2e0407580de813f03840668b2d0e960abc0198b9d02ba0fdc1fa8b95104e0c3c5c480c714622d541ae809f170a022428e852b14d2147c17d89e917022054735886f0df62dfc4678a57188d027e0ae80e100662e740668b2d0e962e5418788271712031c5188b5506ba132c5b7879901fa043c4dc822b0df61bd407c8c4716fe0e9c33c809f13c5043e07e80e1172a05740198b9d019a2cb43a5830f104e2e242658b6f01be29a429b8b8107fa2e341968b7f083619e446d892b0f0103f60ae80e100fe00cc5ce80cd165a1d2c5ca88271712) (ReplayFast.packedGroup 6 0x7fc0d1803308ea0fe41f98031003a21540148087074606941a7870f1fc607340fa927511dd07260d1870f2071069642a88192c562d2418c94f6810f00a442a885903fe0a9440c81a3006600c400e81a5010e07240f9838910b2072a0e6d039200a1f0c81441cb834611d4232870f207240143e18599205106960d1870f1939021e40c8c1706321cfca7b402990aa216415288190346071c0d28029010e553457240299032216442a81a5038e068c23283f308da00a40e5944f099900a60e3885510b220640d1847508ca0fe41f9802f039a0d3c4f983d907021664086871d00520e3c2bc85750c921d8451941cd838e068c13741a5838e0a940d1803308ca007430981cf039202ec5a88b3d169207344cb894f034a0d3c1078a22839355345708aed15ee07344ca899712ce253c1738a5903920d3c1078a1a83471c3435c803300fe03841b68ac107720a9414f8af3164228b436b86f7169a306c613830b039e1d3c33b860703fe188c3e3896081cb068c07240cb8ce2308c6138bff06321cfc34080cb1826265c64e92fd168a0b041ba8a4483b70fd41fc86710e0e199c232846d099a214c6248bb30d0a308a0e4c3b7003a00bc18e928705aa0f743b28a13016d06560d79234827b00ec95a40f786ca2b02044c3b3068d021e1fc83f3058901d6929828a806711d4232802508da0ddc03a808701122fcc01980f714120cac14b85410a7653c492a8b2111b230245ed813d01c20f940d48a890b8229342d3807b0aee445209ec84505422e6207bc075006603dc5cc82a116421bec15082a3164103de06d8033010e01d400e802f108a0ebc4f980f70a660d0c0d681c90bd2293418f80b715122c84518819316e903de0198605069e0ebc0bf807506ee021c0448bf301ee30c418d80c501b6152c09e8a4d0d362d344d9829281ef14fc29c8545107a30245ed8a0901c21fc426181a30c0a2d34391834f014e0b7c2cf939e806701d40448bf3010e01741fc83f7187200cc40c80f717320e940ca8c310ede14fc29c85450f0a30245ed8a090e761694062879312b20cec4024195987200cc3bb84cb10b503de03a8c39006602245f9808707f20fd44398c2706ee11d4236832510b2215460485bf1862169407b8a09052e1c1c59086e5206903de2d280331032068c062831b045207ec10285d9164225443728718811301d4043852d186214845ed87430a4e30242978a0903460ddc1fa8227038e03dc5a680a708520e5c061881918fe022454440f786ee2a7c11388d900ea1dd40ef8be115e6081414d8b20810f119423684cd00ea0fe41fa88730bfa17fc2f2803301c2302ca888c3880eb01fc2fe808700fe0ddc1fc83f510e60174012846d00ea0dfc1928855108a08a4102925503ca068c0ca8a3c80eb03dc03a807f0e0e0ddc46c81db25820094236925516063ddc1408fd283b700942368325045227cc10292551eee022c7ad40f7810e01d4232846d099a01fc1bb83f907ea21cc02e847708ea0fdc1e3837f01ee1dbc41e87850a5a258c39d82050f5e11d423685bf078e0a845928b0f06e63f3207bc07f078e216c1bb870d07fe021c1bf8707044e071c07b822705420a9c0ed81df12a62bea0edcac9159a081454140f780fe2064184847106d24bf447f899707a21dfc1cf83a116e20de458e408780ea119423684cd00fe1c341bb84750656151414b83ff044e49cc0e394f10a760bfc07b80a1010e076c0f0c19b034e28f20edc07f1032076c1cb81e100862e240ce8a2a810f0cac93982ff01ee028411381c700fe20641b0808703c20e5c0edcc0303b62f5a043c32b24e60bfc07b822700fe0fe41fb804305a6077c42d839d2532021a1cbc30f0a22528a0f0cb3d166a076e4f985750e3901d6232846d099a01fc383870d06ee11d40bf80750a8a0a5c1ff822729e214bc29d80f103b6216c1cb834f073a0a540bf81e0873b071c03f8819172a2e245818b810aea176c4aa829b11ce2b54a2f81df16590e5e0bf847508ca0074236802f249a0d845158893021a4f0c92c436183c20a561508b1c83c301fc40c83150efe267c4ab82a100fe20645898b0b143e15f42ed41db80fe206423a802f108a0f640d489f30212224c5288a3314220e7451b407582fe11b403f87070e1a0ddc1fc83f510e611d401281bb064a215442283d507b20ffc23180810b8a0a5422c807520060f345fb8be30b5229d203ac37708da06ec192847500fe211423185c508b21c1c1ea802501020a541d6870d10aa0ffc1ec817f07f20fd4439805d07e601d40ed840d03c22b720edc3ff00fe0c940bf8819079a07941cb83a90f2a30d203ac465003a08ec610836100ea076c4f283ab16c111661fb83f508b1118e0dd807f07b20eb4231884508ee11d43d783d510aa119423687070e1a0ddc1fc83f510e6017400e83f7004a00bc9268599099e2afc9ab873b052a4af44498273143e0a6c50d44cf80fe0f641ff83d502fe11a4139808725825b5c8018add07562762234c3f707ea035428e446388ea00bc08643ad80fe06ec1ec83d5068e01fc0dd832507b20eb442288550e1a0ddc1fc83f510e60fcc00e83f70e461904231924f08d2116423dc27317d62fbc56e8be70ce636da234c47508da056c2e2446380fe06ec1ea83d90c89116654d851c881b2fac5fb8be317de2c3c5f38a750dca)))) (q (q (ReplayFast.packedGroup 6 0x11ca07bc84f005103961ab8bde81972f5c61a875d06ad01fe42783e280eb00a403a886d09ba007401780b70086284c17d884f04c101d603f807509ba00a423a8465003a00bc92691b5017a03ec07280cb0406574c10340cb909e037c26f82170062007451180a7139a0c9c20a8a1f0306085c018801d07060e3451381ef0196286c11691c081cb03ec014884f003a137401780bd00fe46d4232924d00ea04ec072838d01ed04ee0c5820681f703ec09d40e581ca00a207dc0fb0052007426e802f017a01fc8da8465249a01d423a88910317085c23a8031003a00bc1c1838d021a07bc065911c81f700a442780df003a137401780bd00fe46d4232924d08ea137c09d812b015206a4530810911262a1c1c180fb165104ee014884f09ba01fc8da8075027603968a280e4830745140f780cb1436422c8e4824b238104ee1c680e481c3022c7ab407f89ba00a400e802f01c221b403f80b705f6010a070c01d00ea1374014802f017a04ec0c1818b019603820c5c85107c617d48a24183805221440d789ee8277007426e802f017a1194926802900ea085c23a83f900620fdc1c1838d021a07bc06580e1035e03dc10180fd0cda0174777947081fb0fe41fb8f071e1251c207bc07501cb0a9450d40e1842e00c400e81ef09ba00bc05e80e114462ec44e640e1842e00c400e81ef02563e4a065c217006200740f783f907e602ec3ad80c38da6192203fc86d10a200740178261035e02da03ac0c300fe206406f802910d601d406580e5182e0ff45db86a10e221b64576834505362c72065c02910d60fe41fa887300ba0c9426e801d08da00bc62b8c0b071627cc1c683d31692292405e8aed015204ec03784271dd208149298a3880eb00a4061886b07f20fd4439805d00fe206426e802500ea0d5c0658c571816109c1e9820514724b5c9ab81c508d206a42a540cb805201fc0618075064a206426e8031003a039406580e107160e3418081f70445039634c86d30e21038603f80c300ea206426e802901960e2c07040cb864a2064018801d005e0f7c07282fb019607dc02180b7254d032e07b802880eb00a440c8031003a1c843ad875f019601d407080e503ee03de36c89fe81cb2064192821481c3017406f8029006200744f9838d0f3607dc38887090d422b941fe8ad680eb0fe41fa887300ba0c942368c571816109c1e9820500e9032e014875f0eb61c8443583f907ea21cc02e8031003a077430293810dbe0d3c4f9838d0f3607dc3848ae9159a2b2450d8ae518a60c3c10083391ea2262a061c02907f20fdc0618ac50ee21e740ee805d0dea032c39d8ab925f21d6c3a9875f132a2ad455e8a990ce64e32065c6df0f3a1dc41fc83f700ba4e0437a873b152a2ae43ad875304022ad49ca8abc818700a403f80cb1562206406180df00520fcc2658aa507fa17c494e8ab4818701fc01480cb1562132c338807f1032021c55e80df00520fe41f98aa507fa2ad43ad86d30c9228540e380c301c20edc1308a99292e1ed41ad8a291539038650a802908ea00bc52a810903063ea407d83e307062a72061c1af035a275452a80a50186062a043c0df05c214fc0438ab48197206406f8821157a0b841058ab50d3a021e1fe8aa480ff00a4427815c806703942d48a54805300cc014807f01c20db4560829f16421beca8880870bda03f2043c02903460db403f803315820a7c59086fb13d61c42014c0290ce2068c1fc83f50e0e199c04382a90436076c26580f71722215406540f78ce211d423283f907e60fd433b867b01ee30c46018c1724ea164c5eb85752036194c81640f790aa13645c6408787ea0fe401486710e0e199c40c81a3006611942368ac11572021c55081c9156213340cf81a701ee20f42a2853903960e545548575236d07261fa83f90ce21c1c3338ab910a6132c55e86791549067e0198029010e2a841fa83f90ce21c1c3338ab91032068c232846d156213340d380f709b2151455a83950c36313207bcaa1158219c41f98abd07fe0c54339877f156a265ca278c9d25fa071c54c80f70581021e01983f507f219c4383866715722b0440c81a307e6216442a8ab1157a19cc55a9275193a2aa454c8575061e135450a4029810e00cc01487070e1e40ec7c38281051e2a52043c033034600a404389c5004a11b492a808104ee1c1c387819f08d22ab41f983e9207240c481d9013090616942d085a30d4e54dc848419f804a4d5c7e7808f13e63daa072c59f0b4a11a455640878bfa2ac2014c2a9053e021c01480e50dee2e4442c8bfe81cb2c4c42c8b0280530a7c04380e5054a0aa440c81a303922c0c422885500522c9458e83190e7e067c4ca899d12ce22dc1738a5d039a167c2d28469161d073640c82e32935072640c8465003a1bdc5c88ae9108a21546168c230e7e067c4ca896705ce2a040e4944116da0e0433541c98b3e16942348bea81cb0d8c5904087810e0aa45cc885518620c6440c8783133a22dc42c81c903fe11941f9846d0e0e1c3c26684352076404ca7c821c810f0aa440c846508da021c4218845107a2e245ca83190e7e067c4cf92ad12ae1c3c26681cd0aea2e04290853b170a03944f441cd88ea11942ed837f29e240a2043c0870bfa1c3c232846d10b613342a2839506fe3f3a0e5c47508ca11b42fb859310b6069629c84cc810f) (q (ReplayFast.packedGroup 6 0x30e5a885a51671030659e8367147902f68da803280ff4fc4012837f015200cc01487cf0fc611941fc801d005e493405a81bb00ba2a5c3ba876f1e0a3bb4790813100fd02a601480330f9e1f6c3f183f907ee0acc39d82f105b202a427b93f0815311d423289388067119400e924d0065029e1fc83f30185029615082a918ca2a52051c2591fa1010e3bb80f68067009401483f3003a00bc019837f0376010c40c80a30e7a1d743ee875b0ea61d7c95e87d9040e27345198a411492288c0539135227a18841cb40a381520094019837f037601740148357008620641fc83f7014628ac4e68a51014a1f443e282e5144e02f4060859f2d9a5102060c02514560c4c1fb83f508d2147450880c10b520ec205ec31314a228dc06285a50761029623a846d0eea2afc79285a5146d028e021802500660dfc0dd805d00520fe41f980a50ee60bc4180876f19ae3c8c21187e10e1e3ea432080a2814b0fe41fb87d1014902a6021802500660dfc0dd805d00520fe41fb8a3d019a335c052c0fb0e75010e012802902ba010c5c480a501ee21ac1548ab0814b00a43a980fc80870574012803303760dfc014801d005e029405480b700861d4c0868bdc8087209401280bb00ba00a407b8357017a29445ef8cbd008502f623b846507f20fdc23682b3056e0d5c39d8b2f04062942054c15d00521194236875d034a03da052c15d004a00cc0dd837f005211941f9801d07ee11b401780a9014a141405a82b306ae06945ee40a593d228ac00e802f016e2e042bb80a5226d02a60128a2b00520074017875d0ebe4af461d8b81008715dc89b4033804a00a400e802f008600cc3ae87dd0ea61d7c0ae8bdd017a03f40868a2b17022cb42bb80a91f3904364169381052903f60128bdd00522e249c082a1162500ce021802508ca11b40198b89147a066c07e80cd804a2e241a7802907f20fcc1fb88190fc201743e883570ee61dbc6078bff18060e9418a83d112022e9c0668bfb0c8219c43c140cd8e8219cc3be403380860094014847507f20fdc23683f50066033402e87d106ae1dd43b98abf00de2e4438787071e923d343298f52819b0094014815d019a0094073403388ca11b401980fd82ba03dc2a284cc81ef009401480cd99962f7205dc76f0ee22f72019c043005211d41fc83f708da1f8402e87d106ae0c0455f870f0e0e49cc01940a3869e11d4018801d005e04341c2838703ee1c241128acd15da2e6c05d87b480670aa4153803307c101fe0128029145628f45248a23146e20b4a51807f02b9010e021802f005211d49e64043804a00a4232846d008611cc5158a3d034e1334297853b0a8a28dc5198a49105a0c540ae911900ff20dc4cf8a5112ae16942ec40758e1e1c2c3fb4043a0c6010a037cb850b4a2e72019c0331589010e0148025036e55fc515804305520a841538a15143e286c19582050db2017496983050e421fd2021c3c106a100960148465003a4934051928f00fe17fc037807f07660edc012846d2b8e0bec232801d249a01d40d98043025501fe051807f0051028e03783b70766009423695c705e60bf4232801d249a01d401483f907e60fdc017838b071a51c407e875d0a0a02d464392d080df119400e924d005211d41fc83f7005e028c1c1838d021a01bc07b83e505e20ba40e4813b28e2080c50d406f8052028c1c683830716119400e924d00ea009423683d9019a01bc0d480810257067c07ec02f08ea043400e8a3314e202f45ae8adb03262c2c51c82a5155101be1ec80df00520e341c58465003a493403a83f907e60fdc01780b500de1d7428287eb02561c24324823115ca03f43108f171e2a51c2095c02900ea119400e924d07160e34018806f0eba0fcc01780b507ee14143f583f903ee07bc34c864080df00bc00e80b514662b6c095806f20a23ba477382430f364162066c02f08ea043400e8195035a060c05a8a3314e22d7456d812b1495028e232801d249a01d40148475005e028c42883e307be06b418e81c90212060c51985f91125028e014807f00ea00a40518bcb019a2f7c0c583db065205744108bd6819b028c8da80291076077438087f6814700a43ae80a310760d5c17483de8147072c0cf81b30146068c2cf81c48147033401481cb10da2d440cf8a0d061a294405181b302fe1194012846d02ae4d5c1a4846916f22fdc266835b273e031429c869b0769033606681af039700a40c581c9803a00bc75441af8b3e067c0d981af038b00a423a802f109e0f7c9e68a20835f167c1f983f700521d740cf81b308d214144368465003a493423b83f9006200ac012846d24aa1334227805d109e1bdc29c926707be0bc4612927504e607d423d87090b4a2b82066c0290eba0fcc1fb8025019a14140d193572006119400e924d005211dc1fc802b08da133402e884f0a723b540ae8c252d0209cc570882115d9068e1f983f700521d74282846508ee0fe4015846d07ea133422788f300ba213c76a8c590e76309414589a90e21067e232846d25a1033601480cd064e062e42783de819b0284014817f08ca0074926847508da00bc05a820d019a16fc0c584f708ea00bc9e68bd4831728f452489cd0e2a28da066c5210199060e3ae83f3003a0fdc01781950b1e02d4282413b871a0e2c17883250f36525c38440fb88ea00bc3d187cf021a) (ReplayFast.packedGroup 6 0x15cb01852708650a8e0b2880d0b850a6614c8d78853b18ac05c42999b3e207c6d0429781e24eea14ac1352b810a4e3068080813b02748c542918902462c4a180c28517095cae2427d89be20d2074c33504f9025602482cd01d2025213ec23f0246116cab688f08153046c054426f8fd6269a105c20b1ed509863368c772191091630f813d890a04f20bdc21b04a20af40bd42318912155c09093d2815308f4054422d8ac22892112c48914f5088eae088f908b5087619994d8813b48ec04e414982924b1210ac26703f600b4b06420f82ae23f2106c26707c5082e10d8f5c840f070c09096be840704840e1420184ae09047f541ff81e253720fdc2cd27b502ce05981f483ef1ef45c341f38a064bd20f7c50102ba18fa0f6d43f03cb099cadc40bf817e14cc51f41e189d6202c21241df8d4211f20eec0192801076e2ce8914834b1ac40d241d58d56538a0e9c9890681037608b855701b9073e049811b015907360a09178839704dcae041c991a209ba0e2c5f511a106c635988ca835f0d3c1e483e31aed06b6808943b1ff906a67ed861d2029004e01e8012834f0cd4a1741a58aca038a0d1c30305fa05cc2e441a19f322d1c7d8419f84f658420cec6af01f5066e24e8067032f156c25f80e2832b1f9470a40e7812e4c64073419384f608ca0c7c12f0b0d062e3fc96ba83070f24b2140d180a203420b6c11b1f51007600e86b482bb00743d0413b803a1ce2095c01d09a5034e00e80d281af007406b410d803a05b207ec01d2bed03ee00e92aa81ef00749bd40e7803a4ba2072c01d0df1038e00e847e81bf0f142dd806e81a30a0c35585b0819b08fc13d86ab24ed032e12291ba818f09e405740c580221174a2581d48187137c2c040c18f5a0d2a05ec21b23e502ee007923e815300f415e81d2814f01044ad40a5803a2aec24a84c100d2104c208863109c613ba050c64d010f1fec283894c80ff007498d95f7146101be00e8bd12cae204a021c0370cda01c2019c48b261100c6257848d087a10b4b0b842a805f110ca03402b8eea151a014c4832a0d009699d926b01a10076018802b02ba0074012802900fe00bc29f85330a822f5c4118bdf24364e041a18a71161606c40c7402f80fe00c401580df02ba00741fa85e50bfe00bc4118033176e2f5c29b8a0503423f247e684370ff63f3c3828fd2806700c400e80290a6a21ac1548aa8805f01fc02e801d005200bc29a875301c900be03f805d0052032c017801d0bca010c0378031062a00bc00e85f10bca00ac06f802907e60fdc338870514c60d5460f875d0a0a147c29b87410142291c019406f87f20fd44398217005600a41fb8a9f11b207b428e937d17ee2f0c97b8c2c808700bc00e85e500fe0174014804300de0d5c3ae875f059e2aa45e78b3525e62e82021c031005600a43828a63008500be00e85f100fe00c402e802b02ba00a41f983f70eb61b4c05382e1005e0b6c1ab87f7038e19c41a7808710461ed45ef8b51059a1412043c0a5006101fe018802b02ba007401483f30bfe17c404382e105b601fc41180a585522af2043c01d09961374018802b01be00a4043835524364e041a1819707fa09f40c78b16810f00ac06f801d099600c40ae80291046029443582a9010d02965db83fd182d01fe014875b005e1a6402e835700df00c4021c2a9158900ce015815d0062208c5fb8a0d03425972018c02b01be0074012802900621d743ad8b81171a0ff42658b7c80630094015801d018e2e5401980430d2e2e343a086a115420c643488b9100ba00a41ab8b9d0062057429985270a821e045c08b8513d2265406292f912ba1fec4c9404380660094015801d018e2e5406f802907e60fdc5be804315421a645c683fd1702163c282851f0a6e02845c289e9018a0e9c4e98290808700940198b7d00862e44015801d018e2e5401483f307ee085c18c86a3014e071c58088b911764ab44d0829d1702163c282851f0a6e02845c280e313d1010e01283f907ea1bdc4398b03053e2a82019c01d0066132c012802f171a00c401580df003a0fd45be83fd1702147c97b8b84806700945c88c510dee0a7c5814031804a00ac00e80c700520fe41f9867100621d6cb4c40318ce22e546228b8d0d023142017c02907f25a6a015c029109a007601280a5003a057401480330f9e1f6c5c4847507f20fdc23683f500ba20dc39d87750ee62afc5c2806f17223d2403f841b16fa14ec8da401d80560094052803300520fe41fb88190176037c02e9471003a2f743ce835727021bfc3ae875f16062e345c08b2d07fa2df45c68b9507f20fd414f8aa110e61a845c88711188a181c10086df0caa4e3200ec0290ea600bc01280a500862e5405d802b171200cc014847508ca0fe4018801d07ee1654515853d033a06ec02e9471053221ac26c8b2d03ea2a845c681cf231d00be01280a500862e5440c802b006600a4232801d005e0d3c3f787a301ce0dfc9268a2b26c206ec7ad811f1f5100ae0198025005211dc23283f9005611b43ef815d0176017461240a58152009401480a5054221ac5ee9381162620b458e40a9806600a423283f9003a0fdc0ae87e30fb61f3c054805d06ae1cec05e924d03c23b0c23a846d157e1dbc3ba856f018203341b380c31dfa13dc0988f12819b29245118a51146e0c543a285a50ad5))) (q (ReplayFast.packedGroup 6 0x3dc2239c22707ce404c0d48fb11f32086c9ee4387892601dc92780190bf20e1a060d5130182038a07bc067093a03da238c7bb109511b60458f6c88d30054010930d2591119626e84fe86e709541b94463891e03da22ec7071ee1116612a81bf2bc2305499844579cea39c433d8d8a889b25142e391ec888f1c147e7444180d6158407143f3891e0fca0f3c1e7166d10fe0458f66828f0f243e1812f18f6322c0a38c8287031374b1d4089870202221c2c243070910ae3058f94884b12542124429813251c21dacf8f076a3efa213c48d0a02210456744259082039a20fc8e1083d00c6a0c941d00610ea625883a887ef12c41fb41f3ab7207cc8d04417a5620b743b284168847250c204441f920e50b2171ca2105c510560aa80e901263e9a209c48729ca1f0cb3043d58aae01449a940ad823a02b209dc4b10275010602083d485e3126c17842b387ae0aca0e0c0950381103621b9188801f122400740ff823e03fa203c5d12a1507668c881d8878f10dc1e343ff894a53420d7c4872a3103360bf81ae814b1294066404d809a02920ecc49d03b10fe60288f9a82fb121c0be43f7acde1332062c21b095a018424382550c3a4d0400480c487eb12248b34159891605620e7c887039d098e131947c85f3129417c43f38bee57521f4c70f1ee10f862ef8aee8277177c124813b15dd028e05195a087bf3f041a58fd087bb3e6c7d98fef28863ffa1c3d361070e0ee2197c32f0b810f6e7e2940f1f810f5610d861f0d162adc20342f180d6158417893ae865f0cbc2df43d3878e000414d962e87a301cc0228fe4879b0a0448c43c78c36120caef43c5866a387a1e0c5e9276d0ee624e93ae876f0f0cb5d43b58f760cda1d9c94910650ec60d4821b1b350ebe1b28f5e875b155ca9e43ab871a09ca1d4c56701c50e9e993829281a7155418f40b78ab23eaa016c5f5250a13dc078940d009229ac05b81b3155e00b41db80d2874b43947d4834121c503be040801501dd0e8e03180651f590e86440909081cf1584073439f9fee0e764c7893f29b50e5e08f81c2872b530c7ac811b1ead0bfe354933926b10a1e2ad819b097e0a1a16ac49d279d0a1e2ee8195030a2afc959424b866a093422b41ef893a2874940875d0bc6156c03384bd01ee2afc16a813a834701942ac93b4822712540f74059822601620acc26302b105ce355824a8227158490e849d096e145c2ee8c2b120a2afc992811280b3127403384b70a2e156c0d18287072a01640718999078a2b4c0b982ff2bb90e562ee94548727557c4b8439182b65362015c62d0c7213cc24b802b26f24c521c4c00728f90ce619c8628801f04842ab805f001d0d1e4b8929081a303447af424b850642c20f0c56f2b5e04cc7c8400f8d56092c19a800f113d007e0f0801e819740147f180cb1fe90b963d5838885670e4419081ba85470d1c3d582b2803f007c21f84b72822145c2f491db114e005402d92570cd2104c39784672afa16fc0b288112b024d7c555401f888212dca0885170bd2229c02d801f02ca569c172401f896e17a4a0885172afa005400f8a35089903d607a955483c312f40f0843f114d078621f81fd097217a428b91db0546198c9af81e113f50e3ea0384bb00ae146c28b82928177093405d43898f5a038a1c2c21b0c3a00f49078c152bc10e0e99c887528fd0dfe92d823b0c110de614080a700a2194c22a85b081af1e3c06b437788a630da1bac84d28b50c563fd831486e3086c1b840a7886e029a1b9c61d24250db6241941f23150da609987bb2336054443c845f2b350c2e185940c86cf10dc4d74365a67225c4a86427d8c3609f2186cc750eba565a056c5570126485c8b68585015602b445a830d11d6223c9cc436387ae0f4c182436182b606da09ec61b02790c062ab951e85ab0c045a142d185a20b521adc3eb090206221acc03904a601c21abc43724c248c4a284159806e05621aac259048647521a8c62129fe4cea1a5c6a700490b0609482c081af15442a784d101ad0d267c3861d1ef10d1610d861d2c8d0d0e4bf86e68677501c2d78b2283c7137c0f19260867300dc7cf432b8be6572212ec48904b903fe12580fe864f4c2c40787a701c50c66031855906310c5613d8314863f019418cc4a90d5609ec18c431d928226fa18dc6ab04f64aa44c84319aa6e42c2061c1332336490c06143158d5651cc4c486ea84bb00e412e94c886271aac7af430b8bea4aec07882cb05c50c26078821485670acc322806b01c50c0e40a880f05d61c8c3c843018bce201a0fbc25903ed030e24080c2840f01b4103401380ca004a05dc48701750bee121841e85f308f42c84059888e01620d5c06303550b6e24282da839712240e542a789760a9a0cac49b032901fe438807e81bf019c24980e50e0e130437d80df16750bce032886285e301743e941d9895e07620f1c4870d7901669eb805883570fac0d5417d80c2078a086c06b0219034e069817c83bb07749ed42c7858e0e4a06bc0d70a390ba601f803b1ead0b9e25c81fd114e0b96964933506090b8e0d9959f03750b865a9968d1b390b7e1e2806e85b700eca6042d9ad4e5b1cb548cf085ab13f405c42cf809201ac04b884921e90b161628dc705f2386c1ac8e22858b0f1c70b8dc6813b187c04e42c18c3e0a4215bc12905210ace3d68346854f) (q (ReplayFast.packedGroup 6 0x7ac47041aba4c2241c48984ad03163ecc4468fb88317498448692411112241c913803f09be12043a6954503561aac056417da8d60fe47d28fa11f360a0491289191f2649b47d140d181160b247b784ad07aa12041f585e900c20a04068870b089e3db40be948923b63d6432683ac82fb022c7b78281095a12041f5806127de3d94189817d013e220c4bf807d1386272c0a0818a8627022c25885530aae3d640ad85c50e1e4c6c46440d181160b241ea848107d63dac06894892a620c4a068c08b1ede3d9421b865301a10c4e04582c91ede0a0425680610886476c326831326950f5611583d4874312b41d0807c87ab0f54249822e87ab022c7b184fd0592473c24d844f0a06473c21a8415202a121c03090171f6240341ea9012882b01e438694310f12405c7d88fed082a3ff2281d3c5255d13f6045946b1ec5085616689cf042a0694a1f44f1889e5092218c44f0bca12c44538573089e179425885172b7a56c428b84312b024b34aaa428380a21aac14184371725138e2f884e289df154c4ed44eb892217c4aeb44e78aaa4d12016c02d228e3f22272cfcb1faa072c7e244e38fd6559a270c48f2c3513662489404885b4c5c21644bd806e04cc93f44b9891e164a24ac5f115e911fe224942485a717c424782d309e6112423788030da6164a238c2c9201111a637686e91042206c8c6442f8cda299a215c48b049e0bfa1b4c7bb0e1e410a182c2c9207d0abe2f4830526be057c28c854f0a9206e42e187870a0a1cc415741dba79210dc0ed435998b254921a3c64d26210cc6a39922906b10cae13d848902aa0014abc431180c6155c0d742c981ee051416442ff8d524ce4ad642e78d524ce49b742cf84aa0b3a164c08b05910b4e224848d27550b2616484ba859f538499542c99e7e03da0fec48926721eec1a340b98bfe03c499f84b90886017445382e705de0b3c0fe846907ae0b2498f80b9044e581c19842d18e02405215cc4372071092e95d940d059a0c2a07bc08b01ed06d60968a7e82eb559c430947081ef06d412587010e0a03dca3581751ec509d627b824882eb51ac0ba8f6c83f73d9c7ae8f6b14063d7a0dac0f7036a1c040eed46b1ed906d607b946b1ec606d435c80f728d6077413a90870e0a0f9c113908d041635220eec1b506d203dc382946b0d7207747b3848307d63da47b583111ec212ac2aa861b0f860bfc7af41dd8bfe12cc95d84f7091e55a41698bc502ba1c1c3f741b581ee51ac7b1836901ee1ae42ff946b036a1c141f38227211a07747b3820b1b363da42e6845c83bb17fc07892bb09ee276ca80832b131a15742a5855101aa110c28e41b586d203dc35c946b00f21c140ba80f103f60ae40108095059a537416885ff0966110c453842f03fa478c1b181dd036a288411441759ed63d7c0ba8f6486d312eca3580f68497179425e836882eb10dc30540bb849602ea0a4c3eb090246c20a1c22700f205d40a481830286312c67e81152cb1052603c81751f6e3efc0a485d1079e347a202cfb3086e3ee207bc70101ed0dce26e89fa83df124c25985f103dd0da6221851709290bce12d836881ef03dc80a8f99045e1c148098fed0d5209e41c296771fb508be0458f6283d7217411780ac81ef03dc23680f708fe40842598fa3092607ac815808d1fa217fc382903909b24984487967700ee22c47f293e104761cdc7fb41eb8926014401f84b31dba3b6c1f585f10e0a40e40f78fbb01260f4490a821b0c3e08ec1798ff683c71acc54b40f7811603da0d8c7051f4103de241847f036207ac0f18f9b0e0a407c30d80f72036462c48785c7245e3fba07bcecb1d9a03dc0468fc883c7078c382840483c707ac0d8803f085612cc2f2870509b21c1c2388ff11fea3fec930861b121e078c2e38feb06e609947eb4471807e1aa412187cd205240f489f9260876b3efc2e983b4885707ac0d8808d0966177c2ad8abf0e0a13642708ebd01ee3f0a0f5c1b1092612cc23f81eb1f36407401f842b2036137c0468fc90bfe1c1c2669025086a11c2215c4b30e0a407c0468fc9166610d43058fee83d706c425981eb011a3e442ff870509b210ac7d044059f4210dc21541eb836211fc0f584a709660184046870509c613942028ff289cb00fc24183eb0d521f3481894792051138e21b84d90bfe3f3a202d5a51fe2498426f8707121a3fec920833c83d706c401f8493096617c438284d909c2133438384831fea3fec30d8073242a1014b3b81eb0476243c1138fd710ca086ca7d8d9b104e1a2a270c7cd04f222f4b3b8fe289b3124c5b541ef89b20b520d8c47f05d23d943828f6b0f9a3d7a07bc5e9093a07bc0d880f689b306c4220437b87921f0c1bd436d8c260db226acfdb202a404c1b984d38e0e4062268c7052b1d11ee7e08fdf1fd204a426f847a82db049c0b6447f811611fa260cff1260e40a223fc47f09823d8c24d84cf811a3f1a260c4c1093612dc249849b099e02347e144cf8e0a133c0468f90899f137c2218707280a090c0468fcf1f9a3f5430d84fe89833d5c7b68f5f0d52090c382847d1ed512ee0468f5a892b476c2b9965488ff125423f44b7811a3f4224ac4950937124c9944495a28e02347e5447fa28e3d9a23ec61b239511ee8c58943265511de245804283f3120c7fc83511fcd07060fc81c0816749cc05944758116) (ReplayFast.packedGroup 6 0x1b7c0b98ff307ba3fb41978ff4815302a41648ff8815301f42f8826d0592004c07b943116f60b547de847101523e9203ec08d0592004c13680f7006240b47e5870b09363fc481482f92035004e018902b228e09b41648493204212dca35817300e60c147d1903300320a040098fbb070e08b2009c051094e0fb407b814d012601f443f80131fed09b623682c901163dbc13c826d051e03dca1d808b095a3da43868475062a0eb2147c031087d09b638582c901163dbc14080f7038e089c045820b00f20b247b08251051e09b469c427984f200c4045808d20f60b4c83b8031011641ec07b870b228e41f483c832f886e0de213cc08b0592108a07bc27901ed06160c2832c83b307642578443114d09e6b3b808b1eda00c40458f6707f2189c045870b04f20bde8a38f6485071cd4392862f137509e60458f6b1ec60a0c1d641af952e12e20b9c55b0bca124c25889cb25020f84290853b06ea0cba07bc08b01ee3d720a7c53b036503de01880f707a2474a07bc0d100623f7c07b8fe7228e50c43858fe31fb63f647ee84370197194c0528fd6818b40c4329901c80630234018407589262c44a02404786a616fc2b287a501c500c6018804702e6126ca3582c900ea12ac2aa80c524da50c406580d1021e053c7f783571f29053e24083eb0d5606241ea8fdc821f40347f682f91fb50346224810e819701e41478671044e05cc7d28fe720123fe410d82bd013a09e46a88417202d03160b9849b05920314811903f249e3cfc01a8ff90f9a405a062c0750aaa05cc24d946b01960314028814f1f46076c068414f8ca60fb42aa84ab00c2121c140953c818b05cc8108fff04ca03147ee40cb80ea15542558173093651ac03080cb20423e6c3e18135029e4034224837e819715540b9946b01963e8c35383d51e7e3e62065c051095605cc03081db026a032c068cf3f2029032e3298555090e1a9c3e1951f013e24fc48a897f0b065794210407582e6126ca3580d1059240747cf903500a2076c79f9010808f05cc018849b28d617fc06882c900c2011c80e8f9f206240d41f684a7089e1c2c38782810ae640cc81b87bb00ea400c1328f3f1fc23fcc17b901080eb1a9c2438135035e2be4a5f833328a6493a023c1730592018425584fd069e01d4936870b2076032c7fa88c70d5605249278047202501d627e834f079a17fc06882c90ade0c1481c870f00ea41043fd85cd07961efc74c95111cad13f61e684ab02e613f4385870f200e41041328fe51fee0c5418244fda07250c480243cd8aaa12ac0b9849b0bfe0b240308487079a40ec80f828107da027c0d7887f12fe40149f1831302821b1c81e43cd890e15542558173093617fc06882c9089e1c3c2b984fd20460da41f683cc89fb121c2aa84ab00c20a0435384fd204a1eec3fd85cd2162141ca9b44fd890e15540b98061013e21fc4bf93e3062605040a68fbf03e307c492743cd86ca3fe203dc3ed201900c61648173092601ec1e6851b095e13f4023803089fb0f3428984fd02e6124c2878fc707d61ae42568173092601842aa851f28ca146228dc51b1f9213f41408513079a121c35c807b095a0b240b9849300c20fb4329953d07ee15547e6451b80f63f3a1e6c51300f613f421a84490886146c8d383cd2355146e7e784ad00c215c448a888d1f91144e0b9851324da3f42289cfc100f613f428d85131f9d146e03d822709fa0a0403d84ad059201e47e88fcf04363f0c147858b047a355c69c86750dae3572289c4350892110c7e383791f9101ee289851b089e13f40b9855500f6184c88f851d0a3f12b40308fc702723f0228ec70b1fa101ee3858fd109fa1c3c7ea87bb095a121cac689711246249403d451b8c6e05cc27e849328ca144c2aa870b1f8e12b403083eb0a333f440d78fc48a2705cc249844f0a1f50147e644fd85923f4a167c31d28e908be09482ce82e705cc243850f0592022c27e822f1ede3dac7b18f69095a186c1f5855526860eb202dc05b0cc20ac21e3c2c901163dbc7b28f6b1ec612b435383c7050243f227ec4fd0116143c7b144fd8e1e0fac0458f7109fa25c40b987bb0116121c288d50d1ebd13f60b9808b05923dbc353848700c213f44fb80d11ed105ce0b9846c8a1f022c0b98f6d0592022c7b7822b0d4e12b4224848d0116023418185550a1e12bc25d964121061fec2e6850912462494a2285ac8a1f022c7b283030aaa1a9c2438449091a01845b3809f0a1225fc23a808b050258bc286c70f1ed5142649f89712aca1adc19e4507981a298c60344bb891a599220ac4870aae4c4c06e407b89ce01ec1894173859205cc117830381163da2117c08b01a212ea0b9c70d0606189c20a83ad0aaa022c11783eb090205cc7b843038e1a13f42ff859f082a022c38584750ff61734113820b1b420c0c53195111b3a367c4148d788a0b3d747b280a71ed513f604584ba88470234840441581163dba1fcc08b05923dba1eac3ed095a0184240933711190eb60458f5e86271a9c8584173895a0184355953702e5053e2aa848107d61a9c0a7425f8c3656320a7d313029d08d6310918a83d72c3411a41ab8846063a0bec25f2af503461ea82c901a2473c24d8493086a113c281848107d601840be84df007e4984483890d244e222492081ab1f7a408c2ab874d012655148b684a700a2))))) (q (q (q (ReplayFast.packedGroup 6 0xec2428071011e195a06bc4a90629031e3d69498816f102c2808b4f04e218c408984292b9902a612c812f06f623dc47a894512ee0642046c7fb0952174444c4079913a226c462887907124eb202cc0130d4e547c47083eb220d006603c80190bfe1c7424985fd205e17948138fcb00b240ac4bf8983117e249c20387bd200251947f88fdf04f653b203cc0190bca17f481790270ff612a40ea8ff08033004c02c902b1f0612d40348ecf1da2277c80780792052113c38793cb0ae640bc249871d011a02a4813801912fe0c4c13b90e916760054011805502c2296c9af80d68033004c7c18ed11d9e12d402c902b0032277c80780792052113c2b993cb09263d9c38e808d203602a4813805f090622fc04f85591fe23ed49c88333285102a60b1949d24a2087c1e1935f036502360098f8313be403c03c9029089e4f2c249871d00b240ac24183eb0d4e015c94482b12c964ec413b864d204e2fe47da40798026016481580190d4e3e0c0009249203625c402b92890562592c49282770c9a4c44813405980263fc43558f8300b21c34817827b0dbe12440459027216225fc45f80792036129418a8fdf24da3d9c12089850016260448b84b50e16590481493c9201d022e25a81630bda272ca4e821f1bd60a34a92852f078101e60098f8300b21244030c443182101660098f830e3a49b47ef805920361c2c8148ff1016208f40df94731832403a02cc71d24da3f7c385902905f23fc2028c2410b120ffa018c43707a5006611d825b04aa3d9c9388fde802700c402880590026113c00c945d204d004e03080310592014402c902d2052004c80d808d02d9004e1408013086e2462030c051003200c4807822b204d01661478051a28e018402c80510026509422783c680c30144030405980a20064045847f1ed1014602c8051059241140b984ce80b302a4046801300a20b240b989d700f23acc7c88059007e3f2420684f11f9d02a6164805102e6031a028c019059240d424e8019002612b435390450be202a4801940f1fc2404412a80508153411400c9011002609642f880130d4e12b424e80192cee01447f04047808e038a030c019060500b607a8165055d006600c961f003212ac2cf80130592022c030807901520a3c2708f631ede3d641f584830d4e0a040a68559123e023443f93e3005902a6a35801980261ae405480f7028600642fb80b714160ee41f9875d021e41147fe96770e1e0b741f382271fb6404c15e861d0436359a087c14301ee02dc0ec80a9007e00642fb8a0b09ba004c087834b02f610340f8c4930e1e3a6c7f1417b828600642fb80f7016e282c26e80130696124c74d8fdc821f050c07b80b703b2006438780a9007e0b24087903b00260b243e68ff8821f0b2481140b781ee050c8228019016e043c03992152cee126c38780350476004c1648fb11f7a1014a75410f816e02347d440b7895602a407b81430032156405b814d208a004c0bd86a7011a3f1c28f83eb0906503c0878fc482f712ac05480f7028600642ac80b70592031e0468fd2816f4114249801305921ae490a96770936028c387823b018e120c05b903b1fce11c4811843702f5031e7ed84731ff902de009806107d6120cac79340814717dc2fd93bb285614ec2b94019811a004c06386a7016e120c00c814301ee1ae414081f1216225fc4b9925d01460f6a0f8c08d00323f52063c08d043a02dc00c801305924654063919c816f050c07b90450032133a028c0130c42120c1f5806126e61374360926b2675006607b81430936485411d8073003259dc82285f900260b2435c81f1086a2ccc2b990c72b26137427a87b114524d8402881f9202d0146255801300c20a0402883eb09060d2c05b937080a3014400941f181ee050c2fc90452cee01cc01a9215047607c400c80130d7208b4b2d844f166615cc863959309ba13d43d88a2926c209b4140802900a340647d8900d0ff6053402883a0805300a4935932284db004c164901729f63f9a116c013059240eca75901283e3004c16486b90459050e00982c90d72050c0f8822d8ce21c420f8c0f7045a126c2ff814300260b24018902d205e40a480d87fb0502113c0288573074205040a681f11f6908b604680311f95050e0a180310e1e40a20a1c0a9043a050c009861d007a19c4018966708b23fc210ed67701ed05b624d8fca828700c47ef410f9f5205b491c40f781ee0a3c054801301164fbc1fc86a705023d7c087870f1ee21fec18983a112fe05040a688bf1eb20874527410f8026022c1e38f6b1e3a0e147ae40f7a28e0a3a054c08b1eae03dcb3b92151f2608ec05440f780623e72070c5f11e3a13cc22482b527fa154419092ca81530b247d280e1093a12ac00980610d4e41142f88f9907d6120cb1e834a80fb11e435786b10d9655da009c07d0be209b4249801300ee1b64009870b04da124c03e943105aa02a40bf80f7038e0f8438683e3028502a603e801304da01e405486df0be2043ca188173242a0b54386822d04f214ec2b986d92b2509e690a86d90b2d08b617181b2821f043c054822d01ee06fc0099473047a230445792370e163f3a087c26d00fa41147e38279015203dc03e81c704da411424d810e84f309b403e904500261c2c809422d9f8609b403e8013286203dc05485f1208a1c2c16a914716f6) (q (ReplayFast.packedGroup 6 0x1660f881f50422016410bc4b5042e12d42578357096a12cc1e883ed096a043417184890e1605ec12f81f92c3e0a3c01d80a7060a0e6c0c88153065d097e0bd810d05c61224099825f0c4e0a3c0c8843709be090416d425f821a0b8c18282478662064210bc10d0d060b8a02cc4b503e2050c25a84b3095e08442aa821705c6017c24483d500b20f441ab951f10ea08b6147961f04b608768cd81f880b3122402f84b3096a00ec387821d07a2186c1fd82110aaa12bc25a84a100b225c4483825f0aea102210ec4b502f5085e25984b507aa004e00983d0842312d4258826c83eb12d4258826d096a173c18141f18962173425a826c810b12d404241d9acee550a0d2d39301060712051c48f01461c420c9c4b523ee2ceca9281b682e740f40b9904282db034407dc10d093e1ae4033816d01f6064c0d290032cd61c04805900120123ff40698fea834b1ac424f826b0faa1b74936870b2919064e25f81a481f705b439787230e661cc4395810d00ce12d407d416d82da0434a1884b50e1a402c936819303b22b0c5739215166617e400a87010e164ffc9bb86d921d259642cb83590a7211aa0ecc701021a05b4a18819302d20cfc0cdc4b5074e43a20c9c10d286249b425a849f00ce03f40cd94590bbe156ca12870d0e161b2c9ff8593008e402c1f196590a4626ac2de846a82db05b435694310e1607640c9900524da127c7fe8fd91fd659c4501418187c606020ecd43102da400c0ec86ad0aaa49b480484a91fb23ff41ad8fea83b31ab40c9c01923e905de9bb881707862cea0b9d0251fd20be47fd416d821a127c03384b501c605b4196943102ee05ca0a6c057029905de80184d70ad21cd4393810d24da12d438687010e16242c805880f044e596432385cd03260764265842d0426361c3c882ed05d617fc0bb41d985c2130c14c41939fc6476406b91f882ef0dbc029817709b505ce24f806702da0cb493690032392475c38687012016035c8fa416d82da50c4800416d8e161c040b69431021a127c25a924d002a43a41b78211050a3ffa0b6c49f00ce043425a80e30e0250c493682272cb205b4386900b02e60f8c7e281818306174c6bc4173821a127c60e808b0ad905b6086926d093e019c25a80e30e0250c420c870d0426402c11396590b6617fc2f283e3200640243fd8da91b06194c1e791a482ab0064816414daaa210ca086c10d02731c041e8412f80ce01a4171410da84e0434134823b0e16126c0688305032206fca3988c1115e05ec17c923704390436134830504d60cbc086821b021f1c2c0bd410d821a09ec0c8410d84760c0c0c883c9048e51ca009c013021a071c1dc810f0c26188488f828e821f043412a8311090e4c244b8924b28e60642086c14d0272043c009831109261a9c1978305051e04bc3e183c904b25394022813f12e225dc4bd819104da492c47a88cd04f612c40c9837d055604340de82bb042e07e41b681f4829b04e4188832f071253944b881810321043e087813984ca0c12087c0130622124c35386b90dbe0cbc182825929ca04fc31b897104da05ec492819107fe05b41ab40139e7e0c0c009946b03f2493c02280350926140c1888487021e0c54116837906e2035c0b9870f0569043e92780450926140c18884df021e0c4426f849300ee08ec92780450d4e0d2c8e583130c36034c0f8814c821f0d2c08740138712004c09c80930622047424986b903b20cbc0aa819083b305eca3281d904360c120ecd4651e7e0fe411383e718d505b621e83f6827351ac0fc401380263cfc1474013889e004c0b691cf02721c3c1c28387075a035c1ed41398622155c03183eb089e121c24985ff00ee1c3c266823b094204e49b887bb029905b60b694d70501004e13286370622121c00983c105920dec2ab844f09361c3c8e782d520160c6c8014013862215bc12c94e512e225dc9259241002651ac1ee8311090e113c24d870f239e0b4c1f58279060e4c140ec43118622124c210ce9b06090ee621a842086230c4400c9045051e120c053914706ad0c461888019208a0a3a188c01902f617c4249844f099a17c4237938f09ba0d2a13cc48704f2400c1c284a52a2d0b4e10e82d307720fb425283108843108c210843f087a2c6221fc30529f20a3a211c30502f653e4225828e88430bec0c842c18952155424387bb0ff616b44a5894112e6566419e40d389020fac06942838aaa173c16041f3850607cc04c863b01f5105e32980a4832f01a40cb440b807251fa0c5c4a5086e062a1d2cc5d0e06089a009c01307490d26009834884c3004c13043f9802643c21eec01317d90f6e00990de87ab004c7c443d180263e2a1e6c013219d0f1e00991048783004c86a43b98026435a1d6c01321a50e8600990dc8713004c7ba4387802643421c2c01321b50dee00990f886f3004c87d435780263e021a9c0131f050cbe0098f7c8643004c7524315802643b2189c01321d50c160098f788607004c7bb42e380263d5216ec01321950b56009910285a7004c88042c98026439215ac01322210abe009910e851f004c7bf42818026438a13cc013222509b60098f84845b004c884421d8026441a0fcc0131ee5076600990fe8323004c7bd417b80263e1a0b9c013221505b600990e0829b004c87b414380263e32087c01321dd03de0098ea281eb) (ReplayFast.packedGroup 6 0x44c38794150165044e0898ffd019e405424586a70dbe406438895eb2cb625c4aaf900c8227033c36f828f00ee58e405140ff8e1e028a067cfed019e01dc7fe87eb1d8e3b140d6870d2032564c06b84790abe15740f68fda819f09ec355828f00ee02143869131202240647d881d3216102fe4b9935d1b6502ce21a9013201a0bec7f640b1a96e4c6c0c340998ca63a4a043c28f009e015cb41407d80fa01dc7b1407d8bca40447d8801d00fa17f480c407d8926023492f8f9880ef023c00e405b811e3d8a029c08f005b0434171401d80463f3400e8fd30002124418184b500b61c347ea87fb0e163f3c0348327005a12a475b8eb3282a11247e482131f8e194c74985cd1f9601f4220805304ee1bb44c089172792013c1498a9f121236a41548e5a80a72cec92a8e1300a60a84b5a8e5a80b7132c016c001092200747e98303005a3f2438593cb1f9e194c02c402b89e600ac207402d86060004248802d279500067e8801d1fa6000421a84490886113c7e38fc907a63f3a000c01d1fa6008c7e886a71f9a0c0c25a927d1f9615540008f5b09264f2c2e585fd1faa1fec19f858c804700747e980231eb6016c7e594250bbe156c181848f096a09241f089ab02e208245af4023803a3f4c18184b5092623ec7d4807724be493474d8f3f04763e4400a8fc11f8e020492a814104ee3f0c96e88c31136485c7e5819704921b3426e83de803b0074181849324be3e443808fd11f861c147e7802327f63f2404383671f8d021e79f801c80471c147e7801d0926497c7c887011fa23f0c12186a9086a5424043401d9eb6111c04c801d060612d4011848f08821c047e88fc304861aa47e3803b20e61f3421a8fc90dde580a04cc01d00461c047e8848b1f86109c7c8803706e23c747e040239f961c047e8801d1f860c0c25a80231f9a05ac05f80cf01e9008e7e587011fa23f0c1818555004602c47e483ed09460262011c3031f96008c144827701061c047e88fc3048600743548eb71d663f1c924861b015e25dc1568fc124823e4438392cd29ba1392011c30301061c047e8867109163f0c121801d0d52019425a9289167649547e4816b002a008c1f68fcd094615545b3836505fe21d43e186130c3a466c7e28fc11f2252bc05994dc813307f404c401d8e023f440898f5b09163f0c00e8fc1007203fa0dac277015d044e00e8fc11f521c047e88fc3060612d4a358f91012600f479f8fc707d6120c31080af25da074207fc371088d00767d48fc30e023f4418184b5003a3f1407f8fc702263d6c1cb809902570cd412680790d521ef453380f5000a562a089c48d1d3503fe00e8fc501fe59dc7ad40ff8e023f442418fa91f860cd41268303096a0e5c01d957900f201c413b887b118a0136a3180fe803b1c047e882651eb600747e595b7009a3f1c01d8112809b3f2c3808fd104ca3d6c026811383e2033e3dd80998e0e3f52026c03704210076223848f01320c0c0348eb71d660134231801d03c655ca026cfa902263f0c3808fd1060609947ad824f09161aa475b8eb31f9a557c7e480cf10f6171c9248fc7087a0132067c30300ae3f0c3808fd104ca3d6c12784b508ee3e444e08293059a033a089cfc30e023f4418182651eb6093c35484b500d23adc759897110ea492423b8fc702263e4204cc25f1f8e0c0c1328f5b036a1f5c0fa87e9091e1ec47e187011fa2093c35484b500d23adc75982691f2202642148b430c22038c0958fcf0ae6186c21a952284d33f0c3808fd1049e1aa4217425f84ca3d6c0da87d703ea1ec47e187011fa2093c3548eb71d6618fc2178f9083eb09947ad8eb71d6600ec01b8fc70c7e3e420dac7b12b6e06d40f8cfc30e023f44127947a836b00ec01b82111f8d03d612786a92522299c4b8800724964d54997405b80b607c2028c051001616c202dc657060602fc000849101ea016c7e7964b280a3f2421a92f11f85016e38580019fa200047ea805b036907c61158fc680030c0c00081f10b9607d44ef8fc683eb195c02f848307d63f3425486a703e215540a4937110fa15e407a41f1836a3f547e686570aaa12a4245805f03e23f1c1f593410c361c3c7e741f19f9a07c43e087b7036a3f5432b848b00be07d4a90887523360846b0f8f9083eb0fec7588eb507da0fc41f78fc912fa10f448d84390bfa2ea20f8c6570aaa12a4245805f1b664dc4075897707d60fb47c892411f8e3f241c0857e836b3f3432b85550952122c353805f0f7605449b88f9107d6587c7e340018cae17ac181964b13be1c3c7e48fc700023f3a05fc1b5158e0782043c4491f8d016e35383030cae05447c88ac70cae1a9c8f6897b10fa25dc92087bb060606d47d480f5298e3f1c2e589de80b3132426585ff0be23f2c2fe8fd50bca3f3401684c5060601a419380591fa61fec7e484a30aaa30a4739805b1f8e021c7e8870b017e3f3c1138fc1043636a2043c555090e547c284405b890210dc7e7870b1fa21a9c04f834280b33f4c3fd8fc909460fb42aa83030c9a084c3858fd1090e1a9c373897f124a25044b9891f0a120cf4ab28bbd07fa3f1a016c5f10bfe3f2c2f28fcd0aaa17f47ea83030996172c15393fb251200bc3268fd304ee021a00fc05b04da172c02c844f114e15bc00f802c80b717343878682805b113c2b987050862016c28b802d2b79))) (q (ReplayFast.packedGroup 6 0x13cc070802b03f20c14113855d04360af425c86d91a75003e09c802d008a0cbc1c484a9001e0642022c04500f712d4b20405b9fd23f7418d8fd680b317e44694045828a0e2406882e307a2587c313826f03f20c141a981190912091a002c005202e0b44042900f008a02047fe4045808a404400290170e0e4064042900f0b9a016c16887bb0aaa0a3c02c84c70e023b1c762807b28ca00747b18c852c9a03ac03e8f98810b001480b828f010612d47638ec5010a00749c981c5051e021400e91311f62001480b870720320b4438084b51ffa3fb40ec8f63072e04aa042c005202e0a3c02c84cb098e1c1c80c8045202212d4034817f0ba20f3c0478f6300b651947fe83e302d23fb47d880c11771016e02c84cb000a405c38290130e023f6c9ff944f076101661478059010a01d400e8087113a016c0229011051e2dec0b481a0810f001480b870720320114808828f010a01d400e85d100b20f8c7fe83cb05a209643de87052026171c4a486bf106619fc2f88e4e810b001480b80591ffa0b448078081810225142e383231fd902060229011000a405c383901905a2121c0e582951ec651ac7cc4059800a405c383901905a20114808828f1d8e3b1402c900f090e1eec03d801d2c9a01f47cc808112ee49045828133023a3d8c60e8fb08103001480b82d10e0e40643dd84872a1a3fb203ec3d72b2901ee00290170e0a404c383901905a21c040229011011e3d8c132946b1fb606a47cc825502521b3a02cc28f00ea016400e4075896a2cca02cc0590be215ca02cc005202e123c14784b500d2038c379808f24aa0cfc7b14045800a405c2698ec51d8e0a3c002901700b23ff403d900f008a405403a801d011e3d8c13288fb1f621c1406e8a9309a901ee25a8069091e118c2ef855b284a1acc37885bf0de649542908021258501d6147816f000a405c04180591ffa011480a84b51d8e3b14042816326ae17b49c98363201e00541b094810f763fb492780c901ea3d8a02cc005202e0a3c1a7870700b2058c2f693931705016600290170e0e011402c900f20324054147801d0ba602a447d8b5a80b3001480b8707069e01141478069091e04ea022c0050e02405a002c28f008a0064002805911f63ec403a90151fda09ec074870d203101d60228019000a0a3c02c88fb1f62155c031848729ca25c4a8f964b2019016602c8f6309260a3c002804500324044254807b202a1a9c12c848729ca04fc4b8801d0bfe30749e58fb100ea048c0e6407b800a0a3c02c8f6324da3f6c128901109260d3c02280190dbe12d4034870b0e1a404c1139019064e086c3df85cd0ff6353c6d68b2b1b4101ce3fd8d8280b301dc02c9015000a011400c86df051e1c3480c80732022072c2e687fb059d01ce38684910115016602280190912017c002828f29ca18a44b88009006e023ca908f99003a404456c94131f620c048064005808a006436f828f096a01a4002849102da3d8c244805900e640442aa84cb0e1a406419385cd0ff6303418f8fec80e71244386828f0dbe3d8c047808b00390166248870b0e1a016480889cb00ed016680c828f096a13342e580450032155402c92892c06501c13b80a080b3404c36f900d0ca6023c02c40059ffa011400c9015000a01f4808807b1ec6017c12d8073011e0074040897110ea56748cd90191f320f649414081808a006424386a7051e24945b3900d2512580c13b834680f7011400c8ffd000a01f480885550952405424386df051e09947ed8fed2aa601ec0c4407d851e12d40408f63092623ec8e7807d099902060228019202a121c35386df051e12d402f80810ae602cc7d88557011e0074a4e941324a209dc80687f9094a027c9f240818bda3252002c4cb000901ce2ff8076800b011400c9015090e3ff41478073202212a42aa80051f6201d40ab801d0b9e016c7fe80450032124c92f82651fda3e647ed81291476062203ac4350d4e0a3c25a8b3b1382020413b900d009e16c43298074800b011400c8555086a121c14784b500c600140a08081010e01d62279012800b03e403180450032155425484870d4e01d47b1825b040645e443a947d000a002427c40758952011400c84870d4e0994a358fdb1f3200f408e923922f200441f688ab201a0d14222901280e710d480a804500321b7c14784b501663ec42ab80731ec60994a358fdb1f32047404980cf0282040444e80752c961c3c432900d2026194c05e40cfa8d63e6414782651fb6011400c84b513820204806804f07da12944338fec816752dc0b58187077e2cec0a5828c80e70a3c0b78ec71d8a023c00e816302960d8c0db40458dbe123c0598f6300e640440228ffd01f60f843f18074808b011414780b31ec62dec7cc80732022021400e8111091e065c35294250ab6177c049834f0792033c7ed926d202a3fb41aa827b066a4f1c0f581410f6226acab940cf851e01cc8088085003a0f2402280b31ec62dec7cc811104a20af40cf8fec80e73fb4039834f008a02cc7b18b7b1f32510c7ed926d03b101ce2cf804501f20a3c0598f63091e1b7c7fe80fb04ca3fb49268fdb002a035c0cd80ff2031011614780b31ec63ec447d807302d2404402283f31fb63fb406b901881670a3c0598fb1226201da059c28f016640440428076816701dc0679015091e0a3c25a85f91666) (q (ReplayFast.packedGroup 6 0x23c7e4402786ae110c26c401780aa08ac023810d05c65a1c0238701002e01541e84017896217b40238491099a10d4385805d004e005c02a810d05c61224a0a808b02f607e4190835724de03c42768653060a08540c880a5065d022e023870b00aa05ec02a890f130e0d5c1ff8190804f0154023810f00aa011c24885ed004e01fea0a8356804f005c25885ed008e1244266843524c22434920890f10ca261c02a810d05c652f4152829b0e021c34099848907a21a0c2528653004d011e023805500fe022c1718ad90456005c1ea825b2d0e02b4488887d043902b60bd861b231607e2023c05500fe022c171804707a9022e2498502808f005c03f8ad904560154036825b008e0b748cd887b0b8e02b2023cad900aa011c04581f9002e121c02a84df05e61a0a045c05513360f42023c6df0e1e17b42b384b102b6011c2e2407f80aa0e2402a807f28d60b8c05a825b002e0484115828f007651f443b926901e2022c0bd861b027a4f64a01843506e60d5a045c05500c6005c2ab807f016a51ac171812104b608ac147803b28fa21d407b84890862022a05ac05507a901fe02a807f07a902b602a82e304b608ac00b870f056a567438282ae80ff01540fc8017090e155c1158055023a001426f803f015a05ec13e861b0f8601fa056c05d002e0474243855700c6015422791cf05c6096c118947d003e21d4045c70506ae547c1e8407f88120a444878907121a171c913888924824c1c0564047a636042a013c4690d11005e00b808b00aa009c171849d062e04340ec4027802e015401383d5008e1c3c0bd4047804e022c00b848f062e308402a832f04ea11fc0fc800502620afc022c70707a1009e3868017811601542ad85e3002e04bc171810d271e12742cc9215239e04ec1c69540802f015403f825b284a12c4023806b002e009c022855b0bc62afc036817f0b3e564ca41875d0a7203641d58adf142e2bac33680dd04c21fbc62c879d28da09fc0af81652aae02d206ec34f07162b2c18787450586235c4ab85d481b3509402394830bc65502023c48f13960364258848f0ab6011c2f180e50b7d036624780d8808f178c24789cb0962156c02380d98a424b7a066c03b000901fe02a83d5008b011402a8190808b0114a1d807f072201540668701078e283c1d040cd8962178c2ad8abf01fa035203fc48f096201fc15183bd28d9011636f943b0962178c2ad8abf00aa017413a81950e16033406a80d907b60f34022900a81b303640bc893324ce10ea06ac19500ba123c258855b01c606140ce40cd8ab6178c55f806b163d022e1a98055a93a17b402a80cd02c603541db808a81ab03340b184bf043e0daa02ac1630bde54ec25f805500ba508406e947701a90376297857281ab058c8fb935e80ab4d5c2f781630b862024066949d00aa0a32067c32517c20b12066c0cd08ce058c25f87070bda4f2ca4e8deb0a5e06ca066c5e902c626d2064c14304da1fec1e840a988f24ec40ab80210211004e009809e810f1ae4043800501a21c04386808502fe587c11580b3179202a40478f56815302345cb40a1810e00140478f3f1ed9021e043870b0e0a1c3c820903f010a02842f29033011a023c0ee8fa281430f549e584930179021e04380a100a60f52050c17f096a0284248870d0e024f2c054940524fa05540648437207a40ec81880d31fe903268119025203a034c7f740a185720e3c8104087810e028438680bc8143021c05080c1811e0b8a050c087014202f60478f6c814312d40bf8491279602a405080b3925e3dc2050c701042612d40bf83cf014203b41f28329064a02cc0478f6a816712449e58701096a01a46c386c90da6038c22b85b3011e3dbc7b286531cde206c73940a19ca2023c7b58f6f0ca63d92043c493013e4f2c2fe8086813f04341ea40878926019c1fd808502fe12d40439041079e027ca32900707c63fdc06083c4813f40e41fd822707ce4f847f2861f1b09021e0bf80fb069e04541e483e3196902160bf8389096a02140028087011e3d6424993cb0152027c7dd870b0e1a49b407d8fb9080a3eac113821b0199027e0428005010e023c7ac817f071212d424993cb01523ecc2e5809f0e0a1c3c7de8fbf0d4e12941e780a1280a49f47db8fb505821fec3dd841b105e1b9c49289bc814353e474d8faa813f02140028087011e3d640bf8389096a124c9e580a91f72101404f8fb501661c1c05040b3880a3ee47d983d31f7902a602b89c1280e571c06a81e8810f113c7dc84431f66021400280871f6a12040478f5901523eec380926d1f7a029c7d540a9889e3ee40478f5908863ecc21a80a90e0e3ef417d8fac8153021c7da8435010a0014050d46b0769021e21a80871f76027c2278fb8813f0214002808f1eb22dec7c7803f0e5a3eb2043c085000a05fc0478f5924da2dec07d870d28623eac7c783c907c60af42278fb9044e187c10d8d65256235ea042c0871f7602147df83890892587c115927d1f1e3edc7da81290aaa023c3dd837f1eb1021e068808f1eb102162fe89df071102061ca94c31ec1003e03d800f045609b2022c335026200dc13d834106ee55e2007c00f00f601145598352808b01ecb2084b307a2189c18282170057035c0c8400f80f6003c1a98633001e0d4c2fc802d008a0cbc12b80f7092e05ec224961f0c4e) (ReplayFast.packedGroup 6 0x94c0578087090a00ec2fc859709ba0b6c201890f118a51cc125866d1f2902d604380b50406055403a85f9029e165a05ac253001e0014242824506623fd2057c4b50143055c9d88b3b043e00841dd8106810f003c00280170476124400983d11ede40d4821903b096a17fc9e5843501424024ae2815508820e5c04340a180263dbc24282671ff257f47f34087801e001400b9035010e05547de83d1096a004c7b7823b009a402401f8ff8810f004c7b7823b2b8a080c804824504ce3f9a035c701002600745cb801d0e021b3403580870922004c03b812f05c63da425a87fb0ba20c9c05084cb19c5028638587010d9a1b5c0358087002601dc7b487fb092204bc17184b5064e3dac65d83e301da099c66483e5044e0ca495240878922004c0a18f71208640dc25a808702aa11047df892f00263dc40a1823b001e01d42fc8005086a00ec24282db00e2137443d95ff118a402c1a08ffa810f004c7b8823b0912021c007800507d600ec0388875260a3fea043c013016501ae00980170166124436c83e1002e008c24886cd00d6021c265870102aa174c050406b80d60ea2050c017004612c4380870b0922004c2668435011e3dac7b780a104ce3d7c0fd8f5d05f2001421e8f6481430f8c65c409f802e008c04f8155025a01b204fc491032e1b441f0406d80260b8c00b8023025201b47ab405380a6007204ec069096a038a036c013022e2b1c7ac40678ff6026202dc5f1035d01363f584b50e1a01a424880170bf201d419380ad2bfd00fe01d848500e255e443d887504ee2314913804c802b518400040138026127474d8014804b1c140bd401580262dec00a83051f26411493e9639000a10d47f1803f004a3f943968fd6804b005400983052c723f8c93e8435228e3f740b6870101963f9a009c015002649b4012870d1fd10096009926d002a1c2c7f18fdf01a200142408025003a05b41e487bf0ba651ac7c984df007e0cdc0c781ab128a19fc1d94013802a004cb3b8fe51fbe016c002925b089208ac58a808b047612647f0861308ca3fa202dc0152cee3f94012849324be3e4c02d8fe70e0e134423d405b807e00747ef812900b63f8cac7840d08f659947ee405b889e1c3ca028fe91fc21eec183831d080d015681f87072081004e012801d092600541ea8353060a004ca3292710e0e0644197818304761fdc1f1963502861aa42e9813f1cae179413640258926005421080250936124c92f801528c23044002844f1d363f947c98fdd1fc600fc3e68fd6804b126c00b801500da00b493680d10e1a1c0460e8fdf1fc200147f394bf0902016a00ac015208a009404f8055096a3b7476d8015038e0274000921515ce17e40b080670106072204ec09d00cf0154012903f000a0054033809f038e451cb1c93ff289e408410990390ca6086c30f8da2813b001400a802500aa019c5bd8fa31dba3b6c0e381ef0e0a4ffca278fbb2072044410d861f18d5019e93e809e804b005424e802500ce004c25993aa80cf009493e8014804b10d4033809d000a120c21a923d121e53f44328621004a015422781c707ce09543838ffb1fea086ca7d868b0996037c3d88e9d10363a4204ed04500290096227843502f6009424195fd0321019e79f8005090648f4a7c890f29fa3fe200ac01500cd009679f8004802b005400e8055004a3cfc0028481013a028421a844f207257f47fb409d80aa00540128f3f000a027c00e849324be23ec7d19033050640e4382839f207d009679f848704aa00143108025086a48f4a7c890f0b8e539c9098ffb007b1c1c7fc4025800a1884249925f007a12d400a801d00aa071c26685cb0bfa027438293fb044e0f9c01284df1f424fcc7cd84371b090096310825526760094487845f0b8e0adc9098fa6813b188404e8fa52aea08bc821409d8c42095435394d723963e52045c5fd13bd00f600984870926497c0fc803d0e0a06441b8817a802b0154a358067002a0f540fc84871e7e064400284df06a10056a35849300aa12d460e80151f463eec79f80051392050444b96372771005660e84b528d6124c9278f3f002a00144e492550c42050413b808b013a1c1c30193cb015e10d4a7c8ff8813b3efc9088fa68117188412a9213015e25d47ca92690469019e02a902b06a612d479f924f000a3fc400a81b524a90156036802d01a201540b6834f093e01b4016806701162dec25a870d02d23eb47ca8ffb0236027400b921515ce2ccc2fc82df0db2165c056c53905b1027600e870100da00b45bd870d02da0d3c0b48ffb1f2a3eb475e8ff9011a0a1c7f9408b81a20014380815502da022ca358f94811702743858ff480ab03ec00280ad0e020154385849f02aa02d4042808b00c2007205ac49f183a497c47d801d016a40ec818839d1f4102d624081bf04a24d3c21b809d086a554c7cd40ad800a03ec02a8701066a12d438581bf04a20554091818d115623c491b845b0e1a40f202ac4b50e1601740df8251069e071c1f5870d24fa2dec0b491470e0205cc21a82870796022c02a934f20620c6481d4055866a06fc128845308aa08dc46088af246e01547d0408b9f663ee417c8fbc80ab0af408d8335034e56ea023c017011e008a013c0270bca592c33880171f92011c7b280d124da03ec3868fdd044e0d3c812821b0301011e013964b002e)))) (q (q (ReplayFast.packedGroup 6 0x4c5e44041801e0074009870d00820f3c05940418e1a00ac01f8041001e007400982e3096a3dc43808f6f1d4204bc24880d50be23da419385d10ff639641068df28083004c01f82e3096a1c3474f8ea1025e1c04015823b047e3d840f98f5700263dc47b78ea1025e003c00e80d509d63da40468084807f003c03b402b801e00740158013011e3d72016c6ab04f6194c028400f8e0200fc007870d0285003e01f8191007e00b42578357001e0014020832f07a21c2c026817a805b00fc1e8800f000a00b4242803b00820cbc00b826d06420fac0c8815302aa17e418f855905e20e22026c437082d00fe2488041002e1c0460880610e1610d401f9003206a407406280a51fe500fe25a87010e1a01a42488017064e17fc030870b182210d4109804d001e0014020804f02aa44c418594c300a6402c36d8fbf007e3fea029c041096a1c0438680690922005c19385ff00c21c2c6088435042601340078005009e0554898830b2986121401d805304ae01c443d8875130e244c02c8ff9007e3ef202cc4a90ff607547f78fad1fea3e542ac850b083a169c03340539ffe40247d7855906363faa027c04f0b9a0a2c8028fff00ce4022027c03b07d6402c82181531ff5013602080131ede3d847b28f6b0ca602947af4041802e01040268f9f00563f847698ed504da01a425a88b3204e1c342488701064e40dc0098f69182217fc18481ff2a6a1b4c10180ac809b010400b802b1fc23b4c76a800f04da22cc8138701206a001424880610e16407481881db0316013c9d88fb680830d3c00984910e1a010404f805908f215742af870100a657cc0f2943f1d420c847728eaf009a04642718eaa80a7010424880590e02154c386800f000a0fac01580131eba3fa47f38485063e3f5a020c70d0922005c0158041060a3fa47ef8069096a1c042e683271fce1fec3858fe7060a3f8c2ff80611fba084c04c40418e02014c3d8870d001e0014248801700260554531805b0b9a1c2c02086d3182217fc0308309086a084c174884b2aea137c3fd8f9b01323e8202dc70d2086055402986d30e1a099c00780051ff612a40098f710aaa12041f5827b04821aac4c791c510ea06f48cd960d1f4d014e133870d001e0014248801300b61c0436e949502aa1a943858481008202a40368f711ff6410c01d805280db0e8c0aa85cd00d6080c03685cd0aaa12041f584a90ff6034c48f858d1fea2454027805727923fba035c01300d63dba02dc70d001e0014009870102aa016c7b78f7100d7034c7af405b8e1a1c042488017001e00140aa804100d212d419386c9013a017431d862f0c26099c02d806b02ae4a6c8fb8b3b05fa0a32035c5cd0aaa080c148806b00db3fe42ff8241190501ae3fd80d31f2a0b3464683990536031c64f405b807612047728ffb20864a6c029c241131e080c9d9404182860f44069819080571c2c3868041038e004c0158f711ece014c00b802300da174c113820b079e01ac2f28d47047a3d7a029c01300563dc47b48701014e3dba015c07300b6050c015805b002e014a02dc047008201cc00c848900b60cc436f81c7044e12d42488069064e3fec7f98ff50ff6173410d8da10996023c6c694b5003901ce01c804104a61c041e881552076122402d807110ee49a403b83d10922003c002861f296a0bd202dc12d01420072020c013008200743808b970e1a010400e808f002601cc7b087eb1d4201740438491016a11e435886af00b502d60098f71032e3da4053c0d71ebd021e02980418922005c007800507d6029c02c85530e020104016826d07a212142548189032101060e38491014e016423782270e0217e4aff84dd0abe1fac0078005002e004c386807502ee14e421a80871ed63dbc7b4820b1ee201043fd8dad104e0b82043c075086a071c1138701010d029e03981c700260cbc7b0870100ea10d41138087810e02d204fc5f9226257a419740738e1a1c0404f814300e60f44047801d002e00ae015826c813f01cc0538005001e01da039c01305c61c0400980a7000a003c00e834f038e089c1058251079201cc7b4870d07c634fc04f806a80e7004c7b7820b044e003c25a80690922167c3868f71064e0f8c03940a7869e071c00980a71ed603443808227041609447b780dd1eca004c3808f6f1ed212d4034849100c21c3400e83e303063dc4193807281bb187c32984370d0e25b44b588ad12262efc91b40d1814e1c04b2580131ede3dac7b282f91ebd029e248848501a201dc00b8701206a018405340d1890a071c380822701ba034403b40dd886a124406cc08f18220072053c1c70026141411387010922005c05394b501a3021c06880b51222055443e83f481a31c340e382270e02021c93780b5207a09740aa40a7a062029c80e40cb9ff609747f940a1896a1c040508202816b1c342488069002e12d41938253001e001403a9131086a02d41cb866d019640240818fa48197094c242803b00be0fac065821b0c3e49bc6a48d4f12de49a436486e10dc6248407140cba00a040c7d040b580ea10d4386849100d2005c25a8327001e0014122903b206240f43fd8c8c810f1c34129800f000a005c380870b015e1b3436c80b5010e050406880cb02a90346242803b040601c41228875206240f449184a909cd032e38587010e1a1b3436c800f000a) (q (ReplayFast.packedGroup 6 0x137489880751f6610d42ac8063000a0fac20f4063802e013c80e8357009a44c47d9855900ea002c810802720461a9c011825b09161374280844b1f36028c01b866d00860b5c7ff8a6710ee0d740e7404f8046013401384dd0016013c0008063086a10f42228005019a028c61082db00da01cc098839722620c841e8843f013607e2039d0092b564012036c023009a002c1ea900722620e5a031d4470099016e9d78388809f023c011c04d00260bdc009804d09ee13cc00282e905c6009c7b7800b1eda1034011404d80260134002804f00b6587c7ab405b8026013c0138f6f09ba05540058f6d00b6007400b8f690b9e155424382e3009a00140948581128a24fc4c389230892018c7b283ed010d018e25482850676193413b95488007121c00180092a41016e009804f05c6013403d8004809f002c0138155009e04b4000804d000a1234a3084fb00b5013e03b804d000a1234005804f28c20f52027c04f004e0554244805f009a001424684dd002e1a9c12d946109f6112402e826d045a07e42aa887510f22694a8f92410c260d5c2c08c01003e0d22027c027009a0014246800b07a200560478014809b009c0aa84dd002e002c0098481009a40fc81a8f6f0076096c0478001009e500c038861b10f240ec92083690449013e1e880131ede0554099820300b23e92026c02702aa002c009804d1eda0f5402780730026002c0268f6d008e013c0138155002e002c02690330aaa0f5425a806900263db401d8edd1db6120426e82db280601c4047887510f20004913924100b217fc07885811f761734820870f284240e415c81410c3e40849ea8fe500ae0a149448091009255749d0404f8016013401381551f46573c009800b1eda005c819805f09020fac4fb8875008e466a026c02702aa137400b80130d4e013c03682e9009a004c03682e9009e1a9c0138155002e3da47ab84a900c600741ce8f5e80c7004c17184b500ba009c0aa84dd0bfe018c7ac81570325018e00b80131ed2155475082e309020fac03194bb012648e42308885015605043dd80db28423dc2036c04f0d4e13740138155002e002c009806d1ed2155425484131ec2025400082e3004e055400b80131ed2155424083eb09ba01647ac806308c21eec14b8f70812b005c0098f6909020fac919893f010f4c147af406d809e1a9c26e802702aa005c01d804d84b6013415f8a6720621eec3879036809f009c0aa80170016004c036804f1ed209b4039c12d04060164000406d804e0554005801300b6019c7ab8129023a00040578f5880cf055402d8203015e078202dc01305c604cc0fc404f8952009c0aa855509ba0d2c24083eb0016004c027832101ee0b8c182805f0076096c314812d04064d041978001012e184c30d809522ee07040bd404f8952009c0aa85550d4e12041f58013009e3d7c035824305fe3dc430d850c80b312d410793b102ae5852027c02702aa12041f584dd0016017c01d812d040627dc0008907252a100c23394b4809b155425486a70916017c1f5803b02925484230887d120e01c435d84088063081c0ab80ee804f1c1c01384dd001612cc02e803107aa0c840a1825b009a0d4c24784f30e0a13dc27a84e9000a05ec0fc8b430c3611043369402809b002c1ea825b002e09b419e84ff128e21f4116861b004900c6013803100ed011e005824104b63fda018c05d0966009c9c996410bfe020c3828005019a01449af803102ae06ca018c705096659040028027019a014426e8031091e013c1008207009a011c21a805700a70ac4944943527450146a62803e809f12cc04185ff272601744684047890a002c16d80712806569443d85c7008e0ae481040478c361aa481e91ed205100c601384b32c820014242800b019a1c1404185ff272601a402e84dd0026018401594b50806244443e803f2c9a011c026807d07ae0c34018823b058e1c22026c201040e0b6a023c4dd09ee07141008030807f002c76e8ed91d9a1f3475f4031890a0b6c02194c31d562342013c4dd002e002c0098f6d1ed2009c7b384870e0e3dc4018833c804f009c01f40318f7625142e38510804f005c0098f69004e3d9c2aa800b1eda120c1f582e300622f347b284a30e1e3dc43dd83ae8063004c0138f6700163db426e8f6b0c36117400980171ed2002c7b684ff04863d7a013c01300163db424184dd0e0a13dc7b582e90c3654b42044021888a554a00bc013008e0b8c026964b04563d940028f5f00423dbc00b80311ece008eb1c8f6a8043013411580050906004c02382e32c963d9474f8ea109621c140418f6b0c3610dc98387cd15fa57f44ba82e904ee3d749348b3b21d21004977802109ba03ca00bc013008e0b8c00b80232c963d941f6822b000a17940268f6f0d4e12940188f6b0e1e3dc405880271eb1013600b80230016004c05e4041889249f201fc4f3000900ae172834c804f018c20a400f8e1e3fea005c00f003a002c009808f1ebd002e01580130e161c04026804f007e3dac13d86ab0082055403280130c4e009c00283ed094a194c1ff8437090216c49a5897f0016154c2ab88bf120608e47ac926106664bac7ab404f801e0074380804e809b003c00e870100262e5c026862700090136020800f003a1c040aa8013009a034c047870d1ee10136007804d0039013e0098b96809b) (ReplayFast.packedGroup 6 0x3340298fe70092010c7de8017206a122c43a955f0042408a029c621006500fe004804d006a008c00b803f00a601f431b8f9f1f261c3c06b8fa680a7009c03b800507d6009c004804d0916123c023805f0046005c2fc965b26e612a4252901c807f009c2458035091e011c02f84b50046005c0058ff31f2a12a452f8005019a0fac01986211fae01240218fad0ab24dc43d8808f2b120002019c027008e01848344009809a009c2458035008e017c00b803f00123fcc7ca8ff5095200cc00283eb0c3613bc9a04033806a3e5400b8ff3004e122c2478047096a008c8cc963b084a184c7f78fad072600ca004c02700ee00fc029800905f609ec013804706be0014026848b002e002c0099131014658fc1398fff203a3ecc1cb84a91432068a004c03f009a009c2458035091e011c02f8023002e002c8188fa104f612a4047800100b217e40518fb9200a4dcc004957880c310d40314053886a49f201fc0271ff240ec01f8005019a1f348a39022807f00d47d28017206a0134013848b091e011c25a8023233258ec30990230d8225c4212955f1f7900d601f927d2c72451c21a802d006a01363539366806b00fcb1c914724fa10d42f8848f005a009c0208005090a0fac0268037008e017c01190690c3600d481d402d804e002c7fb903f207200b4810403f807e00be017801c807f1c1402685f100ba009c01b848f008e12d403480170016004c383946127260184041800500de014c242803f0cb659340e2814105de09cc4d195d91a1501360138037002e002c8198ff309160134382903106e23f8478e80050e5a186c21a90c500ea049400e404d802e002c8198027006e123c0239035005e0004898807528c258e421a80a3009a0012029c5f92262123c013804700be008c0058fb31f5a3eec1f684a30d52122c9b9402f811e009e00b80131ed2014c7b88023004e01ac7b3942b003a00bc7ab83f31eb22d1c44e85c700163db47af870f1ed64c1c020800480d7004c0298f71005e3d5c0058f6d1ebe1aa4121870f01163dac23e800480cb59040024053802600bc7ab800b1eda3d7c354824300ca005c7b480531ece121c3dd91ed12e225dc5b392411eca2c1402b8129023a00049d88f5880a7014c03a8435091e004c0178f5700163db47af86a904865184b1c80052a123daa029c013005e3d5c0058f6d1ebe1aa412180171ed200740298f59011a2d1c7b7889d0b8e1c147b5804124920012029c48f00465862013c013005e3d5c0058f5f04e63d840138f710796014c0359131003a0f8c09381e680d7004c7b08f57002e3da40058f6d1eb202042ac8093066a04145bb81f680a7004c7b0800b1eda3dc43de8243002e3da47b387f7090e155409a85cd15e21144173402780a6004c0358f59001600bc7ab8f6d1ebe1aa412184b50046123c2fb84410c7a1e7c38780271ed6001417495090f9a10d43838f650c1e580a029c01300d63d647b0800b04e63db47af8243002e3da47b384870aaa1f0c029801d0b9e051a029c01300163db47af824300ca005c7b4815713823d941f684a326e2014a035c0131ec200bc7ab8f5f002e3da42ac8093066a046c082889d118a0d04029c7071edd010e8d180e6805f004c0058f6d1ebe1aa41218065002e3da4b0f8005090600bc7b3805300ae3d945b38971249247b4021402f8026002c7b6961f000a120c1f58f5f0d52090c03280171ed2008c24785f1005e3dbc01ac4a926e500be00984e11eb217c4247800b1eda587c00284831ebe00d435480171ed23a843828f6b260e25c4913955f1eca110c0178515286a01840ba801d29723d82029c01300163db4b0f800509060fac7af86a900ca005c7b4806b1ed64c1c4b8952116ce3dbc7b2844300a501ae00b80131ed2587c002870500d60fa201ac01300163db401a804900963d74002848329ae0dc47b787051ed501f6246844b0096104203dc07d2c9901ce5b39030802b002c00a40198402017c24680190dbe008c00b86a700e6460480184a900f64664b1d86131ffe0fb4b24407b8402123401180671f2e26943098e1880e7080400c961f00e6000e3e186a7091218a4361800312e101ce00b833880db12041f5801710f621d42e3952129ca400a02dc48307f6005c0098155206a40247b7825905161f0c09b80cd208601c443d85c70e1e40ec30d86be809f002c588404d86be1a9c24283eb002e40c47dc80732a9e047c43a826280870fa47b540298bee4fe2013c5610929008e0278023009a009c26e80170016123c0368005019a1214021825b00f650b416d8907011e00042fc805b2262070c014903526ce557a014d42d120e121402f80292a3e1ec42a9859880b70134005802300da001426e804304b601ec04780010bf250b44838485019a123c0278027002e09b41e886a70052557c3d8805a80f7008c021825b00da0014242804d091e013c1f68027002e10dc03d826d07a205ec25186a70be213dc0fc81990712158405f897f0e1e03240ea819080f710d401180630099010e011806d000a121400580cd009a123c26e83d50086100c21a80d88087002c02684f71f460f54011806d000a1214488887d008e010a036c4f30099010e011804d0016010cada91310001018e03a8076809f008c03b800b009e408401390230d4e005c80e84a90046122c1ab805f009a))) (q (ReplayFast.packedGroup 6 0x1c1ea86a900260b8c12d848b002e09b401180090002003c1a9848f0bf24d942cb83890f621b0c4b8955f00fd003e005800707aa003c0a1800900021aa400982e304b6017c245801704da15548f6815112e225dc0fc8b67248200441ab8307000a080c4c780b907a1003e00580090002001c1ea86a900260b8c12d805f0916005c136802328560d4c00781f9233621d45b38357095e0194003801305c6002c1ea848b00be005c136825b233621d45b3835710f6171c2aa80f70186492400f817a801f002c004800107b2001c011942b06a6003c00b826d0aaa004c17183d5091652bc008830504e20014066837103ae30cc0bd400f802e001c136855500160f54354801305c6096c2458203001e07e40088005019a0fac038838310f612a42e383d124920092008c007002e09b400982e300160f54011848d2c7646641ab86130029003e009800705c60e24005800107aa096c02f848b002e09b48cd80930cb621d40a08b6706ae004c00382e300160f5412d919b10ee221c30181b90976036c25e80048013001c00980c0800f001c0078009004e01dc25a80592c02055c077964c8013001c013801d0912003c023805f002e002c3ba872b0ee23b74a628ed51d7e1aa47668b6712e247b40478ee50002180c0ab820f036e02246854007804e0074244804700be005c0058203297e002476e94c51daa3afc3548ecd07da128c5b38383125225c400388c723da261477287071dc1002600e8017004e080c007800b00223fcc7d680091fd6023c00080190b9a0a5c7fd40199d7a002c7fb80171fe600740078027008e008c00c8ffb0f761b3ca65861316e6001200cc60307b206dc65c81bb02c20aa4150862b18d2081464b4009804e01dc0088027003a080c0058ff7069e00647fc801304e63af400b8ff3001e002402393932c9a020c32282ef00363fec3fb80cb0d9e033c7eb86132999006e0058ff7003200f2008c027003a080c2448047002e002c008801b20663eec80383350656088c02a401b801e587c0088027003a080c00c80210d52005ca5f8489001e011c011800b0026001406683eb00e20e0c43d88750b8e231491380290f8602ec362817d010a3ab430d8fab0002006c7dc4029802e400c25193071ffe2f348024019804e00742448009008e017c00c8005019a01b40384021801e0024011805b000a123402584490821004600e80270406003c011802f002254d40078027003a122400580211db63f94198807b207d0086007802700421aa40138047001e004c005827114320074244805f10f621d443c88c516ce54849208307005253b47f38eb900f500a601380470026002c138827725124094811829f07490046013801d0406005c005903300523f84205801110f500a6007802f004654d2008c017001640cc013801d091200e4a7e801100090086a3f961f0199007600480130016008c0078ecf1da2055400e902b000a008443d85c70982009c2458ff129fa3f7c38e801b8432012403d93932c9a09cc31582210596006a010c00b004e007406680091fe205547688ecf2056003c25a801328fe1c7403d80312c990076005800920563fc435480270916005c813800f008e017c0118013091a4664b1d861320361b041f684a312e252ec4708fb50aa64a5438e401587da128c2154011802e1234011837129ce40c4309844b081d003e0078005091a0054013400f8012009c023801700160fac242800f206640ac7fb8fa30aaa466c06188750b9a4c1402a400f803a0024007870502a9003e00e8011004e011c00b8133233621e492080211fe60c1c0074021804e0044023919b10f24904a5e843510ea04cc26f801d090a0fac02f86a90e1e00844fb830716ce409432e90428043005c1799036803b004401384850012011c00b802900420074ada887b10f2171c92093072052536c81840298012009c0238ff12c523fd2010c011004e00ec2428009008e1aa4010807110f621d443b85c7244e49a4015802900ae27049d88141260e40a490b8fb88057009c242800900be005c9ec8073205100a6983901e80430044013803b001204cc336902902ae1f344e0901a8023009c01d8009008e002c7ce8f950d5200447d087cd24923e6c4bd805710fa023ca3f80012762080a008c705002e3e7c0048f9d0aaa3e54013803b090a0fac0338fa509520e0a004c027008203340028021006a00447ca86a9001200cc30d81b08023009c03b8011005a12d4004805d1d7e0692008c05d00ea10d400480830e0a4e4c0168021004e011c01186a900220014066805129d256a2008c0230bf2165c3d880270042122ca86897124961aa4247802d0b2a154c0348029096a005c004939300de44c4015805d26c6020c382804700be004c8cc963b22721bf413b920f046600440de88e1007e02dc76684a31da900fe04182b32c9a08a49468eba805b008c0058009004e01dc04184b50e0e123c03485f92726165c02e815d0fde1c843af829c8043002401a802700163e8c047870704960002004c00b0012009c25a8023011e00042fc80750b2e10d4027870f06ea00b4297814c801300d42478027096a008c005804d001200fc7fc8fa514be001406680531fce012402180330c260084a3f808f072e000480481df00e9008601f8023096a123c01a8fa5009a002452f8005004e) (q (ReplayFast.packedGroup 3 0xd4c0018143089a072a001c00b000e00141a98001065e0f5400982e304b6005c1368003008900160038001065e002c1ea86a900260b8c24580f70642008c00481f9006e056443d85c702ce050c2fb800d000a003c0bd837126ea0c12007c013000e0b8c00583d504b6122c011844b0e0a200c5c583d0801b001c00583d500260b8c3548001065e00240fc8167028617dc0ac887b0b8e21d4247825b0916005c136802307d649240bd800d29764d941c4400d802e001c13684a90e0a0f42004c48f000e0004197801305c6002c1ea825b002e09b40118acf07120e5c2ac8335002201e408280cd001a55bc13140018016) (ReplayFast.packedGroup 0 0x70322004c00382e300160f5412d801704da1aa4000832f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42880 : (runProg 6 (evenMask 217) (s42880,get4 s42880 0) p42880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3910 := (m.poolC true [19] [4, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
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
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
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
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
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
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4705 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h8 h24 h68 h78 h85 h88 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s42880 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3232,(R (R Z6833 u4 4) u68 68),(R u1 Z3 1)⟩,⟨(R u27 Z954 27),Z4104,Z7755,(R u27 Z954 27)⟩,⟨Z1733,Z4662,Z1733,Z1733⟩,⟨(R u108 Z2480 108),Z5525,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R Z348 u72 72),Z3388,Z6944,(R Z348 u72 72)⟩,⟨(R u24 Z1158 24),Z4236,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z1910 37),(R Z5094 u78 78),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2662,Z5814,Z2662,Z2662⟩⟩,⟨⟨Z640,Z3616,Z7118,Z640⟩,⟨(R u91 Z1391 91),Z4378,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2161,Z5201,Z2161,Z2161⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6090,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z778,Z3821,Z7348,Z778⟩,⟨Z1528,Z4520,Z1528,Z1528⟩,⟨Z2351,Z5371,Z2351,Z2351⟩,⟨(R Z3076 u44 44),(R (R Z6739 u4 4) u68 68),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3270,(R (R Z6853 u4 4) u68 68),(R u65 Z25 65)⟩,⟨Z1030,(R Z4138 u78 78),Z1030,Z1030⟩,⟨Z1791,Z4698,Z1791,Z1791⟩,⟨Z2560,Z5656,Z2560,Z2560⟩⟩,⟨⟨Z459,Z3456,Z6988,Z459⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4272,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1958,(R Z5115 u78 78),Z1958,Z1958⟩,⟨(R u120 Z2692 120),(R (R Z5956 u4 4) u68 68),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z680,Z3663,Z7177,Z680⟩,⟨(R u91 Z1423 91),Z4416,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2251 108),Z5272,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2930 121),Z6308,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u8 Z794 8),Z3864,Z7438,(R u8 Z794 8)⟩,⟨(R u27 Z1558 27),Z4556,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2383,Z5402,Z2383,Z2383⟩,⟨(R u121 Z3137 121),(R (R Z6760 u4 4) u68 68),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3297,(R (R Z6882 u4 4) u68 68),(R u1 Z45 1)⟩,⟨(R u24 Z1098 24),(R Z4168 u78 78),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1847,Z5020,Z1847,Z1847⟩,⟨Z2588,Z5691,Z2588,Z2588⟩⟩,⟨⟨Z512,Z3521,Z7035,Z512⟩,⟨Z1329,Z4308,Z1329,Z1329⟩,⟨(R u101 Z2000 101),(R Z5151 u78 78),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2776 u56 56),(R (R Z5986 u4 4) u68 68),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z724,Z3743,Z7205,Z724⟩,⟨Z1476,Z4448,Z1476,Z1476⟩,⟨(R u108 Z2267 108),Z5317,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2948 57),Z6518,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z859 65),Z3890,(R Z7495 u85 85),(R u65 Z859 65)⟩,⟨(R u91 Z1596 91),Z4587,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2430,Z5451,Z2430,Z2430⟩,⟨Z3175,(R (R Z6779 u4 4) u68 68),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3322,(R Z6919 u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1114,Z4204,Z1114,Z1114⟩,⟨(R u37 Z1888 37),(R Z5076 u78 78),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2630,Z5760,Z2630,Z2630⟩⟩,⟨⟨(R Z588 u44 44),Z3577,Z7068,(R Z588 u44 44)⟩,⟨(R u27 Z1365 27),Z4344,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2138 u44 44),(R Z5176 u78 78),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2817,(R (R Z6024 u4 4) u68 68),Z2817,Z2817⟩⟩,⟨⟨Z758,Z3783,Z7280,Z758⟩,⟨Z1509,Z4484,Z1509,Z1509⟩,⟨(R u101 Z2311 101),Z5338,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2980 121),(R (R Z6720 u4 4) u68 68),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z922,Z4072,(R Z7595 u85 85),Z922⟩,⟨Z1655,Z4622,Z1655,Z1655⟩,⟨Z2464,Z5479,Z2464,Z2464⟩,⟨Z3199,(R (R Z6801 u4 4) u68 68),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3247,(R (R Z6837 u4 4) u68 68),(R u1 Z7 1)⟩,⟨(R u91 Z971 91),Z4116,Z7763,(R u91 Z971 91)⟩,⟨Z1737,Z4668,Z1737,Z1737⟩,⟨(R u57 Z2493 57),Z5550,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u8 Z355 8),Z3417,Z6949,(R u8 Z355 8)⟩,⟨Z1194,Z4248,Z1194,Z1194⟩,⟨(R u37 Z1914 37),(R Z5099 u78 78),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2672 u56 56),Z5829,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R Z666 u78 78),Z3633,Z7132,(R Z666 u78 78)⟩,⟨(R u27 Z1395 27),Z4386,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2181,Z5213,Z2181,Z2181⟩,⟨(R u120 Z2896 120),Z6180,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u8 Z782 8),Z3825,Z7383,(R u8 Z782 8)⟩,⟨Z1537,Z4528,Z1537,Z1537⟩,⟨Z2356,Z5379,Z2356,Z2356⟩,⟨(R u108 Z3094 108),(R (R Z6745 u4 4) u68 68),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3277,(R (R Z6870 u4 4) u68 68),(R u65 Z29 65)⟩,⟨(R (R Z1040 u68 68) u88 88),(R Z4146 u78 78),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1811,Z4705,Z1811,Z1811⟩,⟨Z2570,Z5671,Z2570,Z2570⟩⟩,⟨⟨Z478,Z3465,Z6998,Z478⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4280,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u37 Z1972 37),(R Z5131 u78 78),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u37 Z2710 37),(R (R Z5963 u4 4) u68 68),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z684,Z3670,Z7183,Z684⟩,⟨(R u91 Z1427 91),Z4424,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2255 108),Z5282,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2934 121),Z6358,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z809,Z3874,Z7447,Z809⟩,⟨(R u27 Z1565 27),Z4563,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2392,Z5411,Z2392,Z2392⟩,⟨(R u121 Z3144 121),(R (R Z6764 u4 4) u68 68),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u120 Z3301 120),(R Z6888 u85 85),(R u65 Z69 65)⟩,⟨Z1102,(R Z4180 u78 78),Z1102,Z1102⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5061 u78 78),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2592,Z5705,Z2592,Z2592⟩⟩,⟨⟨(R u91 Z541 91),Z3539,Z7042,(R u91 Z541 91)⟩,⟨Z1345,Z4316,Z1345,Z1345⟩,⟨(R u120 (R u104 Z2051 104) 120),(R Z5156 u78 78),(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u120 Z2780 120),(R (R Z5993 u4 4) u68 68),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z733,Z3750,(R Z7217 u85 85),Z733⟩,⟨Z1496,Z4460,Z1496,Z1496⟩,⟨(R u108 Z2271 108),Z5321,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z2952 57),Z6584,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z894,Z3963,Z7516,Z894⟩,⟨(R u24 Z1620 24),Z4594,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2434,Z5463,Z2434,Z2434⟩,⟨Z3181,(R (R Z6784 u4 4) u68 68),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3331,Z6927,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1140,Z4212,Z1140,Z1140⟩,⟨(R u101 Z1892 101),(R Z5081 u78 78),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2642,Z5774,Z2642,Z2642⟩⟩,⟨⟨Z592,Z3591,Z7077,Z592⟩,⟨(R u91 Z1378 91),Z4352,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2144 108),(R Z5181 u78 78),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R Z2829 u56 56),Z6036,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z764,Z3792,Z7293,Z764⟩,⟨Z1513,Z4492,Z1513,Z1513⟩,⟨(R u101 Z2320 101),Z5352,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6726 u4 4) u68 68),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z927,Z4080,(R Z7629 u85 85),Z927⟩,⟨Z1659,Z4630,Z1659,Z1659⟩,⟨(R u108 Z2468 108),Z5486,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3203,(R (R Z6805 u4 4) u68 68),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3259,(R (R Z6843 u4 4) u68 68),(R u1 Z17 1)⟩,⟨(R u91 Z980 91),(R Z4124 u78 78),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1760,Z4674,Z1760,Z1760⟩,⟨Z2537,Z5570,Z2537,Z2537⟩⟩,⟨⟨Z406,Z3436,(R Z6960 u85 85),Z406⟩,⟨(R (R Z1198 u85 85) u88 88),Z4256,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R Z5105 u78 78),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u120 Z2679 120),Z5842,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z672,Z3641,Z7136,Z672⟩,⟨(R u27 Z1399 27),Z4394,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2195 u44 44),Z5220,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u120 (R Z2907 u88 88) 120),Z6196,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨(R u8 Z786 8),Z3841,Z7405,(R u8 Z786 8)⟩,⟨(R Z1547 u78 78),Z4536,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2369,Z5387,Z2369,Z2369⟩,⟨Z3100,(R (R Z6749 u4 4) u68 68),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3289 u56 56),(R (R Z6874 u4 4) u68 68),(R u65 Z33 65)⟩,⟨Z1063,(R Z4154 u78 78),Z1063,Z1063⟩,⟨Z1815,Z4724,Z1815,Z1815⟩,⟨Z2577,Z5677,Z2577,Z2577⟩⟩,⟨⟨Z499,Z3495,Z7005,Z499⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4288,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5136 u78 78),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u101 Z2734 101),(R (R Z5969 u4 4) u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z688,Z3715,(R Z7189 u85 85),Z688⟩,⟨Z1446,Z4432,Z1446,Z1446⟩,⟨(R u108 Z2259 108),Z5301,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2940 121),Z6398,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z3879,Z7457,(R (R Z824 u72 72) u78 78)⟩,⟨(R u27 Z1572 27),Z4570,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2406,Z5431,Z2406,Z2406⟩,⟨Z3158,(R (R Z6769 u4 4) u68 68),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3306,(R Z6904 u85 85),(R u1 Z101 1)⟩,⟨(R u24 Z1106 24),(R Z4188 u78 78),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u37 Z1873 37),(R Z5065 u78 78),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2598,Z5712,Z2598,Z2598⟩⟩,⟨⟨(R u91 Z554 91),Z3564,Z7054,(R u91 Z554 91)⟩,⟨Z1352,Z4324,Z1352,Z1352⟩,⟨(R u121 Z2093 121),(R Z5162 u78 78),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2788,(R (R Z6008 u4 4) u68 68),Z2788,Z2788⟩⟩,⟨⟨Z747,Z3758,Z7244,Z747⟩,⟨Z1501,Z4468,Z1501,Z1501⟩,⟨(R u108 Z2275 108),Z5327,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z2956 57),Z6682,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z901,Z4056,Z7553,Z901⟩,⟨Z1629,Z4602,Z1629,Z1629⟩,⟨Z2445,Z5468,Z2445,Z2445⟩,⟨Z3188,(R (R Z6790 u4 4) u68 68),Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z272,Z3339,Z6932,Z272⟩,⟨(R (R Z1144 u85 85) u88 88),Z4220,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u101 Z1896 101),(R Z5086 u78 78),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2647,Z5781,Z2647,Z2647⟩⟩,⟨⟨(R u108 Z604 108),Z3598,Z7091,(R u108 Z604 108)⟩,⟨(R u91 Z1382 91),Z4363,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2150,(R Z5190 u78 78),Z2150,Z2150⟩,⟨(R u120 Z2834 120),(R Z6050 u85 85),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z770,Z3810,Z7298,Z770⟩,⟨Z1517,Z4504,Z1517,Z1517⟩,⟨Z2335,Z5360,Z2335,Z2335⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6730 u4 4) u68 68),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z931,Z4088,Z7695,Z931⟩,⟨(R u37 (R u1 Z1678 1) 37),Z4642,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u108 (R u104 Z2472 104) 108),Z5492,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3207,(R (R (R Z6812 u4 4) u68 68) u85 85),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3264,(R (R Z6847 u4 4) u68 68),(R u65 Z21 65)⟩,⟨Z993,(R Z4131 u78 78),Z993,Z993⟩,⟨Z1765,Z4686,Z1765,Z1765⟩,⟨Z2551,Z5599,Z2551,Z2551⟩⟩,⟨⟨(R u65 Z441 65),Z3443,(R Z6968 u85 85),(R u65 Z441 65)⟩,⟨(R u24 Z1203 24),Z4264,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u101 Z1938 101),(R Z5109 u78 78),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u120 Z2686 120),Z5852,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z676,Z3649,Z7167,Z676⟩,⟨(R u27 Z1403 27),Z4402,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2203 108),Z5251,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2925 57),Z6254,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z790,Z3860,(R Z7418 u85 85),Z790⟩,⟨(R Z1551 u78 78),Z4548,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2379 u78 78),Z5395,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u57 Z3112 57),(R (R Z6754 u4 4) u68 68),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3293,(R (R Z6878 u4 4) u68 68),(R u1 Z41 1)⟩,⟨Z1068,(R Z4162 u78 78),Z1068,Z1068⟩,⟨(R (R (R Z1840 u4 4) u40 40) u44 44),Z4732,(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R (R Z1840 u4 4) u40 40) u44 44)⟩,⟨Z2584,Z5685,Z2584,Z2584⟩⟩,⟨⟨(R Z508 u78 78),Z3514,Z7026,(R Z508 u78 78)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4296,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1996 101),(R Z5141 u78 78),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2753,(R (R Z5974 u4 4) u68 68),Z2753,Z2753⟩⟩,⟨⟨Z692,Z3721,Z7197,Z692⟩,⟨Z1468,Z4440,Z1468,Z1468⟩,⟨(R u108 Z2263 108),Z5313,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2944 121),(R Z6434 u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z828 u72 72),Z3885,Z7477,(R Z828 u72 72)⟩,⟨(R u91 Z1586 91),Z4582,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2418,Z5444,Z2418,Z2418⟩,⟨Z3170,(R (R Z6775 u4 4) u68 68),Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u120 Z3310 120),Z6914,(R u65 Z129 65)⟩,⟨(R u24 Z1110 24),Z4196,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u37 Z1880 37),(R Z5071 u78 78),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2619,Z5737,Z2619,Z2619⟩⟩,⟨⟨Z560,Z3570,Z7062,Z560⟩,⟨Z1356,Z4334,Z1356,Z1356⟩,⟨(R u121 Z2106 121),(R Z5171 u78 78),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2794 120),(R (R Z6016 u4 4) u68 68),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z753,Z3763,Z7261,Z753⟩,⟨Z1505,Z4476,Z1505,Z1505⟩,⟨(R u37 Z2291 37),Z5331,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2976 121),(R (R Z6715 u4 4) u68 68),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z909,Z4064,(R Z7584 u85 85),Z909⟩,⟨Z1648,Z4614,Z1648,Z1648⟩,⟨(R (R Z2460 u40 40) u44 44),Z5473,(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,⟨Z3195,(R (R Z6795 u4 4) u68 68),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z300,Z3376,Z6937,Z300⟩,⟨(R u24 Z1151 24),Z4228,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u101 Z1901 101),(R Z5090 u78 78),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2655,Z5796,Z2655,Z2655⟩⟩,⟨⟨Z618,Z3604,(R Z7096 u85 85),Z618⟩,⟨(R u91 Z1387 91),Z4370,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2157 108),Z5194,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u120 Z2840 120),Z6078,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z774,Z3816,(R Z7321 u85 85),Z774⟩,⟨Z1521,Z4512,Z1521,Z1521⟩,⟨Z2345,Z5366,Z2345,Z2345⟩,⟨Z3070,(R (R Z6734 u4 4) u68 68),Z3070,Z3070⟩⟩,⟨⟨Z935,Z4096,Z7728,Z935⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4650,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u104 Z2476 104),Z5500,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3211,(R (R (R Z6816 u4 4) u68 68) u85 85),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3233,(R (R Z6834 u4 4) u68 68),(R u1 Z4 1)⟩,⟨(R u91 Z964 91),Z4110,Z7756,(R u91 Z964 91)⟩,⟨Z1734,Z4664,Z1734,Z1734⟩,⟨(R u104 Z2481 104),Z5530,(R u104 Z2481 104),(R u104 Z2481 104)⟩⟩,⟨⟨(R Z349 u72 72),Z3390,Z6945,(R Z349 u72 72)⟩,⟨Z1164,Z4242,Z1164,Z1164⟩,⟨(R u37 Z1911 37),(R Z5095 u78 78),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2663,Z5816,Z2663,Z2663⟩⟩,⟨⟨Z642,Z3619,Z7119,Z642⟩,⟨(R u91 Z1392 91),Z4380,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2162,Z5205,Z2162,Z2162⟩,⟨(R u120 Z2890 120),Z6092,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u8 Z779 8),Z3822,Z7356,(R u8 Z779 8)⟩,⟨Z1530,Z4522,Z1530,Z1530⟩,⟨Z2353,Z5372,Z2353,Z2353⟩,⟨(R Z3077 u44 44),(R (R Z6742 u4 4) u68 68),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3271,(R (R Z6854 u4 4) u68 68),(R u65 Z26 65)⟩,⟨(R (R Z1036 u68 68) u88 88),(R Z4140 u78 78),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1799,Z4700,Z1799,Z1799⟩,⟨Z2563,Z5661,Z2563,Z2563⟩⟩,⟨⟨Z471,Z3460,Z6992,Z471⟩,⟨(R u24 Z1212 24),Z4274,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u37 Z1969 37),(R Z5116 u78 78),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2697,(R (R Z5958 u4 4) u68 68),Z2697,Z2697⟩⟩,⟨⟨Z681,Z3665,Z7178,Z681⟩,⟨(R u91 Z1424 91),Z4418,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2252 108),Z5275,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2931 121),Z6328,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u8 Z795 8),Z3866,Z7439,(R u8 Z795 8)⟩,⟨(R u27 Z1559 27),Z4558,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2387,Z5403,Z2387,Z2387⟩,⟨(R u121 Z3138 121),(R (R Z6761 u4 4) u68 68),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u120 Z3298 120),(R (R Z6883 u4 4) u68 68),(R u65 Z66 65)⟩,⟨(R u24 Z1099 24),(R Z4170 u78 78),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5057 u78 78),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2589,Z5692,Z2589,Z2589⟩⟩,⟨⟨(R u27 Z518 27),Z3522,Z7037,(R u27 Z518 27)⟩,⟨Z1330,Z4310,Z1330,Z1330⟩,⟨(R u120 (R u104 Z2043 104) 120),(R Z5152 u78 78),(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R Z2777 u56 56),(R (R Z5988 u4 4) u68 68),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z726,Z3746,Z7209,Z726⟩,⟨Z1483,Z4450,Z1483,Z1483⟩,⟨(R u108 Z2268 108),Z5318,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z2949 57),Z6526,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z866 65),Z3891,(R Z7498 u85 85),(R u65 Z866 65)⟩,⟨(R u91 Z1597 91),Z4588,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2431,Z5452,Z2431,Z2431⟩,⟨Z3178,(R (R (R Z6780 u4 4) u68 68) u85 85),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3325,Z6921,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1115,Z4206,Z1115,Z1115⟩,⟨(R u101 Z1889 101),(R Z5078 u78 78),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2632,Z5766,Z2632,Z2632⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3578,(R Z7069 u85 85),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1371 27),Z4346,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2140 u44 44),(R Z5177 u78 78),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2823,(R (R Z6026 u4 4) u68 68),Z2823,Z2823⟩⟩,⟨⟨Z759,Z3784,Z7282,Z759⟩,⟨Z1510,Z4486,Z1510,Z1510⟩,⟨(R u101 Z2313 101),Z5339,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2981 121),(R (R Z6721 u4 4) u68 68),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z923,Z4074,(R Z7601 u85 85),Z923⟩,⟨(R Z1656 u88 88),Z4624,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2465,Z5480,Z2465,Z2465⟩,⟨Z3200,(R (R Z6802 u4 4) u68 68),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3251,(R (R Z6838 u4 4) u68 68),(R u1 Z10 1)⟩,⟨(R u91 Z973 91),Z4118,Z7765,(R u91 Z973 91)⟩,⟨Z1752,Z4670,Z1752,Z1752⟩,⟨(R u121 Z2516 121),Z5552,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3432,Z6953,(R u24 (R u8 Z356 8) 24)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4250,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z1915 37),(R Z5100 u78 78),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2673 u56 56),Z5835,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R Z668 u78 78),Z3635,Z7133,(R Z668 u78 78)⟩,⟨(R u27 Z1396 27),Z4388,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2191 u44 44),Z5214,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u120 (R u104 Z2897 104) 120),(R Z6182 u85 85),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z783,Z3830,Z7384,Z783⟩,⟨Z1539,Z4530,Z1539,Z1539⟩,⟨Z2358,Z5380,Z2358,Z2358⟩,⟨(R u108 Z3095 108),(R (R Z6746 u4 4) u68 68),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3280,(R (R Z6871 u4 4) u68 68),(R u65 Z30 65)⟩,⟨(R (R Z1041 u68 68) u88 88),(R Z4148 u78 78),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1812,Z4706,Z1812,Z1812⟩,⟨Z2571,Z5673,Z2571,Z2571⟩⟩,⟨⟨Z481,Z3488,Z6999,Z481⟩,⟨(R (R u24 Z1223 24) u56 56),Z4282,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u37 Z1973 37),(R Z5132 u78 78),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u37 Z2716 37),(R (R Z5964 u4 4) u68 68),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z685,Z3707,Z7184,Z685⟩,⟨(R u91 Z1428 91),Z4426,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2256 108),Z5283,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2935 121),Z6382,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z810,Z3875,Z7449,Z810⟩,⟨(R u27 Z1566 27),Z4564,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2401,Z5415,Z2401,Z2401⟩,⟨(R u121 Z3149 121),(R (R Z6765 u4 4) u68 68),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3303,Z6901,(R u65 Z70 65)⟩,⟨Z1103,(R Z4182 u78 78),Z1103,Z1103⟩,⟨(R u104 Z1856 104),(R Z5062 u78 78),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2593,Z5706,Z2593,Z2593⟩⟩,⟨⟨(R u91 Z544 91),Z3545,Z7043,(R u91 Z544 91)⟩,⟨Z1347,Z4318,Z1347,Z1347⟩,⟨(R u120 (R u104 Z2054 104) 120),(R Z5158 u78 78),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u120 Z2781 120),(R (R Z5994 u4 4) u68 68),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z737,Z3752,(R Z7221 u85 85),Z737⟩,⟨(R Z1498 u85 85),Z4462,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2272 108),Z5324,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z2953 57),Z6672,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z896,(R Z4050 u78 78),Z7518,Z896⟩,⟨(R u24 Z1621 24),Z4596,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2435,Z5464,Z2435,Z2435⟩,⟨Z3183,(R (R Z6787 u4 4) u68 68),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3333,Z6928,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1141,Z4214,Z1141,Z1141⟩,⟨(R u101 Z1893 101),(R Z5082 u78 78),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2644,Z5776,Z2644,Z2644⟩⟩,⟨⟨(R u108 Z595 108),Z3593,(R Z7082 u85 85),(R u108 Z595 108)⟩,⟨(R u91 Z1379 91),Z4358,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2145 108),(R Z5182 u78 78),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R Z2830 u56 56),Z6040,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z765,Z3793,(R Z7294 u85 85),Z765⟩,⟨Z1514,Z4494,Z1514,Z1514⟩,⟨(R u101 Z2322 101),Z5353,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6727 u4 4) u68 68),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z928,Z4082,Z7688,Z928⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4632,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u104 Z2469 104),Z5487,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3204,(R (R (R Z6807 u4 4) u68 68) u85 85),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3260,(R (R Z6844 u4 4) u68 68),(R u1 Z18 1)⟩,⟨(R u91 Z982 91),(R Z4126 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1761,Z4676,Z1761,Z1761⟩,⟨Z2541,Z5580,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z411 1),Z3437,(R Z6961 u85 85),(R u1 Z411 1)⟩,⟨(R Z1199 u88 88),Z4258,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u101 Z1935 101) 104),(R Z5106 u78 78),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u120 Z2680 120),Z5846,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z673,Z3642,Z7140,Z673⟩,⟨(R u27 Z1400 27),Z4396,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2197 108),Z5221,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2916 57),Z6216,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z787,Z3854,Z7406,Z787⟩,⟨Z1548,Z4542,Z1548,Z1548⟩,⟨Z2376,Z5388,Z2376,Z2376⟩,⟨Z3105,(R (R Z6750 u4 4) u68 68),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3290 u56 56),(R (R Z6875 u4 4) u68 68),(R u65 Z34 65)⟩,⟨Z1065,(R Z4156 u78 78),Z1065,Z1065⟩,⟨Z1817,Z4726,Z1817,Z1817⟩,⟨Z2579,Z5678,Z2579,Z2579⟩⟩,⟨⟨Z501,Z3496,Z7022,Z501⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4290,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5137 u78 78),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u101 Z2738 101),(R (R Z5970 u4 4) u68 68),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z689,Z3716,Z7191,Z689⟩,⟨Z1447,Z4434,Z1447,Z1447⟩,⟨(R u108 Z2260 108),Z5305,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2941 121),(R Z6406 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z3880,Z7474,(R (R Z825 u72 72) u78 78)⟩,⟨(R u91 Z1580 91),Z4572,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2411,Z5432,Z2411,Z2411⟩,⟨Z3160,(R (R Z6770 u4 4) u68 68),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u120 Z3307 120),Z6906,(R u65 Z125 65)⟩,⟨(R u24 Z1107 24),Z4190,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u37 Z1875 37),(R Z5066 u78 78),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2600,Z5715,Z2600,Z2600⟩⟩,⟨⟨(R u91 Z555 91),Z3566,(R Z7055 u85 85),(R u91 Z555 91)⟩,⟨Z1353,Z4326,Z1353,Z1353⟩,⟨(R u121 Z2096 121),(R Z5163 u78 78),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2790 120),(R (R Z6010 u4 4) u68 68),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z749,Z3759,Z7251,Z749⟩,⟨Z1502,Z4470,Z1502,Z1502⟩,⟨Z2276,Z5328,Z2276,Z2276⟩,⟨(R u121 Z2973 121),Z6684,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z904,Z4058,Z7554,Z904⟩,⟨Z1635,Z4604,Z1635,Z1635⟩,⟨Z2451,Z5470,Z2451,Z2451⟩,⟨Z3192,(R (R Z6791 u4 4) u68 68),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),Z3341,(R Z6933 u85 85),(R (R Z295 u72 72) u78 78)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4222,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u101 Z1897 101),(R Z5087 u78 78),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2649,Z5782,Z2649,Z2649⟩⟩,⟨⟨(R u108 Z607 108),Z3601,Z7092,(R u108 Z607 108)⟩,⟨(R u91 Z1383 91),Z4364,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2154 108),(R Z5191 u78 78),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u120 Z2836 120),(R Z6052 u85 85),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z771,Z3811,Z7301,Z771⟩,⟨Z1518,Z4506,Z1518,Z1518⟩,⟨Z2339,Z5361,Z2339,Z2339⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6731 u4 4) u68 68),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z932,Z4090,Z7696,Z932⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4644,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u108 Z2473 108),Z5493,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3208,(R (R (R Z6813 u4 4) u68 68) u85 85),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3265,(R (R Z6850 u4 4) u68 68),(R u65 Z22 65)⟩,⟨(R u24 Z1002 24),(R Z4132 u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1773,Z4688,Z1773,Z1773⟩,⟨Z2553,Z5606,Z2553,Z2553⟩⟩,⟨⟨(R u65 Z443 65),Z3446,(R Z6970 u85 85),(R u65 Z443 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4266,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u101 Z1939 101),(R Z5112 u78 78),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2688,Z5854,Z2688,Z2688⟩⟩,⟨⟨Z677,Z3653,Z7173,Z677⟩,⟨(R u27 Z1404 27),Z4410,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2205 108),Z5255,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2926 57),Z6256,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u8 Z791 8),Z3861,(R Z7420 u85 85),(R u8 Z791 8)⟩,⟨(R Z1552 u78 78),Z4550,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2380 u78 78),Z5397,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u57 Z3118 57),(R (R Z6755 u4 4) u68 68),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3294,(R (R Z6879 u4 4) u68 68),(R u1 Z42 1)⟩,⟨Z1095,(R Z4163 u78 78),Z1095,Z1095⟩,⟨(R (R (R Z1843 u4 4) u40 40) u44 44),(R Z4910 u78 78),(R (R (R Z1843 u4 4) u40 40) u44 44),(R (R (R Z1843 u4 4) u40 40) u44 44)⟩,⟨Z2585,Z5687,Z2585,Z2585⟩⟩,⟨⟨Z509,Z3515,Z7028,Z509⟩,⟨Z1307,Z4302,Z1307,Z1307⟩,⟨(R u101 Z1997 101),(R Z5147 u78 78),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2771,(R (R Z5976 u4 4) u68 68),Z2771,Z2771⟩⟩,⟨⟨Z694,Z3722,Z7198,Z694⟩,⟨Z1469,Z4442,Z1469,Z1469⟩,⟨(R u108 Z2264 108),Z5314,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2945 121),(R Z6438 u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z3886,Z7479,(R (R Z829 u72 72) u78 78)⟩,⟨(R u91 Z1590 91),Z4584,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2424,Z5445,Z2424,Z2424⟩,⟨Z3172,(R (R Z6776 u4 4) u68 68),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3313,Z6916,(R u65 Z130 65)⟩,⟨(R u24 Z1111 24),Z4198,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u37 Z1882 37),(R Z5072 u78 78),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2621,Z5746,Z2621,Z2621⟩⟩,⟨⟨Z565,Z3572,Z7063,Z565⟩,⟨Z1357,Z4336,Z1357,Z1357⟩,⟨Z2112,(R Z5172 u78 78),Z2112,Z2112⟩,⟨Z2797,(R (R Z6018 u4 4) u68 68),Z2797,Z2797⟩⟩,⟨⟨Z754,Z3764,Z7263,Z754⟩,⟨Z1506,Z4478,Z1506,Z1506⟩,⟨(R u101 Z2304 101),Z5333,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2977 121),(R (R Z6716 u4 4) u68 68),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z914,Z4066,(R Z7585 u85 85),Z914⟩,⟨Z1651,Z4616,Z1651,Z1651⟩,⟨(R (R Z2461 u40 40) u44 44),Z5474,(R (R Z2461 u40 40) u44 44),(R (R Z2461 u40 40) u44 44)⟩,⟨Z3196,(R (R Z6796 u4 4) u68 68),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3378,Z6940,(R u8 Z308 8)⟩,⟨(R u24 Z1152 24),Z4230,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u101 Z1902 101),(R Z5091 u78 78),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2656,Z5799,Z2656,Z2656⟩⟩,⟨⟨Z621,Z3613,(R Z7097 u85 85),Z621⟩,⟨(R u91 Z1388 91),Z4372,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2158 108),Z5196,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u120 Z2841 120),Z6080,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z775,Z3817,(R Z7330 u85 85),Z775⟩,⟨Z1524,Z4514,Z1524,Z1524⟩,⟨Z2346,Z5367,Z2346,Z2346⟩,⟨(R Z3073 u44 44),(R (R (R Z6735 u4 4) u68 68) u85 85),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z936,Z4098,Z7735,Z936⟩,⟨Z1712,Z4652,Z1712,Z1712⟩,⟨Z2477,Z5506,Z2477,Z2477⟩,⟨Z3219,(R (R (R Z6817 u4 4) u68 68) u85 85),Z3219,Z3219⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3234,(R (R Z6835 u4 4) u68 68),(R u1 Z5 1)⟩,⟨(R u91 Z967 91),Z4112,Z7759,(R u91 Z967 91)⟩,⟨Z1735,Z4666,Z1735,Z1735⟩,⟨Z2488,Z5540,Z2488,Z2488⟩⟩,⟨⟨(R Z350 u72 72),Z3412,(R Z6946 u85 85),(R Z350 u72 72)⟩,⟨Z1174,Z4244,Z1174,Z1174⟩,⟨(R u37 Z1912 37),(R Z5096 u78 78),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2667,Z5821,Z2667,Z2667⟩⟩,⟨⟨Z643,Z3620,Z7126,Z643⟩,⟨(R u91 Z1393 91),Z4382,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2168,Z5206,Z2168,Z2168⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6176,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z780,Z3823,Z7358,Z780⟩,⟨Z1533,Z4524,Z1533,Z1533⟩,⟨Z2354,Z5376,Z2354,Z2354⟩,⟨(R u108 Z3090 108),(R (R Z6743 u4 4) u68 68),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3274,(R (R Z6855 u4 4) u68 68),(R u65 Z27 65)⟩,⟨(R Z1037 u88 88),(R Z4142 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1800,Z4702,Z1800,Z1800⟩,⟨Z2565,Z5667,Z2565,Z2565⟩⟩,⟨⟨Z472,Z3462,Z6995,Z472⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4276,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u37 Z1970 37),(R Z5127 u78 78),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2700,(R (R Z5960 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨Z682,Z3666,Z7179,Z682⟩,⟨(R u91 Z1425 91),Z4420,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2253 108),Z5276,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2932 121),Z6332,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z796,Z3868,Z7440,Z796⟩,⟨(R u27 Z1560 27),Z4560,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2388,Z5405,Z2388,Z2388⟩,⟨(R u121 Z3142 121),(R (R Z6762 u4 4) u68 68),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u120 Z3299 120),Z6884,(R u65 Z67 65)⟩,⟨Z1100,(R Z4172 u78 78),Z1100,Z1100⟩,⟨(R u104 Z1850 104),(R Z5058 u78 78),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2590,Z5696,Z2590,Z2590⟩⟩,⟨⟨(R u27 Z522 27),Z3524,Z7038,(R u27 Z522 27)⟩,⟨Z1331,Z4312,Z1331,Z1331⟩,⟨(R u120 (R u104 Z2045 104) 120),(R Z5154 u78 78),(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨Z2778,(R (R Z5990 u4 4) u68 68),Z2778,Z2778⟩⟩,⟨⟨Z728,Z3747,Z7211,Z728⟩,⟨(R Z1494 u85 85),Z4452,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2269 108),Z5319,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2950 57),Z6552,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z878 u85 85),Z3910,(R Z7499 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1598 91),Z4590,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2432,Z5453,Z2432,Z2432⟩,⟨Z3179,(R (R Z6782 u4 4) u68 68),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3326,Z6922,(R u37 (R u1 Z213 1) 37)⟩,⟨Z1138,Z4208,Z1138,Z1138⟩,⟨(R u101 Z1890 101),(R Z5079 u78 78),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2639,Z5767,Z2639,Z2639⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3579,Z7071,(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1374 27),Z4348,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2141 u44 44),(R Z5178 u78 78),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2824,(R (R Z6028 u4 4) u68 68),Z2824,Z2824⟩⟩,⟨⟨Z760,Z3786,Z7286,Z760⟩,⟨Z1511,Z4488,Z1511,Z1511⟩,⟨(R u101 Z2316 101),Z5341,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2982 121),(R (R Z6722 u4 4) u68 68),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z924,Z4076,(R Z7620 u85 85),Z924⟩,⟨(R Z1657 u88 88),Z4626,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z5481,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3201,(R (R Z6803 u4 4) u68 68),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3257,(R (R Z6839 u4 4) u68 68),(R u1 Z15 1)⟩,⟨(R u91 Z977 91),Z4120,Z7844,(R u91 Z977 91)⟩,⟨Z1754,Z4671,Z1754,Z1754⟩,⟨(R u121 Z2523 121),Z5557,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u24 (R u8 Z361 8) 24),Z3433,Z6955,(R u24 (R u8 Z361 8) 24)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4252,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1932 101) 104),(R Z5101 u78 78),(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u120 Z2674 120),Z5837,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R Z669 u78 78),Z3637,Z7134,(R Z669 u78 78)⟩,⟨(R u27 Z1397 27),Z4390,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2193 u44 44),Z5215,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6191,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z784,Z3833,(R Z7398 u85 85),Z784⟩,⟨Z1541,Z4532,Z1541,Z1541⟩,⟨Z2366,Z5381,Z2366,Z2366⟩,⟨(R u108 Z3097 108),(R (R Z6747 u4 4) u68 68),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3283,(R (R Z6872 u4 4) u68 68),(R u65 Z31 65)⟩,⟨Z1044,(R Z4150 u78 78),Z1044,Z1044⟩,⟨Z1813,Z4708,Z1813,Z1813⟩,⟨Z2573,Z5674,Z2573,Z2573⟩⟩,⟨⟨Z484,Z3489,Z7000,Z484⟩,⟨Z1254,Z4284,Z1254,Z1254⟩,⟨(R u37 Z1974 37),(R Z5133 u78 78),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 Z2729 101),(R (R Z5966 u4 4) u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z686,Z3708,Z7185,Z686⟩,⟨(R u91 Z1429 91),Z4428,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2257 108),Z5290,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2938 121),Z6390,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z813,Z3876,Z7451,Z813⟩,⟨(R u27 Z1570 27),Z4566,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2403,Z5417,Z2403,Z2403⟩,⟨(R u121 Z3150 121),(R (R (R Z6766 u4 4) u68 68) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u120 Z3304 120),Z6902,(R u65 Z71 65)⟩,⟨Z1104,(R Z4184 u78 78),Z1104,Z1104⟩,⟨(R u108 Z1858 108),(R Z5063 u78 78),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2594,Z5707,Z2594,Z2594⟩⟩,⟨⟨(R u91 Z548 91),Z3551,Z7047,(R u91 Z548 91)⟩,⟨Z1350,Z4320,Z1350,Z1350⟩,⟨(R u104 (R Z2059 u72 72) 104),(R Z5159 u78 78),(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u120 Z2783 120),(R (R Z5996 u4 4) u68 68),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z739,Z3754,Z7238,Z739⟩,⟨(R Z1499 u85 85),Z4464,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2273 108),Z5325,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z2954 57),Z6676,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z897,(R Z4052 u78 78),Z7525,Z897⟩,⟨Z1622,Z4598,Z1622,Z1622⟩,⟨Z2438,Z5465,Z2438,Z2438⟩,⟨Z3186,(R (R Z6788 u4 4) u68 68),Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z247,Z3335,Z6929,Z247⟩,⟨(R (R Z1142 u85 85) u88 88),Z4216,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z1894 101),(R Z5083 u78 78),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2645,Z5778,Z2645,Z2645⟩⟩,⟨⟨(R u108 Z598 108),Z3595,Z7085,(R u108 Z598 108)⟩,⟨(R u91 Z1380 91),Z4360,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2147 108),(R Z5184 u78 78),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R Z2831 u56 56),Z6044,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z766,Z3794,Z7296,Z766⟩,⟨Z1515,Z4496,Z1515,Z1515⟩,⟨Z2325,Z5354,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6728 u4 4) u68 68),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z929,Z4084,Z7691,Z929⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4638,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u104 Z2470 104),Z5488,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3205,(R (R (R Z6808 u4 4) u68 68) u85 85),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3262,(R (R Z6845 u4 4) u68 68),(R u65 Z19 65)⟩,⟨Z985,(R Z4128 u78 78),Z985,Z985⟩,⟨Z1762,Z4682,Z1762,Z1762⟩,⟨Z2544,Z5587,Z2544,Z2544⟩⟩,⟨⟨(R u65 Z434 65),Z3439,(R Z6965 u85 85),(R u65 Z434 65)⟩,⟨(R Z1200 u85 85),Z4260,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1936 101),(R Z5107 u78 78),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u120 Z2684 120),Z5850,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z674,Z3644,Z7158,Z674⟩,⟨(R u27 Z1401 27),Z4398,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2198 108),Z5233,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2917 57),Z6222,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u8 Z788 8),Z3858,Z7409,(R u8 Z788 8)⟩,⟨(R Z1549 u78 78),Z4544,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R Z2377 u78 78),Z5390,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u57 Z3106 57),(R (R (R Z6751 u4 4) u68 68) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨Z35,Z3291,(R (R Z6876 u4 4) u68 68),Z35⟩,⟨Z1066,(R Z4158 u78 78),Z1066,Z1066⟩,⟨Z1818,Z4728,Z1818,Z1818⟩,⟨Z2580,Z5679,Z2580,Z2580⟩⟩,⟨⟨(R Z506 u78 78),Z3509,Z7023,(R Z506 u78 78)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4292,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5138 u78 78),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u101 Z2740 101),(R (R Z5971 u4 4) u68 68),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z690,Z3718,Z7192,Z690⟩,⟨Z1455,Z4436,Z1455,Z1455⟩,⟨(R u108 Z2261 108),Z5310,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2942 121),(R Z6430 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z826 u78 78),Z3881,Z7475,(R Z826 u78 78)⟩,⟨(R u91 Z1584 91),Z4578,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2414,Z5441,Z2414,Z2414⟩,⟨Z3161,(R (R Z6773 u4 4) u68 68),Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u120 Z3308 120),Z6907,(R u65 Z126 65)⟩,⟨(R u24 Z1108 24),Z4192,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u37 Z1876 37),(R Z5067 u78 78),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2616,Z5716,Z2616,Z2616⟩⟩,⟨⟨(R u91 Z557 91),Z3568,Z7057,(R u91 Z557 91)⟩,⟨Z1354,Z4328,Z1354,Z1354⟩,⟨(R u121 Z2100 121),(R Z5164 u78 78),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2791 120),(R (R Z6012 u4 4) u68 68),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨Z751,Z3760,Z7254,Z751⟩,⟨Z1503,Z4472,Z1503,Z1503⟩,⟨(R u37 Z2278 37),Z5329,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2974 121),(R (R Z6713 u4 4) u68 68),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z906,Z4060,(R Z7578 u85 85),Z906⟩,⟨Z1642,Z4610,Z1642,Z1642⟩,⟨(R (R Z2457 u40 40) u44 44),Z5471,(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,⟨Z3193,(R (R Z6792 u4 4) u68 68),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3372,Z6935,(R Z296 u72 72)⟩,⟨(R Z1147 u88 88),Z4224,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z1898 101),(R Z5088 u78 78),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2650,Z5786,Z2650,Z2650⟩⟩,⟨⟨(R u108 Z610 108),Z3602,Z7093,(R u108 Z610 108)⟩,⟨(R u91 Z1384 91),Z4366,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2155 108),(R Z5192 u78 78),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u120 Z2837 120),Z6060,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z772,Z3813,Z7303,Z772⟩,⟨Z1519,Z4508,Z1519,Z1519⟩,⟨Z2341,Z5362,Z2341,Z2341⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6732 u4 4) u68 68),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z933,Z4092,Z7721,Z933⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4646,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u108 Z2474 108),Z5496,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3209,(R (R (R Z6814 u4 4) u68 68) u85 85),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3267,(R (R Z6851 u4 4) u68 68),(R u65 Z23 65)⟩,⟨(R Z1013 u4 4),(R Z4134 u78 78),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1786,Z4690,Z1786,Z1786⟩,⟨Z2554,Z5616,Z2554,Z2554⟩⟩,⟨⟨(R u65 Z450 65),Z3447,Z6982,(R u65 Z450 65)⟩,⟨(R u24 Z1206 24),Z4268,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z1940 101),(R Z5113 u78 78),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2690 120),Z5862,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z678,Z3658,Z7174,Z678⟩,⟨(R u91 Z1421 91),Z4412,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2222,Z5256,Z2222,Z2222⟩,⟨(R u57 Z2927 57),Z6276,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u8 Z792 8),Z3862,(R Z7421 u85 85),(R u8 Z792 8)⟩,⟨Z1553,Z4552,Z1553,Z1553⟩,⟨(R Z2381 u78 78),Z5400,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u121 Z3132 121),(R (R Z6758 u4 4) u68 68),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z3295 120),(R (R Z6880 u4 4) u68 68),(R u1 Z43 1)⟩,⟨(R u24 Z1096 24),(R Z4164 u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u104 Z1845 104),Z4980,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2586,Z5688,Z2586,Z2586⟩⟩,⟨⟨(R Z510 u78 78),Z3517,Z7030,(R Z510 u78 78)⟩,⟨Z1324,Z4304,Z1324,Z1324⟩,⟨(R u101 Z1998 101),(R Z5148 u78 78),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2774 u56 56),(R (R (R Z5978 u4 4) u68 68) u85 85),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z695,Z3724,Z7199,Z695⟩,⟨Z1470,Z4444,Z1470,Z1470⟩,⟨(R u108 Z2265 108),Z5315,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z2946,Z6512,Z2946,Z2946⟩⟩,⟨⟨Z830,Z3887,(R Z7490 u85 85),Z830⟩,⟨(R u91 Z1591 91),Z4585,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2427,Z5447,Z2427,Z2427⟩,⟨Z3173,(R (R Z6777 u4 4) u68 68),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3317,Z6917,(R Z139 u68 68)⟩,⟨Z1112,Z4200,Z1112,Z1112⟩,⟨(R u37 Z1883 37),(R Z5073 u78 78),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2626,Z5750,Z2626,Z2626⟩⟩,⟨⟨(R Z586 u4 4),Z3574,Z7066,(R Z586 u4 4)⟩,⟨Z1358,Z4340,Z1358,Z1358⟩,⟨Z2117,(R Z5173 u78 78),Z2117,Z2117⟩,⟨Z2804,(R (R Z6020 u4 4) u68 68),Z2804,Z2804⟩⟩,⟨⟨Z755,Z3776,Z7278,Z755⟩,⟨Z1507,Z4480,Z1507,Z1507⟩,⟨(R u101 Z2307 101),Z5334,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2978 121),(R (R Z6717 u4 4) u68 68),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z918,Z4068,(R Z7588 u85 85),Z918⟩,⟨(R Z1653 u88 88),Z4618,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u108 Z2462 108),Z5475,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3197,(R (R Z6797 u4 4) u68 68),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z326,Z3380,Z6942,Z326⟩,⟨(R u24 Z1154 24),Z4232,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u101 Z1903 101),(R Z5092 u78 78),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2657,Z5800,Z2657,Z2657⟩⟩,⟨⟨Z628,Z3614,(R Z7104 u85 85),Z628⟩,⟨(R u91 Z1389 91),Z4374,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2159 108),Z5197,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2858,Z6084,Z2858,Z2858⟩⟩,⟨⟨Z776,Z3818,Z7343,Z776⟩,⟨Z1526,Z4516,Z1526,Z1526⟩,⟨Z2348,Z5368,Z2348,Z2348⟩,⟨Z3074,(R (R Z6737 u4 4) u68 68),Z3074,Z3074⟩⟩,⟨⟨(R u27 Z941 27),Z4100,Z7737,(R u27 Z941 27)⟩,⟨Z1726,Z4654,Z1726,Z1726⟩,⟨(R u108 (R u104 Z2478 104) 108),Z5507,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨Z3220,(R (R Z6829 u4 4) u68 68),Z3220,Z3220⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3245,(R (R Z6836 u4 4) u68 68),(R u1 Z6 1)⟩,⟨(R u91 Z970 91),Z4114,Z7762,(R u91 Z970 91)⟩,⟨Z1736,Z4667,Z1736,Z1736⟩,⟨(R u57 Z2490 57),Z5549,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z352,Z3415,Z6948,Z352⟩,⟨Z1193,Z4246,Z1193,Z1193⟩,⟨(R u37 Z1913 37),(R Z5097 u78 78),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2670 u56 56),Z5826,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R Z665 u78 78),Z3632,Z7128,(R Z665 u78 78)⟩,⟨Z1394,Z4384,Z1394,Z1394⟩,⟨Z2170,Z5212,Z2170,Z2170⟩,⟨(R u120 (R u104 Z2893 104) 120),Z6178,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z781,Z3824,Z7364,Z781⟩,⟨Z1535,Z4526,Z1535,Z1535⟩,⟨Z2355,Z5377,Z2355,Z2355⟩,⟨(R u108 Z3092 108),(R (R Z6744 u4 4) u68 68),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3276,(R (R Z6869 u4 4) u68 68),(R u65 Z28 65)⟩,⟨(R (R Z1038 u68 68) u88 88),(R Z4144 u78 78),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1801,Z4704,Z1801,Z1801⟩,⟨Z2568,Z5670,Z2568,Z2568⟩⟩,⟨⟨Z475,Z3463,Z6997,Z475⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4278,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u37 Z1971 37),(R Z5129 u78 78),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u37 Z2703 37),(R (R Z5962 u4 4) u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z683,Z3668,Z7182,Z683⟩,⟨(R u91 Z1426 91),Z4422,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2254 108),Z5278,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2933 121),(R Z6350 u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u8 Z797 8),Z3873,Z7444,(R u8 Z797 8)⟩,⟨(R u27 Z1564 27),Z4562,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2389,Z5409,Z2389,Z2389⟩,⟨(R u121 Z3143 121),(R (R Z6763 u4 4) u68 68),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3300,Z6885,(R u65 Z68 65)⟩,⟨Z1101,(R Z4178 u78 78),Z1101,Z1101⟩,⟨(R u108 Z1852 108),(R Z5059 u78 78),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2591,Z5700,Z2591,Z2591⟩⟩,⟨⟨(R u27 Z531 27),Z3525,(R Z7040 u85 85),(R u27 Z531 27)⟩,⟨Z1344,Z4314,Z1344,Z1344⟩,⟨(R u120 (R u104 Z2049 104) 120),(R Z5155 u78 78),(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R Z2779 u56 56),(R (R Z5992 u4 4) u68 68),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z731,Z3749,(R Z7216 u85 85),Z731⟩,⟨(R Z1495 u85 85),Z4458,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2270 108),Z5320,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2951 57),Z6556,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z883,Z3915,Z7512,Z883⟩,⟨Z1606,Z4592,Z1606,Z1606⟩,⟨Z2433,Z5462,Z2433,Z2433⟩,⟨Z3180,(R (R Z6783 u4 4) u68 68),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3327,Z6926,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1139,Z4210,Z1139,Z1139⟩,⟨(R u101 Z1891 101),(R Z5080 u78 78),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2641,Z5773,Z2641,Z2641⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3589,Z7076,(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1377 27),Z4350,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2143 u44 44),(R Z5180 u78 78),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R Z2827 u56 56),Z6034,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z761,Z3789,Z7287,Z761⟩,⟨Z1512,Z4490,Z1512,Z1512⟩,⟨(R u101 Z2317 101),Z5346,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6725 u4 4) u68 68),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z926,Z4078,(R Z7627 u85 85),Z926⟩,⟨(R Z1658 u88 88),Z4628,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u108 Z2467 108),Z5485,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3202,(R (R Z6804 u4 4) u68 68),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3258,(R (R Z6842 u4 4) u68 68),(R u1 Z16 1)⟩,⟨(R u91 Z979 91),(R Z4122 u78 78),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1759,Z4672,Z1759,Z1759⟩,⟨(R u121 Z2525 121),Z5564,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u24 (R u8 Z367 8) 24),Z3434,Z6956,(R u24 (R u8 Z367 8) 24)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4254,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1933 101) 104),(R Z5103 u78 78),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u120 Z2678 120),Z5841,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z670,Z3639,Z7135,Z670⟩,⟨(R u27 Z1398 27),Z4392,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2194 u44 44),Z5219,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z6194,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R u8 Z785 8),Z3835,Z7400,(R u8 Z785 8)⟩,⟨Z1544,Z4534,Z1544,Z1544⟩,⟨Z2367,Z5383,Z2367,Z2367⟩,⟨(R u108 Z3098 108),(R (R Z6748 u4 4) u68 68),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3288 u56 56),(R (R Z6873 u4 4) u68 68),(R u65 Z32 65)⟩,⟨Z1060,(R Z4152 u78 78),Z1060,Z1060⟩,⟨Z1814,Z4722,Z1814,Z1814⟩,⟨Z2574,Z5675,Z2574,Z2574⟩⟩,⟨⟨Z488,Z3491,Z7003,Z488⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4286,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z5135 u78 78),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u101 Z2732 101),(R (R Z5968 u4 4) u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z687,Z3713,Z7188,Z687⟩,⟨(R u91 Z1430 91),Z4430,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2258 108),Z5296,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2939 121),Z6394,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z822,Z3878,Z7455,Z822⟩,⟨(R u27 Z1571 27),Z4568,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2404,Z5424,Z2404,Z2404⟩,⟨Z3155,(R (R Z6768 u4 4) u68 68),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z88,(R u120 Z3305 120),Z6903,Z88⟩,⟨Z1105,(R Z4186 u78 78),Z1105,Z1105⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z5064 u78 78),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2597,Z5710,Z2597,Z2597⟩⟩,⟨⟨(R u91 Z550 91),Z3563,Z7052,(R u91 Z550 91)⟩,⟨Z1351,Z4322,Z1351,Z1351⟩,⟨(R u57 Z2067 57),(R Z5160 u78 78),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2784,(R (R Z6006 u4 4) u68 68),Z2784,Z2784⟩⟩,⟨⟨Z745,Z3756,Z7242,Z745⟩,⟨Z1500,Z4466,Z1500,Z1500⟩,⟨(R u108 Z2274 108),Z5326,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z2955 57),Z6680,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z898,Z4054,Z7527,Z898⟩,⟨(R u24 Z1626 24),Z4600,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2439,Z5466,Z2439,Z2439⟩,⟨Z3187,(R (R Z6789 u4 4) u68 68),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3337,Z6931,(R u8 Z261 8)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4218,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z1895 101),(R Z5085 u78 78),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2646,Z5780,Z2646,Z2646⟩⟩,⟨⟨Z603,Z3596,Z7090,Z603⟩,⟨(R u91 Z1381 91),Z4362,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2148,(R Z5185 u78 78),Z2148,Z2148⟩,⟨(R u120 Z2833 120),Z6048,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z768,Z3799,Z7297,Z768⟩,⟨Z1516,Z4502,Z1516,Z1516⟩,⟨Z2329,Z5356,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6729 u4 4) u68 68),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z930,Z4086,Z7694,Z930⟩,⟨(R u37 (R u1 Z1677 1) 37),Z4640,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2471,Z5491,Z2471,Z2471⟩,⟨Z3206,(R (R (R Z6809 u4 4) u68 68) u85 85),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3263,(R (R Z6846 u4 4) u68 68),(R u65 Z20 65)⟩,⟨Z989,(R Z4130 u78 78),Z989,Z989⟩,⟨Z1763,Z4684,Z1763,Z1763⟩,⟨Z2547,Z5596,Z2547,Z2547⟩⟩,⟨⟨(R u65 Z437 65),Z3441,(R Z6966 u85 85),(R u65 Z437 65)⟩,⟨(R u24 Z1202 24),Z4262,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u101 Z1937 101),(R Z5108 u78 78),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 Z2685 120),Z5851,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z675,Z3645,Z7162,Z675⟩,⟨(R u27 Z1402 27),Z4400,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2201 108),Z5249,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2924 57),Z6224,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z789,Z3859,(R Z7417 u85 85),Z789⟩,⟨(R Z1550 u78 78),Z4546,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R Z2378 u78 78),Z5394,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u57 Z3110 57),(R (R Z6753 u4 4) u68 68),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u120 Z3292 120),(R (R Z6877 u4 4) u68 68),(R u1 Z40 1)⟩,⟨Z1067,(R Z4160 u78 78),Z1067,Z1067⟩,⟨Z1821,Z4730,Z1821,Z1821⟩,⟨Z2583,Z5680,Z2583,Z2583⟩⟩,⟨⟨(R Z507 u78 78),Z3512,Z7024,(R Z507 u78 78)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4294,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1995 101),(R Z5139 u78 78),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2748 u85 85),(R (R Z5972 u4 4) u68 68),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z691,Z3719,Z7196,Z691⟩,⟨Z1461,Z4438,Z1461,Z1461⟩,⟨(R u108 Z2262 108),Z5312,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2943 121),(R Z6432 u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z3883,Z7476,(R (R Z827 u72 72) u78 78)⟩,⟨(R u91 Z1585 91),Z4580,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2415,Z5443,Z2415,Z2415⟩,⟨Z3166,(R (R Z6774 u4 4) u68 68),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3309,Z6911,(R u65 Z127 65)⟩,⟨(R u24 Z1109 24),Z4194,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u37 Z1879 37),(R Z5070 u78 78),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2618,Z5736,Z2618,Z2618⟩⟩,⟨⟨(R u91 Z558 91),Z3569,Z7058,(R u91 Z558 91)⟩,⟨Z1355,Z4332,Z1355,Z1355⟩,⟨(R u121 Z2102 121),(R Z5165 u78 78),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2792 120),(R (R Z6014 u4 4) u68 68),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z752,Z3762,Z7259,Z752⟩,⟨Z1504,Z4474,Z1504,Z1504⟩,⟨(R u37 Z2285 37),Z5330,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2975 121),(R (R Z6714 u4 4) u68 68),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z908,Z4062,(R Z7582 u85 85),Z908⟩,⟨Z1644,Z4612,Z1644,Z1644⟩,⟨(R Z2458 u44 44),Z5472,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3194,(R (R (R Z6793 u4 4) u68 68) u85 85),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),Z3375,Z6936,(R (R Z297 u72 72) u78 78)⟩,⟨Z1148,Z4226,Z1148,Z1148⟩,⟨(R u101 Z1899 101),(R Z5089 u78 78),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2651,Z5788,Z2651,Z2651⟩⟩,⟨⟨(R Z612 u68 68),Z3603,Z7094,(R Z612 u68 68)⟩,⟨(R u91 Z1385 91),Z4368,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2156 108),Z5193,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u120 Z2839 120),Z6064,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z773,Z3814,Z7309,Z773⟩,⟨Z1520,Z4510,Z1520,Z1520⟩,⟨Z2342,Z5363,Z2342,Z2342⟩,⟨Z3052,(R (R Z6733 u4 4) u68 68),Z3052,Z3052⟩⟩,⟨⟨Z934,Z4094,Z7727,Z934⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4648,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u104 Z2475 104),Z5497,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3210,(R (R (R Z6815 u4 4) u68 68) u85 85),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3268,(R (R Z6852 u4 4) u68 68),(R u65 Z24 65)⟩,⟨Z1019,(R Z4136 u78 78),Z1019,Z1019⟩,⟨Z1788,Z4692,Z1788,Z1788⟩,⟨Z2557,Z5653,Z2557,Z2557⟩⟩,⟨⟨Z455,Z3449,Z6986,Z455⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4270,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u101 Z1941 101),(R Z5114 u78 78),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2691 120),(R (R Z5954 u4 4) u68 68),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z679,Z3661,(R Z7175 u85 85),Z679⟩,⟨(R u91 Z1422 91),Z4414,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2250 108),Z5261,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2929 57),Z6306,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z793,Z3863,Z7434,Z793⟩,⟨(R u27 Z1554 27),Z4554,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2382,Z5401,Z2382,Z2382⟩,⟨(R u121 Z3136 121),(R (R Z6759 u4 4) u68 68),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3296,(R (R Z6881 u4 4) u68 68),(R u1 Z44 1)⟩,⟨(R u24 Z1097 24),(R Z4166 u78 78),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u108 Z1846 108),Z5003,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2587,Z5690,Z2587,Z2587⟩⟩,⟨⟨(R Z511 u78 78),Z3519,Z7031,(R Z511 u78 78)⟩,⟨Z1328,Z4306,Z1328,Z1328⟩,⟨(R u101 Z1999 101),(R Z5150 u78 78),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2775 u56 56),(R (R (R Z5980 u4 4) u68 68) u85 85),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z696,Z3742,Z7204,Z696⟩,⟨Z1473,Z4446,Z1473,Z1473⟩,⟨(R u108 Z2266 108),Z5316,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2947 57),Z6516,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z836 1),Z3888,(R Z7491 u85 85),(R u1 Z836 1)⟩,⟨(R u91 Z1592 91),Z4586,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2429,Z5448,Z2429,Z2429⟩,⟨Z3174,(R (R Z6778 u4 4) u68 68),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3319,Z6918,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1113,Z4202,Z1113,Z1113⟩,⟨(R u37 Z1885 37),(R Z5074 u78 78),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2627,Z5759,Z2627,Z2627⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3575,Z7067,(R (R Z587 u4 4) u44 44)⟩,⟨(R u27 Z1363 27),Z4342,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2135,(R Z5175 u78 78),Z2135,Z2135⟩,⟨Z2806,(R (R Z6022 u4 4) u68 68),Z2806,Z2806⟩⟩,⟨⟨Z757,Z3780,Z7279,Z757⟩,⟨Z1508,Z4482,Z1508,Z1508⟩,⟨(R u101 Z2310 101),Z5337,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2979 121),(R (R (R Z6718 u4 4) u68 68) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z920,Z4070,(R Z7594 u85 85),Z920⟩,⟨(R Z1654 u88 88),Z4620,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u104 Z2463 104),Z5478,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3198,(R (R Z6800 u4 4) u68 68),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3384,Z6943,(R Z347 u72 72)⟩,⟨(R u24 Z1155 24),Z4234,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u101 Z1904 101),(R Z5093 u78 78),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2661,Z5805,Z2661,Z2661⟩⟩,⟨⟨Z639,Z3615,(R Z7106 u85 85),Z639⟩,⟨(R u91 Z1390 91),Z4376,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2160,Z5199,Z2160,Z2160⟩,⟨(R u120 Z2886 120),Z6086,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z777,Z3820,Z7347,Z777⟩,⟨Z1527,Z4518,Z1527,Z1527⟩,⟨Z2350,Z5370,Z2350,Z2350⟩,⟨(R Z3075 u44 44),(R (R Z6738 u4 4) u68 68),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u27 Z945 27),Z4102,Z7738,(R u27 Z945 27)⟩,⟨Z1729,Z4656,Z1729,Z1729⟩,⟨(R u108 (R u104 Z2479 104) 108),Z5508,(R u108 (R u104 Z2479 104) 108),(R u108 (R u104 Z2479 104) 108)⟩,⟨Z3221,(R (R Z6830 u4 4) u68 68),Z3221,Z3221⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42880 ok42880)
