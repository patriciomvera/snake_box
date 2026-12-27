import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s34373 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099734106302) (lf 122056797306916) (lf 57349)) (node (lf 123708011454617) (lf 105563585773596) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100905971869) (lf 9150611991234194735176) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010329693) (lf 8707601867903835865096) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 110512261243017) (lf 3260687) (lf 7231970450385677025328) (lf 110512261243017)) (node (lf 3825541129) (lf 139650460008506) (lf 3825541129) (lf 3825541129)) (node (lf 11953868501719538221060) (lf 936825696293617676) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6913040457) (lf 90169349013516) (lf 6913040457) (lf 6913040457))) (node (node (lf 10268893331) (lf 3408215) (lf 10268893331) (lf 10268893331)) (node (lf 4362477609) (lf 9297969746852769595420) (lf 4362477609) (lf 4362477609)) (node (lf 15034097868) (lf 1071944679626792992) (lf 15034097868) (lf 15034097868)) (node (lf 7449976881) (lf 8191093037137563779086) (lf 7449976881) (lf 7449976881))) (node (node (lf 12684894365) (lf 837755301926486044) (lf 12684894365) (lf 12684894365)) (node (lf 16711622837) (lf 9371900844932887904296) (lf 16711622837) (lf 16711622837)) (node (lf 15101141145) (lf 1062957276212330564) (lf 15101141145) (lf 15101141145)) (node (lf 2023639) (lf 8191291202118238208026) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1204363) (lf 70926889590849) (lf 9445615761434799013924) (lf 1204363)) (node (lf 55528357437477) (lf 117658348077086) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575611) (lf 9372081023002843512934) (lf 12953575611) (lf 12953575611)) (node (lf 123710025113761) (lf 8117414143935113560072) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1206988890263601156) (lf 3211553) (lf 8117450201319434911804) (lf 1206988890263601156)) (node (lf 26941055082509) (lf 123159530176596) (lf 26941055082509) (lf 26941055082509)) (node (lf 15436791942) (lf 12013649934) (lf 15436791942) (lf 15436791942)) (node (lf 598057) (lf 7231916387398939181068) (lf 598057) (lf 598057))) (node (node (lf 10805780617) (lf 3391851) (lf 10805780617) (lf 10805780617)) (node (lf 1532083) (lf 8265105201110486532124) (lf 1532083) (lf 1532083)) (node (lf 1531287651155091538) (lf 1062939679261089828) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 958563) (lf 8781496933888400261134) (lf 958563) (lf 958563))) (node (node (lf 34636696870927) (lf 783718703467708456) (lf 34636696870927) (lf 34636696870927)) (node (lf 138001528610971) (lf 9298023798844391161900) (lf 138001528610971) (lf 138001528610971)) (node (lf 14967087323) (lf 1062970470351863900) (lf 14967087323) (lf 14967087323)) (node (lf 17114816699) (lf 8117306070738196004896) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11074117765) (lf 141303956119745) (lf 120958090969136) (lf 11074117765)) (node (lf 125906229469349) (lf 138549740404776) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738221944865) (lf 806234502379896840) (lf 35738221944865) (lf 35738221944865)) (node (lf 15772475619) (lf 9445732839631948070920) (lf 15772475619) (lf 15772475619))) (node (node (lf 95668115988618) (lf 3408183) (lf 8781713136357328388164) (lf 95668115988618)) (node (lf 130303739076749) (lf 139654620758136) (lf 130303739076749) (lf 130303739076749)) (node (lf 876623) (lf 846761396367941658) (lf 876623) (lf 876623)) (node (lf 8389500973) (lf 8781587004781436207116) (lf 8389500973) (lf 8389500973))) (node (node (lf 102815008792731) (lf 3391869) (lf 102815008792731) (lf 102815008792731)) (node (lf 516153) (lf 9150341752166807830558) (lf 516153) (lf 516153)) (node (lf 16443482325) (lf 14765416540) (lf 16443482325) (lf 16443482325)) (node (lf 1859795) (lf 6936696432321592819738) (lf 1859795) (lf 1859795))) (node (node (lf 87421577519247) (lf 1116998270033264704) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860061) (lf 9298276000423524368428) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839366271999406669852) (lf 7674476113383164837896) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224768189) (lf 8707655924293503942688) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 10134610055) (lf 3358983) (lf 130855037943876) (lf 10134610055)) (node (lf 11342766215) (lf 102266661453876) (lf 11342766215) (lf 11342766215)) (node (lf 141300197728433) (lf 1062947927477813256) (lf 141300197728433) (lf 141300197728433)) (node (lf 134706081079461) (lf 8117261023746805940236) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 12147990681) (lf 3293509) (lf 8781713150650979549278) (lf 12147990681)) (node (lf 131404458745999) (lf 8486258964412544385052) (lf 131404458745999) (lf 131404458745999)) (node (lf 13758931085) (lf 10737836064) (lf 13758931085) (lf 13758931085)) (node (lf 8523735147) (lf 7231817309306648477710) (lf 8523735147) (lf 8523735147))) (node (node (lf 33537319477261) (lf 12080734260) (lf 33537319477261) (lf 33537319477261)) (node (lf 1368215) (lf 9297942731852075089960) (lf 1368215) (lf 1368215)) (node (lf 14430150857) (lf 990888681219186736) (lf 14430150857) (lf 14430150857)) (node (lf 16712114389) (lf 129752707727386) (lf 16712114389) (lf 16712114389))) (node (node (lf 53328528793629) (lf 1135030260728823904) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557187765) (lf 8486529196882861523002) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701855) (lf 8117261021547782684680) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345000124) (lf 9445669802431304302624) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 548871) (lf 2105473) (lf 7231916400593078714404) (lf 548871)) (node (lf 1008911880453079196) (lf 123155772080156) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9298023808194401632412) (lf 8412724220483030745172) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329633) (lf 114358336749576) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 7379454317793297612932) (lf 3375385) (lf 8117450194722365145136) (lf 7379454317793297612932)) (node (lf 101716705222821) (lf 125357211287616) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026937276964864197) (lf 999897532962947084) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 843817) (lf 8117306059743079727116) (lf 843817) (lf 843817))) (node (node (lf 14429642899) (lf 3178845) (lf 14429642899) (lf 14429642899)) (node (lf 864788446912544936) (lf 9150422815860589019164) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430150867) (lf 12013830180) (lf 14430150867) (lf 14430150867)) (node (lf 8657952849) (lf 107761669537806) (lf 8657952849) (lf 8657952849))) (node (node (lf 121508719763613) (lf 1116978478823964700) (lf 121508719763613) (lf 121508719763613)) (node (lf 12416524441) (lf 9150620980841263448104) (lf 12416524441) (lf 12416524441)) (node (lf 1008923978503880856) (lf 990906273405468723) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17249018041) (lf 8191345245313766752282) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1089541) (lf 8658034785) (lf 8781587017975575740452) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 138549069316126) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325103) (lf 135800423866400) (lf 12819325103) (lf 12819325103)) (node (lf 15101304993) (lf 8191237149027105013768) (lf 15101304993) (lf 15101304993))) (node (node (lf 918820095354028164) (lf 3227941) (lf 8707863105269526151228) (lf 918820095354028164)) (node (lf 59926672416781) (lf 136353804124246) (lf 59926672416781) (lf 59926672416781)) (node (lf 4899512329) (lf 990890333842407438) (lf 4899512329) (lf 4899512329)) (node (lf 7449976939) (lf 8707655913298387664908) (lf 7449976939) (lf 7449976939))) (node (node (lf 1253513) (lf 3359091) (lf 1253513) (lf 1253513)) (node (lf 93091568025198314593337380) (lf 9150593952646429409308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916741) (lf 11811577904) (lf 14295916741) (lf 14295916741)) (node (lf 1007667) (lf 8707745986390446866446) (lf 1007667) (lf 1007667))) (node (node (lf 86441664369572614550798358) (lf 1116988374428614702) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1126003273486450842) (lf 9150485875051465343020) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14967070931) (lf 1153057309057876060) (lf 14967070931) (lf 14967070931)) (node (lf 2072701) (lf 96767761055776) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221798021) (lf 1157564759124213952) (lf 140749300564016) (lf 13221798021)) (node (lf 125905692565637) (lf 102266124582956) (lf 125905692565637) (lf 125905692565637)) (node (lf 96716463925156082222497824) (lf 792708304630841352) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876069) (lf 7231763265011608305676) (lf 1876069) (lf 1876069))) (node (node (lf 5570256915) (lf 3440955) (lf 8707854109065387671632) (lf 5570256915)) (node (lf 1062946280693858444) (lf 8264852999531353325596) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925325) (lf 936847139119169562) (lf 1925325) (lf 1925325)) (node (lf 130307900350637) (lf 8781641047976964751372) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 6862900449933387776138) (lf 3359103) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 93696104730989123072213014) (lf 9297933719155262193694) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104422856248672278) (lf 15838576691) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389599349) (lf 8707583863400931000346) (lf 8389599349) (lf 8389599349))) (node (node (lf 122608365592731) (lf 1117002668079775816) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738221912093) (lf 9298276001523035996206) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218709) (lf 5682236760618164142088) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719085) (lf 8707709967489032486944) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1368199) (lf 3211529) (lf 129756331606096) (lf 1368199)) (node (lf 11745419399) (lf 125356405981236) (lf 11745419399) (lf 11745419399)) (node (lf 141300197695649) (lf 806222408020246540) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099008066820260004) (lf 9445426597056309575692) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 14295474309) (lf 3293515) (lf 14295474309) (lf 14295474309)) (node (lf 1071961176731410574) (lf 6641602571436743295004) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8707854109071898083468) (lf 846764694902824992) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 6051252710184853962766) (lf 8523735087) (lf 8523735087))) (node (node (lf 10478164998020239958042) (lf 14228217940) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4362543157) (lf 9297996775047603634216) (lf 4362543157) (lf 4362543157)) (node (lf 16711950551) (lf 1153019922709741616) (lf 16711950551) (lf 16711950551)) (node (lf 16980549813) (lf 7674638252865355120666) (lf 16980549813) (lf 16980549813))) (node (node (lf 53328528777241) (lf 1117019160754192486) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399665325) (lf 8265042170506912530496) (lf 103916399665325) (lf 103916399665325)) (node (lf 105785658228184424664186910) (lf 6493974564656153624584) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 2089087) (lf 9445723845626832846880) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023841345) (lf 8781442902787499622436) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 138548935098396) (lf 2617548835) (lf 2617548835)) (node (lf 4362592315) (lf 9372062998708729348180) (lf 4362592315) (lf 4362592315)) (node (lf 70925010214945) (lf 130851011411976) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 122891) (lf 3195163) (lf 8191291214212866113584) (lf 122891)) (node (lf 6789194545579406164104) (lf 116561655005256) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1026937276964839556) (lf 1112518859728715788) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 991333) (lf 103363488743436) (lf 991333) (lf 991333))) (node (node (lf 7895918115861830975622) (lf 3162463) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105564995961000) (lf 8265042150715703230492) (lf 105564995961000) (lf 105564995961000)) (node (lf 14430134419) (lf 846766893926080548) (lf 14430134419) (lf 14430134419)) (node (lf 893009) (lf 130851414065166) (lf 893009) (lf 893009))) (node (node (lf 121508719730829) (lf 900806796221415454) (lf 121508719730829) (lf 121508719730829)) (node (lf 1531963) (lf 9372062974519473537064) (lf 1531963) (lf 1531963)) (node (lf 1117015867118911640) (lf 1062963873282097232) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8389615675) (lf 8781650062872800903194) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483134469) (lf 141304359002361) (lf 8707863092075386617892) (lf 2483134469)) (node (lf 99517145063587) (lf 98967321215016) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325167) (lf 135804584968243) (lf 17114325167) (lf 17114325167)) (node (lf 17248821457) (lf 8191291192222633558024) (lf 17248821457) (lf 17248821457))) (node (node (lf 1171471) (lf 3506479) (lf 8781587035567761784900) (lf 1171471)) (node (lf 59927477723149) (lf 138553498501216) (lf 59927477723149) (lf 59927477723149)) (node (lf 13490495625) (lf 1071955127135223822) (lf 13490495625) (lf 13490495625)) (node (lf 13355992209000642732130) (lf 8117450174931155845132) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 12416458905) (lf 3375481) (lf 12416458905) (lf 12416458905)) (node (lf 12685090997) (lf 9150611967044938924060) (lf 12685090997) (lf 12685090997)) (node (lf 14295916741) (lf 12617932860) (lf 14295916741) (lf 14295916741)) (node (lf 2007267) (lf 8707863079980758712334) (lf 2007267) (lf 2007267))) (node (node (lf 88521357615247) (lf 1135006071473012788) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026797) (lf 9150539918246993887276) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846119067) (lf 1153052358504087662) (lf 16846119067) (lf 16846119067)) (node (lf 68726792364093) (lf 120957017227296) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2617319431) (lf 3195139) (lf 122058407919676) (lf 2617319431)) (node (lf 8412490009117514285188) (lf 117659287601196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691421857) (lf 882803942382665736) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315693605) (lf 9445372553860781031436) (lf 7315693605) (lf 7315693605))) (node (node (lf 1728659) (lf 3350935) (lf 8781650092559614853200) (lf 1728659)) (node (lf 61026184060943) (lf 6346436651858344083484) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925259) (lf 990890334647713818) (lf 1925259) (lf 1925259)) (node (lf 139104127393965) (lf 9445732841830971326476) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 8043618172539877081226) (lf 3506559) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515671) (lf 9298113863140357341214) (lf 1515671) (lf 1515671)) (node (lf 1761491) (lf 15972810803) (lf 1761491) (lf 1761491)) (node (lf 8389566565) (lf 8707601877799440515098) (lf 8389566565) (lf 8389566565))) (node (node (lf 8191075032088930599054) (lf 1117009265149542484) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570810925) (lf 9150422829054728552500) (lf 68723570810925) (lf 68723570810925)) (node (lf 8265136760400524181660) (lf 7231763262812585050120) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224653501) (lf 8191237162221244547104) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 9740061028098481635332) (lf 3195149) (lf 129757136912476) (lf 9740061028098481635332)) (node (lf 1384489) (lf 139650057355316) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595545760) (lf 1112479277309526028) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1099008066820014244) (lf 6936696424625011425292) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 954862087519273106) (lf 3244369) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 26941189365801) (lf 9150359765465805717532) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449862223) (lf 1112503467907874848) (lf 7449862223) (lf 7449862223)) (node (lf 139654017663206) (lf 7231844330904412749838) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 121506840682651) (lf 16912572540) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362543129) (lf 8486403086197690269736) (lf 4362543129) (lf 4362543129)) (node (lf 16711868569) (lf 1062952878165819452) (lf 16711868569) (lf 16711868569)) (node (lf 9298276040562678857908) (lf 8707709964190497603610) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10625756967207516209176) (lf 92369177608216) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100906021021) (lf 9371954901322555981888) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699579551) (lf 8117288043145546956808) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457101795695841518534718) (lf 8781713116566119088160) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335429) (lf 8658083905) (lf 8117450188125295378468) (lf 1335429)) (node (lf 15235080355) (lf 95668115193886) (lf 15235080355) (lf 15235080355)) (node (lf 8523341883) (lf 9150621013826612281444) (lf 8523341883) (lf 8523341883)) (node (lf 123710025212065) (lf 8117360100739585015816) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1269899) (lf 3359007) (lf 8707854091473201627184) (lf 1269899)) (node (lf 828759099802173576) (lf 126457259802696) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15503908999) (lf 806229005224329230) (lf 15503908999) (lf 15503908999)) (node (lf 8120999977) (lf 122055186694156) (lf 8120999977) (lf 8120999977))) (node (node (lf 10805780631) (lf 3342687) (lf 10805780631) (lf 10805780631)) (node (lf 483379) (lf 9298059818845317169180) (lf 483379) (lf 483379)) (node (lf 51132995625029) (lf 990882084149420068) (lf 51132995625029) (lf 51132995625029)) (node (lf 1056817) (lf 8117360104038119899150) (lf 1056817) (lf 1056817))) (node (node (lf 52229017165851) (lf 1134993976845107230) (lf 52229017165851) (lf 52229017165851)) (node (lf 94905178124558541550665754) (lf 9297969755648862617644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8255168603) (lf 1153035865829670992) (lf 8255168603) (lf 8255168603)) (node (lf 16980599003) (lf 9445804907121590779930) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1122437) (lf 141304358772929) (lf 9445804912619148918820) (lf 1122437)) (node (lf 125906229436579) (lf 123156577386536) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738356260913) (lf 693629112828510216) (lf 35738356260913) (lf 35738356260913)) (node (lf 9445746397716005126304) (lf 8707854069482969071624) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 9961593105864873598986) (lf 3391797) (lf 9445723865418042146884) (lf 9961593105864873598986)) (node (lf 103915728511117) (lf 138553766936676) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 806234503587856410) (lf 14027399365) (lf 14027399365)) (node (lf 16040943843) (lf 9445615748240659480588) (lf 16040943843) (lf 16040943843))) (node (node (lf 85231410240267290920763402) (lf 3506553) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16443220149) (lf 9298275991627431346204) (lf 16443220149) (lf 16443220149)) (node (lf 16443416773) (lf 13960110160) (lf 16443416773) (lf 16443416773)) (node (lf 2023651) (lf 9445795893325266255886) (lf 2023651) (lf 2023651))) (node (node (lf 122606352326807) (lf 954868683447631936) (lf 122606352326807) (lf 122606352326807)) (node (lf 33539064504349) (lf 9371954890327439704108) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057749) (lf 76974940848136) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672121417788) (lf 140748226822176) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9597689991) (lf 3326211) (lf 114362363281476) (lf 9597689991)) (node (lf 1368103) (lf 138550008840236) (lf 1368103) (lf 1368103)) (node (lf 141300197744801) (lf 990866690986631176) (lf 141300197744801) (lf 141300197744801)) (node (lf 130307497681093) (lf 6493947545257412608012) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 12147957907) (lf 3178821) (lf 8707863122861712195676) (lf 12147957907)) (node (lf 105015240155279) (lf 7822176177757792567324) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906513101) (lf 1071955127940530202) (lf 15906513101) (lf 15906513101)) (node (lf 1135037413930401964) (lf 6051225688587089690638) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 51129505521691) (lf 10604339230) (lf 51129505521691) (lf 51129505521691)) (node (lf 1466519) (lf 7822194198753371848744) (lf 1466519) (lf 1466519)) (node (lf 14967038163) (lf 17181335680) (lf 14967038163) (lf 14967038163)) (node (lf 7852564533) (lf 107762474844186) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191210140077751713934) (lf 1135024763170685014) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95509714830349899919687724) (lf 9298023806540972556346) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9298167940976408625308) (lf 84671522357256) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139104664395965) (lf 8117504229121800667168) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9740205152083657170948) (lf 3326221) (lf 140752387571806) (lf 9740205152083657170948)) (node (lf 3288670245) (lf 125356808634426) (lf 3288670245) (lf 3288670245)) (node (lf 565315) (lf 882803942651101196) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 8191075021639542636556) (lf 16040911015) (lf 16040911015))) (node (node (lf 1677910035) (lf 3391829) (lf 1677910035) (lf 1677910035)) (node (lf 4362477615) (lf 9297942725255005323292) (lf 4362477615) (lf 4362477615)) (node (lf 1513262256791076936) (lf 1062937480237834272) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1144045712696983726) (lf 90169483231246) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 103914386186381) (lf 1116976279800709144) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639513) (lf 8265096200508301541416) (lf 8120639513) (lf 8120639513)) (node (lf 16711852233) (lf 990899682174271556) (lf 16711852233) (lf 16711852233)) (node (lf 974935) (lf 8191237158922709663770) (lf 974935) (lf 974935))) (node (node (lf 123708011454623) (lf 92369446043676) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557073053) (lf 8412670170690432434248) (lf 106115557073053) (lf 106115557073053)) (node (lf 1144037465621446814) (lf 90169080578056) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 140204578824415) (lf 103365099356196) (lf 140204578824415) (lf 140204578824415)))))) (node (node (node (node (node (lf 155653) (lf 9445881521099733975230) (lf 129753378816036) (lf 155653)) (node (lf 864779649745649816) (lf 109961632350236) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100905906333) (lf 9298185943824139583560) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690051105) (lf 96766150443016) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 756688309476966532) (lf 3326223) (lf 8117414165925346115632) (lf 756688309476966532)) (node (lf 97318121824421) (lf 109964048269376) (lf 97318121824421) (lf 97318121824421)) (node (lf 11953940559313576148996) (lf 1112503466565697548) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6913040425) (lf 6493992581253686394892) (lf 6913040425) (lf 6913040425))) (node (node (lf 10671562903) (lf 3424599) (lf 10671562903) (lf 10671562903)) (node (lf 11215908654132681343016) (lf 7084387479601361141788) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15034097864) (lf 1112519960582537248) (lf 15034097864) (lf 15034097864)) (node (lf 1056879) (lf 9445471634152094990350) (lf 1056879) (lf 1056879))) (node (node (lf 14832378013) (lf 864776899690758172) (lf 14832378013) (lf 14832378013)) (node (lf 12953526441) (lf 9298167911833444024360) (lf 12953526441) (lf 12953526441)) (node (lf 16711950489) (lf 1071964475467087940) (lf 16711950489) (lf 16711950489)) (node (lf 13872528070710259515448) (lf 8707800036183045177370) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1335435) (lf 8658067553) (lf 8117504231320823922724) (lf 1335435)) (node (lf 55528894308389) (lf 123155906297886) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575599) (lf 9372081032898448162936) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490593) (lf 8707709954294892953608) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1206988891270258698) (lf 3277089) (lf 8781532987974186729532) (lf 1206988891270258698)) (node (lf 59926672416805) (lf 125358553464916) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 1112485874513608718) (lf 1646665) (lf 1646665)) (node (lf 8120770601) (lf 7674638245168773726220) (lf 8120770601) (lf 8120770601))) (node (node (lf 12416458905) (lf 3244397) (lf 12416458905) (lf 12416458905)) (node (lf 1466531) (lf 9150548916650155622428) (lf 1466531) (lf 1466531)) (node (lf 1531287650685304900) (lf 1062947929356861476) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 958547) (lf 7674728318260832927758) (lf 958547) (lf 958547))) (node (node (lf 52228882915343) (lf 864783496760524840) (lf 52228882915343) (lf 52228882915343)) (node (lf 855787295844221082) (lf 7896107278036934131756) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853203) (lf 1112518865097424988) (lf 14832853203) (lf 14832853203)) (node (lf 16846250171) (lf 8191093047033168429088) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221601413) (lf 1157564759124410592) (lf 122057602613296) (lf 13221601413)) (node (lf 125905424130181) (lf 139649252048936) (lf 125905424130181) (lf 125905424130181)) (node (lf 70922862567473) (lf 9127223304) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504007331) (lf 9445804897225986129928) (lf 15504007331) (lf 15504007331))) (node (node (lf 783713206178758790) (lf 3424567) (lf 9445795923012080205892) (lf 783713206178758790)) (node (lf 130304812884109) (lf 139654889193596) (lf 130304812884109) (lf 130304812884109)) (node (lf 876635) (lf 846775146571595802) (lf 876635) (lf 876635)) (node (lf 68726792429613) (lf 9445669791436188024844) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 120407194837147) (lf 3416479) (lf 120407194837147) (lf 120407194837147)) (node (lf 516147) (lf 7822194193255813709854) (lf 516147) (lf 516147)) (node (lf 16443416773) (lf 14898937907) (lf 16443416773) (lf 16443416773)) (node (lf 1859763) (lf 7231844337501482516506) (lf 1859763) (lf 1859763))) (node (node (lf 122606218076311) (lf 1135012668542779456) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738221977645) (lf 9372062976718496792620) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839492374438441861148) (lf 8117197971152999383048) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067180253) (lf 7231970441589584003104) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 140750642741316) (lf 11208351879)) (node (lf 15503532199) (lf 105565196386356) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728417) (lf 1112518859460280328) (lf 141300197728417) (lf 141300197728417)) (node (lf 130307497435301) (lf 8191048000041778364428) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14295474329) (lf 3342661) (lf 9445795937305731367006) (lf 14295474329)) (node (lf 855780697969049742) (lf 9150341751067296202780) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15906611405) (lf 12013797408) (lf 15906611405) (lf 15906611405)) (node (lf 7449960495) (lf 8117261024846317568014) (lf 7449960495) (lf 7449960495))) (node (node (lf 51129505521677) (lf 12483387450) (lf 51129505521677) (lf 51129505521677)) (node (lf 2023591) (lf 7379535391378320605224) (lf 2023591) (lf 2023591)) (node (lf 16711868629) (lf 1112510066051481648) (lf 16711868629) (lf 16711868629)) (node (lf 16712114357) (lf 130852219371546) (lf 16712114357) (lf 16712114357))) (node (node (lf 35736342749209) (lf 1144037459983581280) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187757) (lf 9298185936127558189114) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825364418591) (lf 8191047997842755108872) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513899808129212) (lf 8191345248612301635616) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 286739) (lf 70927023841401) (lf 7674638258362913259556) (lf 286739)) (node (lf 1008911880453079192) (lf 125354795368476) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9298010295745849426076) (lf 9298185950421209350228) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010313297) (lf 120955406614536) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 900812294652502150) (lf 3408153) (lf 8191237171017337569328) (lf 900812294652502150)) (node (lf 97318121808009) (lf 136352327729216) (lf 97318121808009) (lf 97318121808009)) (node (lf 954875284611965060) (lf 1062926485121556492) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8121016393) (lf 8707601870102859120652) (lf 8121016393) (lf 8121016393))) (node (node (lf 10671546503) (lf 3195229) (lf 10671546503) (lf 10671546503)) (node (lf 864788446912544936) (lf 9297996768450533867548) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698586323) (lf 792723697793630244) (lf 14698586323) (lf 14698586323)) (node (lf 8657952817) (lf 114358739402766) (lf 8657952817) (lf 8657952817))) (node (node (lf 12684861581) (lf 1134992877333479452) (lf 12684861581) (lf 12684861581)) (node (lf 16711622825) (lf 9298194933431208296488) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867253227672) (lf 1112510068198965328) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1153058410315284664) (lf 8707854079378573721626) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 872488965) (lf 8658034753) (lf 9445669804630327558180) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 139648580960286) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325087) (lf 98417297514532) (lf 12819325087) (lf 12819325087)) (node (lf 141302345474257) (lf 8707745983091911983112) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 918828891447050372) (lf 3309861) (lf 8117504248913009967172) (lf 918828891447050372)) (node (lf 33538124849165) (lf 139652339056726) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416009) (lf 999897533097164814) (lf 5436416009) (lf 5436416009)) (node (lf 8255283307) (lf 7231970430594467725324) (lf 8255283307) (lf 8255283307))) (node (node (lf 1515673) (lf 3391859) (lf 1515673) (lf 1515673)) (node (lf 11363716799950966136882) (lf 9298167905236374257692) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1745107) (lf 12013928496) (lf 1745107) (lf 1745107)) (node (lf 111830139851395718072385586) (lf 9445615749340171108366) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 86441664369572614550765582) (lf 864790093830291508) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1126004372998078618) (lf 9298059827641410191404) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846151899) (lf 1071978769118249054) (lf 16846151899) (lf 16846151899)) (node (lf 70926889492573) (lf 103364830920736) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1105927) (lf 1157564758855778496) (lf 107764756545596) (lf 1105927)) (node (lf 125906229436549) (lf 105564659515436) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228421268288241712) (lf 806241099449761800) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6778806341) (lf 8190993956846249820172) (lf 6778806341) (lf 6778806341))) (node (node (lf 10109185075051814371347) (lf 3522875) (lf 8781641085360360095824) (lf 10109185075051814371347)) (node (lf 1062952877965025420) (lf 8412426952121298173980) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1679499) (lf 936833392875012122) (lf 1679499) (lf 1679499)) (node (lf 139104127590605) (lf 9445723834631716569100) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 8043492070650799079562) (lf 3383707) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515699) (lf 9371720695450234617886) (lf 1515699) (lf 1515699)) (node (lf 1540295949585891350) (lf 15839158380) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8121131109) (lf 90170288537626) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218043535) (lf 1135017066589290568) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311917) (lf 9372080992216517935150) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218653) (lf 78074452492296) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719069) (lf 8781496943784004911136) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1122313) (lf 3227913) (lf 130855843250256) (lf 1122313)) (node (lf 15503581351) (lf 126455917625396) (lf 15503581351) (lf 15503581351)) (node (lf 141300197630113) (lf 806229005090111500) (lf 141300197630113) (lf 141300197630113)) (node (lf 1062975421309026468) (lf 6051252709085342334988) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 14295670941) (lf 3342667) (lf 14295670941) (lf 14295670941)) (node (lf 8781505959783715618958) (lf 6862963500321660567580) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6376005711) (lf 882803943993278496) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324271) (lf 87970459942926) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10805813403) (lf 15033524320) (lf 10805813403) (lf 10805813403)) (node (lf 3825639465) (lf 7379562412976084877352) (lf 3825639465) (lf 3825639465)) (node (lf 15101255833) (lf 882808893070671932) (lf 15101255833) (lf 15101255833)) (node (lf 16443547861) (lf 8117360110635189665818) (lf 16443547861) (lf 16443547861))) (node (node (lf 53330676293657) (lf 1135043454868357240) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021045) (lf 9150485886046581620800) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424664121374) (lf 6936696422425988169736) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023726687) (lf 8707863089876363362336) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 1106053) (lf 8658083961) (lf 7231970443788607258660) (lf 1106053)) (node (lf 6644080675) (lf 139648446742556) (lf 6644080675) (lf 6644080675)) (node (lf 4362592287) (lf 9372081013107238862932) (lf 4362592287) (lf 4362592287)) (node (lf 15101321437) (lf 140746616209416) (lf 15101321437) (lf 15101321437))) (node (node (lf 221195) (lf 3277083) (lf 8707800048277673082928) (lf 221195)) (node (lf 828759099802173604) (lf 117661166649416) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15503909065) (lf 1071955127001006092) (lf 15503909065) (lf 15503909065)) (node (lf 827465) (lf 107761535320076) (lf 827465) (lf 827465))) (node (node (lf 1253401) (lf 3211615) (lf 1253401) (lf 1253401)) (node (lf 105564995944616) (lf 8412616103305648078876) (lf 105564995944616) (lf 105564995944616)) (node (lf 14698569875) (lf 936838887815667748) (lf 14698569875) (lf 14698569875)) (node (lf 892977) (lf 140747018862606) (lf 892977) (lf 892977))) (node (node (lf 8117414157133615939724) (lf 963857191004717086) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 67624059232283) (lf 9372080988917983051816) (lf 67624059232283) (lf 67624059232283)) (node (lf 1794139) (lf 1112518864292118608) (lf 1794139) (lf 1794139)) (node (lf 8523833403) (lf 9445732849527552720922) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630618117) (lf 141304359002337) (lf 8781650068370359042084) (lf 4630618117)) (node (lf 125905424130211) (lf 102265856147496) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325151) (lf 806221308240166920) (lf 17114325151) (lf 17114325151)) (node (lf 15101206689) (lf 8707800026287440527368) (lf 15101206689) (lf 15101206689))) (node (node (lf 9961448981879698046982) (lf 3178801) (lf 9445669822222513602628) (lf 9961448981879698046982)) (node (lf 103915728511141) (lf 139653010145376) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712329) (lf 1153057303823384590) (lf 1712329) (lf 1712329)) (node (lf 16040960235) (lf 8191237151226128269324) (lf 16040960235) (lf 16040960235))) (node (node (lf 12416393353) (lf 3408249) (lf 12416393353) (lf 12416393353)) (node (lf 12416622757) (lf 9298185919634883772444) (lf 12416622757) (lf 12416622757)) (node (lf 14832804037) (lf 13154803780) (lf 14832804037) (lf 14832804037)) (node (lf 2007251) (lf 8781650056275731136526) (lf 2007251) (lf 2007251))) (node (node (lf 105014166282395) (lf 1116994971498381370) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026781) (lf 9371900847131911159852) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029675162) (lf 1153057310265835630) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 122056528871456) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1543626759) (lf 3227907) (lf 129754989428796) (lf 1543626759)) (node (lf 8412526037914533249156) (lf 123156845821996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744829) (lf 936823494652878856) (lf 141300197744829) (lf 141300197744829)) (node (lf 7852564549) (lf 5903651734897633214476) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403111059) (lf 3408193) (lf 8781713142954398154832) (lf 10403111059)) (node (lf 11142328850567662002214) (lf 6420223628153316507676) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 128657491853450) (lf 999883785980239898) (lf 128657491853450) (lf 128657491853450)) (node (lf 1135037413930598604) (lf 8781713105571002810380) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1286173) (lf 3539327) (lf 1286173) (lf 1286173)) (node (lf 2023609) (lf 9298185920734395400222) (lf 2023609) (lf 2023609)) (node (lf 1827031) (lf 15973376110) (lf 1827031) (lf 1827031)) (node (lf 8389566549) (lf 8781388854094412939290) (lf 8389566549) (lf 8389566549))) (node (node (lf 8191210140627843104918) (lf 1135023663659057236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570810909) (lf 9297996781644673400884) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344028) (lf 8707502788712033533960) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224522429) (lf 8707745996286051516448) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 9740205143286557491204) (lf 3244301) (lf 130856648556636) (lf 9740205143286557491204)) (node (lf 22542605918217) (lf 105565599039546) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445602264933595480224) (lf 12013633548) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13208400242012121219110) (lf 7231844329804901122060) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 954862087250788484) (lf 3260753) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 35737416622125) (lf 9297933718055750565916) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989263) (lf 990879885126164512) (lf 6375989263) (lf 6375989263)) (node (lf 131407344877742) (lf 8191075022739054264334) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10537361549) (lf 17046790270) (lf 10537361549) (lf 10537361549)) (node (lf 8120705081) (lf 9150485872852442087464) (lf 8120705081) (lf 8120705081)) (node (lf 15101239497) (lf 1062952874139287612) (lf 15101239497) (lf 15101239497)) (node (lf 991351) (lf 8781496940485470027802) (lf 991351) (lf 991351))) (node (node (lf 106113677910173) (lf 94568200896536) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557138605) (lf 9298276011418640646208) (lf 106115557138605) (lf 106115557138605)) (node (lf 1144037465621479638) (lf 8191075019440519381000) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304358985967) (lf 9445795903220870905888) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1138823) (lf 70927023611969) (lf 8191237164420267802660) (lf 1138823)) (node (lf 1017911383462019235) (lf 98966650126366) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228243487) (lf 9298194966416557129828) (lf 4228243487) (lf 4228243487)) (node (lf 15101321425) (lf 8191147077034557440008) (lf 15101321425) (lf 15101321425))) (node (node (lf 1155085) (lf 3440927) (lf 8707863098672456384560) (lf 1155085)) (node (lf 828759099802157192) (lf 136352864600136) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 15436792008) (lf 806234502782550030) (lf 15436792008) (lf 15436792008)) (node (lf 6778593321) (lf 129751768203276) (lf 6778593321) (lf 6778593321))) (node (node (lf 10268893321) (lf 3514795) (lf 10268893321) (lf 10268893321)) (node (lf 417827) (lf 8412670146501176623132) (lf 417827) (lf 417827)) (node (lf 64327672045637) (lf 1112510065246175268) (lf 64327672045637) (lf 64327672045637)) (node (lf 663601) (lf 8191147080333092323342) (lf 663601) (lf 663601))) (node (node (lf 18144022421519) (lf 1144001176099864606) (lf 18144022421519) (lf 18144022421519)) (node (lf 105016045559963) (lf 7084387488397454164012) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376087579) (lf 1153035862407045200) (lf 6376087579) (lf 6376087579)) (node (lf 16980598971) (lf 90170691190816) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11074084997) (lf 141304224751841) (lf 103365904662576) (lf 11074084997)) (node (lf 99517413531813) (lf 125355600674856) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862583841) (lf 806229004821676040) (lf 70922862583841) (lf 70922862583841)) (node (lf 15504023779) (lf 8781641045777941495816) (lf 15504023779) (lf 15504023779))) (node (node (lf 96217938911367) (lf 3506485) (lf 8707863109667572662340) (lf 96217938911367)) (node (lf 130304812916909) (lf 136354877866086) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490495625) (lf 10335182874) (lf 13490495625) (lf 13490495625)) (node (lf 16846282987) (lf 8117504218126684389388) (lf 16846282987) (lf 16846282987))) (node (node (lf 85232590831888008332066826) (lf 3187075) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16443154597) (lf 9372062967922403770396) (lf 16443154597) (lf 16443154597)) (node (lf 1745093) (lf 13959618640) (lf 1745093) (lf 1745093)) (node (lf 2023603) (lf 9445804900524521013262) (lf 2023603) (lf 2023603))) (node (node (lf 105014166282383) (lf 963875882702389312) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860085) (lf 8486529189186280128556) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555767837) (lf 6493884492663606050824) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792886373586534460) (lf 7674638256163890004000) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 120959433146436) (lf 10134560903)) (node (lf 3154452519) (lf 139649520484396) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171377) (lf 990890333439754248) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307497681061) (lf 6936669403027247153164) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 12147990675) (lf 3195205) (lf 9445732885811436437596) (lf 12147990675)) (node (lf 131404458762415) (lf 7895963154052764991516) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027432077) (lf 1112519960179884058) (lf 14027432077) (lf 14027432077)) (node (lf 9298226494919463764140) (lf 84671925010446) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 33537051025421) (lf 11275427880) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564839) (lf 7895981175048344272936) (lf 1564839) (lf 1564839)) (node (lf 14430134423) (lf 846775148047990832) (lf 14430134423) (lf 14430134423)) (node (lf 7852433461) (lf 114359544709146) (lf 7852433461) (lf 7852433461))) (node (node (lf 1318945) (lf 1144031962425442390) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899919622172) (lf 8265042167208377647162) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1826911) (lf 6493947543058389352456) (lf 1826911) (lf 1826911)) (node (lf 139104127525053) (lf 8191291205416773091360) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 92919001325703) (lf 3162383) (lf 130857722298476) (lf 92919001325703)) (node (lf 31338833158153) (lf 126456320278586) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 1112496869495832588) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 8707583855704349605900) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 2080579607) (lf 3424597) (lf 2080579607) (lf 2080579607)) (node (lf 35737416605737) (lf 6862999529118679597084) (lf 35737416605737) (lf 35737416605737)) (node (lf 123159329734856) (lf 1062947929088426016) (lf 123159329734856) (lf 123159329734856)) (node (lf 909421) (lf 6493992582353198022670) (lf 909421) (lf 909421))) (node (node (lf 121506572230797) (lf 1134990678310223896) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526453) (lf 8486457129393218813992) (lf 12953526453) (lf 12953526453)) (node (lf 14295834777) (lf 1112510067393658948) (lf 14295834777) (lf 14295834777)) (node (lf 2040055) (lf 8781532969282489057306) (lf 2040055) (lf 2040055))) (node (node (lf 106113677893785) (lf 94568469331996) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472877) (lf 9298113886230101524552) (lf 139101174472877) (lf 139101174472877)) (node (lf 1144036915530088606) (lf 6493992579054663139336) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 140204578824383) (lf 107763145932836) (lf 140204578824383) (lf 140204578824383)))))) (node (node (node (node (node (lf 155655) (lf 9445881518900173848766) (lf 130852890460196) (lf 155655)) (node (lf 1008894837821505688) (lf 116558702215196) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7084401006900703232156) (lf 9150620998433449492552) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010329681) (lf 103363220307976) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 900803497552822404) (lf 3358995) (lf 8191201142220318539824) (lf 900803497552822404)) (node (lf 92919941079177) (lf 117660629778496) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940565910645915652) (lf 990890333708189708) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 991335) (lf 7231862344203410636812) (lf 991335) (lf 991335))) (node (node (lf 14429659287) (lf 3490135) (lf 14429659287) (lf 14429659287)) (node (lf 106114751783081) (lf 7379535384781250838556) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167571) (lf 1153009474127421472) (lf 5839167571) (lf 5839167571)) (node (lf 909393) (lf 96766553096206) (lf 909393) (lf 909393))) (node (node (lf 103914654638221) (lf 900805696709787676) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526425) (lf 8486529186987256873000) (lf 12953526425) (lf 12953526425)) (node (lf 16711753881) (lf 1153029268759904324) (lf 16711753881) (lf 16711753881)) (node (lf 17249018101) (lf 8781587012478017601562) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1335443) (lf 8658067521) (lf 8191291207615796346916) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 125354929586206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 135798813253640) (lf 12953575583) (lf 12953575583)) (node (lf 15101305041) (lf 7674728314962298044424) (lf 15101305041) (lf 15101305041))) (node (node (lf 9887652997285959254020) (lf 3326241) (lf 8707854098070271393852) (lf 9887652997285959254020)) (node (lf 33538393350157) (lf 138552693194836) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436416069) (lf 846775145766289422) (lf 5436416069) (lf 5436416069)) (node (lf 13282196221107966115880) (lf 8117360102938608271372) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 1319065) (lf 3309933) (lf 1319065) (lf 1319065)) (node (lf 1466515) (lf 9371909845535072895004) (lf 1466515) (lf 1466515)) (node (lf 1531287651155091524) (lf 1071955128611618852) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 958515) (lf 8117450176030667472910) (lf 958515) (lf 958515))) (node (node (lf 52228882882575) (lf 1144006673658003496) (lf 52228882882575) (lf 52228882882575)) (node (lf 1126004373065261234) (lf 8265042159511796252716) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16846135515) (lf 1071977669606621276) (lf 16846135515) (lf 16846135515)) (node (lf 16846119099) (lf 8707601881097975398432) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1351813) (lf 1157564759124410560) (lf 129754184122416) (lf 1351813)) (node (lf 99517413499013) (lf 95669054717996) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862567457) (lf 12013600776) (lf 70922862567457) (lf 70922862567457)) (node (lf 15772442787) (lf 78074720927756) (lf 15772442787) (lf 15772442787))) (node (node (lf 1204243) (lf 3359035) (lf 9445804930211334963268) (lf 1204243)) (node (lf 846773498580074636) (lf 6198817663272125448220) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12175328519692063621130) (lf 882803943590625306) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13429788191944845590572) (lf 8191345237617185357836) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 102814874558611) (lf 3441021) (lf 102814874558611) (lf 102814874558611)) (node (lf 417831) (lf 7895981169550786134046) (lf 417831) (lf 417831)) (node (lf 1761367) (lf 14899634270) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 7674566195271317061658) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014032031887) (lf 1144019867797536832) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221977629) (lf 9372080991117006307372) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839492372788973043740) (lf 8781280757807751200776) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067180221) (lf 8117414157129253093408) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1171591) (lf 3424519) (lf 120960238452816) (lf 1171591)) (node (lf 11745419427) (lf 109963242962996) (lf 11745419427) (lf 11745419427)) (node (lf 106115288670369) (lf 1071955126732570632) (lf 106115288670369) (lf 106115288670369)) (node (lf 134705543946405) (lf 8707556834106585333772) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 12147957893) (lf 3162443) (lf 9445804944504986124382) (lf 12147957893)) (node (lf 1071961176731410598) (lf 9297915703657241051164) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832738445) (lf 16577200160) (lf 14832738445) (lf 14832738445)) (node (lf 8523735143) (lf 8191048001141289992206) (lf 8523735143) (lf 8523735143))) (node (node (lf 51131384602653) (lf 12886040640) (lf 51131384602653) (lf 51131384602653)) (node (lf 2023575) (lf 7822257249148155150376) (lf 2023575) (lf 2023575)) (node (lf 14430150809) (lf 999895880608145456) (lf 14430150809) (lf 14430150809)) (node (lf 16980549861) (lf 140747824168986) (lf 16980549861) (lf 16980549861))) (node (node (lf 53328528793625) (lf 1135032459752079460) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187741) (lf 9298194943326812946490) (lf 106115557187741) (lf 106115557187741)) (node (lf 105785658228184424664186958) (lf 8707556831907562078216) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9335178535360133824700) (lf 8707854082677108604960) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 548883) (lf 8658083965) (lf 8117360116132747804708) (lf 548883)) (node (lf 1008911880453062808) (lf 126454307012636) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298023808193998979228) (lf 9150621005030519259220) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332555735073) (lf 122054918258696) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 900812294652502148) (lf 3490073) (lf 8707746005082144538672) (lf 900812294652502148)) (node (lf 101716168319113) (lf 138551351017536) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026932878649892996) (lf 1062947927746248716) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8121016361) (lf 8781388846397831544844) (lf 8121016361) (lf 8121016361))) (node (node (lf 14429708439) (lf 3277149) (lf 14429708439) (lf 14429708439)) (node (lf 97318457409704) (lf 9298023790048298139676) (lf 97318457409704) (lf 97318457409704)) (node (lf 14295916691) (lf 806241101328810020) (lf 14295916691) (lf 14295916691)) (node (lf 7449747505) (lf 120955809267726) (lf 7449747505) (lf 7449747505))) (node (node (lf 14832345229) (lf 1144000076588236828) (lf 14832345229) (lf 14832345229)) (node (lf 16711622809) (lf 9371981909726180720680) (lf 16711622809) (lf 16711622809)) (node (lf 1117010369560772760) (lf 999913472794427443) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2056315) (lf 9445723842328297963546) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483101701) (lf 70926620958785) (lf 8707854084876131860516) (lf 2483101701)) (node (lf 88255274414894044227608580) (lf 94569274638376) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325179) (lf 2023475) (lf 17114325179) (lf 17114325179)) (node (lf 123709890896033) (lf 9445615746041636225032) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 918828892453707914) (lf 3408175) (lf 8191291225207982391364) (lf 918828892453707914)) (node (lf 59927477723173) (lf 125359358771296) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027399365) (lf 1062947927880466446) (lf 14027399365) (lf 14027399365)) (node (lf 7449960547) (lf 8117414146134136815628) (lf 7449960547) (lf 7449960547))) (node (node (lf 101715631349897) (lf 3506547) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363716797751741530148) (lf 9371954881531346681884) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 121510330785989) (lf 16577331248) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023669) (lf 8191345238716696985614) (lf 2023669) (lf 2023669))) (node (node (lf 86441664369572064459407374) (lf 1008905281906409524) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 9371846803936382615596) (lf 1548349) (lf 1548349)) (node (lf 14967070875) (lf 1153043562411065438) (lf 14967070875) (lf 14967070875)) (node (lf 70926889492541) (lf 107762877497376) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1006706695) (lf 1157563659344150720) (lf 114361826410556) (lf 1006706695)) (node (lf 6641602578041397330052) (lf 109962706092076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228421268288241696) (lf 846751500763291656) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 59930162520101) (lf 8707502790911056789516) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1237139) (lf 3277117) (lf 9445723872015111913552) (lf 1237139)) (node (lf 1062952877763625100) (lf 9150296715071022415900) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925339) (lf 1112503467505221658) (lf 1925339) (lf 1925339)) (node (lf 139104127590573) (lf 8707863078881247084556) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 8043618172539944263818) (lf 3408255) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564857) (lf 9297942726354516951070) (lf 1564857) (lf 1564857)) (node (lf 1540295950055694358) (lf 15838666860) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 8121131093) (lf 6493992588950267789338) (lf 8121131093) (lf 8121131093))) (node (node (lf 122608365592719) (lf 1144024265844047944) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311901) (lf 7084387492795500675124) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053717661) (lf 6493893499862860808200) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719037) (lf 7674728328156437577760) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 40134925950983) (lf 3326217) (lf 140751448047696) (lf 40134925950983)) (node (lf 15503515783) (lf 136351522422836) (lf 15503515783) (lf 15503515783)) (node (lf 7121298999747529801888) (lf 1112477078286237708) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1099004218327990436) (lf 87970325725196) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 810733705035399300) (lf 3178833) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1071961176664227982) (lf 7084324429206577840156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449747535) (lf 936836688792412192) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485287) (lf 6493974567954688507918) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 88521223397517) (lf 15301959780) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825639449) (lf 8265042157312772997160) (lf 3825639449) (lf 3825639449)) (node (lf 16711868617) (lf 1112496872717058108) (lf 16711868617) (lf 16711868617)) (node (lf 16443547829) (lf 8191147086930162090010) (lf 16443547829) (lf 16443547829))) (node (node (lf 10625756950164884652056) (lf 1144050654123114616) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 103916399599773) (lf 8412724209487914467392) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202833862875) (lf 7231844327605877866504) (lf 140202833862875) (lf 140202833862875)) (node (lf 115457138711704186634747966) (lf 8781650066171335786528) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1138821) (lf 70927023808609) (lf 8707709969688055742500) (lf 1138821)) (node (lf 11208532131) (lf 92369580261406) (lf 11208532131) (lf 11208532131)) (node (lf 4228341807) (lf 9298185957018279116896) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212113) (lf 7231916385199915925512) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1155211) (lf 3326235) (lf 8781587024572645507120) (lf 1155211)) (node (lf 792726454291169416) (lf 123158724870216) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14430052487) (lf 1112519959240359948) (lf 14430052487) (lf 14430052487)) (node (lf 827433) (lf 114358605185036) (lf 827433) (lf 827433))) (node (node (lf 1261038684137005078) (lf 3277151) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1466419) (lf 8486403079600620503068) (lf 1466419) (lf 1466419)) (node (lf 981902380739747986) (lf 936838890433151012) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8657936433) (lf 6936768483318561112078) (lf 8657936433) (lf 8657936433))) (node (node (lf 1302559) (lf 1008893187278503966) (lf 1302559) (lf 1302559)) (node (lf 67624193450011) (lf 6862999537914772619308) (lf 67624193450011) (lf 67624193450011)) (node (lf 6376104027) (lf 1071971068510322768) (lf 6376104027) (lf 6376104027)) (node (lf 17114833147) (lf 8781713113267584204826) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630814725) (lf 141304359002305) (lf 8781713118765142343716) (lf 4630814725)) (node (lf 99517413499043) (lf 105564391079976) (lf 99517413499043) (lf 99517413499043)) (node (lf 9371810785588751483038) (lf 806222407751811080) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17248821409) (lf 9445669789237164769288) (lf 17248821409) (lf 17248821409))) (node (node (lf 9961593097067773902854) (lf 3309873) (lf 8191345268403510935620) (lf 9961593097067773902854)) (node (lf 97318390243469) (lf 126459138850916) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399305) (lf 720660606197432346) (lf 14027399305) (lf 14027399305)) (node (lf 15906726115) (lf 8707745985290935238668) (lf 15906726115) (lf 15906726115))) (node (node (lf 1269787) (lf 3424633) (lf 1269787) (lf 1269787)) (node (lf 16443187381) (lf 9150620974244193681436) (lf 16443187381) (lf 16443187381)) (node (lf 16443482325) (lf 16577495108) (lf 16443482325) (lf 16443482325)) (node (lf 2007219) (lf 9445732842930482954254) (lf 2007219) (lf 2007219))) (node (node (lf 122606352326811) (lf 1135009370007896122) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311931) (lf 8265105209906579554348) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810525) (lf 5682227753418909384712) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 129753110380576) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2617368583) (lf 3252619) (lf 130854501072956) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 125355869110316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691323553) (lf 936847137911209992) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778560549) (lf 6051225687487578062860) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161207443) (lf 3522881) (lf 9445795929609149972560) (lf 14161207443)) (node (lf 97318524477583) (lf 6862945485923151052828) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432133) (lf 999897533902471194) (lf 14027432133) (lf 14027432133)) (node (lf 1135037413930598572) (lf 9445795892225754628108) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 18143888236557) (lf 10201686040) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564851) (lf 9298194927933650157598) (lf 1564851) (lf 1564851)) (node (lf 14967038103) (lf 16577839214) (lf 14967038103) (lf 14967038103)) (node (lf 8389566517) (lf 96767358402586) (lf 8389566517) (lf 8389566517))) (node (node (lf 8191210140627843104910) (lf 1008923973604081750) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570745373) (lf 9298023803242437673012) (lf 68723570745373) (lf 68723570745373)) (node (lf 9298167940976811278492) (lf 9445372551661757775880) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139104664527069) (lf 8781532972581023940640) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9740205152082650513412) (lf 3260685) (lf 129757271130206) (lf 9740205152082650513412)) (node (lf 2751782921) (lf 109963645616186) (lf 2751782921) (lf 2751782921)) (node (lf 9445602264933327044768) (lf 16577036300) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16040911075) (lf 7674566187574735667212) (lf 16040911075) (lf 16040911075))) (node (node (lf 954862087519223940) (lf 3342673) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 3288719405) (lf 7379481341585722294300) (lf 3288719405) (lf 3288719405)) (node (lf 7449731087) (lf 1112510064977739808) (lf 7449731087) (lf 7449731087)) (node (lf 139654017663150) (lf 8707583856803861233678) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 12684861595) (lf 864774700667502616) (lf 12684861595) (lf 12684861595)) (node (lf 3825541145) (lf 9298059825442386935848) (lf 3825541145) (lf 3825541145)) (node (lf 16711950549) (lf 1071960077420576828) (lf 16711950549) (lf 16711950549)) (node (lf 1040503) (lf 7674728324857902694426) (lf 1040503) (lf 1040503))) (node (node (lf 123705863954589) (lf 105563317338136) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557138589) (lf 9372062987713613070400) (lf 106115557138589) (lf 106115557138589)) (node (lf 1008928926708973726) (lf 8707583853505326350344) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304358887647) (lf 9445804910420125663264) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1204359) (lf 8658067577) (lf 8707745998485074772004) (lf 1204359)) (node (lf 1351717) (lf 102265185058846) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 9371981942711529554020) (lf 8523341871) (lf 8523341871)) (node (lf 17248821471) (lf 8707655911099364409352) (lf 17248821471) (lf 17248821471))) (node (node (lf 24740957888517) (lf 3490079) (lf 8781650074967428808752) (lf 24740957888517)) (node (lf 1417261) (lf 138551887888456) (lf 1417261) (lf 1417261)) (node (lf 14362935430) (lf 1112479277443743758) (lf 14362935430) (lf 14362935430)) (node (lf 991305) (lf 130851279847436) (lf 991305) (lf 991305))) (node (node (lf 1253527) (lf 3359079) (lf 1253527) (lf 1253527)) (node (lf 417811) (lf 9150539909450900865052) (lf 417811) (lf 417811)) (node (lf 12544308438262509879364) (lf 999889283538378788) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8657707057) (lf 8707655914397899292686) (lf 8657707057) (lf 8657707057))) (node (node (lf 34636831121423) (lf 1144001175226966046) (lf 34636831121423) (lf 34636831121423)) (node (lf 138001528627387) (lf 7822257251347178405932) (lf 138001528627387) (lf 138001528627387)) (node (lf 6107586587) (lf 1153057308252569680) (lf 6107586587) (lf 6107586587)) (node (lf 17114816747) (lf 6493992592248802672672) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221568645) (lf 141304224751809) (lf 107763951239216) (lf 13221568645)) (node (lf 95119098552453) (lf 126455112319016) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738222010417) (lf 720650710592782344) (lf 35738222010417) (lf 35738222010417)) (node (lf 15772459235) (lf 9445723832432693313544) (lf 15772459235) (lf 15772459235))) (node (node (lf 86871016292486) (lf 3522869) (lf 8781650085962545086532) (lf 86871016292486)) (node (lf 130304007577741) (lf 138553901154406) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399305) (lf 12013748250) (lf 14027399305) (lf 14027399305)) (node (lf 1126030764565946594) (lf 8191291194421656813580) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 85232590957989897477251082) (lf 3219847) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9002857885867424759972) (lf 9372080982320913285148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2007253) (lf 16577593424) (lf 2007253) (lf 2007253)) (node (lf 2056419) (lf 6051252716781923729434) (lf 2056419) (lf 2056419))) (node (node (lf 122606352326799) (lf 1008911878976176192) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064438813) (lf 9150611975841031946284) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057693) (lf 6936606350433440595976) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224768237) (lf 8117360113933724549152) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 122058944790596) (lf 11208302727)) (node (lf 11342766243) (lf 105564793733166) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171361) (lf 999873890375589896) (lf 106115557171361) (lf 106115557171361)) (node (lf 125909316706469) (lf 7231817308207136849932) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14295474323) (lf 3227973) (lf 9445795936206219739228) (lf 14295474323)) (node (lf 131403519221903) (lf 8264898035527627112476) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832738501) (lf 1153006175592538138) (lf 14832738501) (lf 14832738501)) (node (lf 1135037413527748780) (lf 6493947546356924235790) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 51129237069837) (lf 11543863340) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564823) (lf 9297933724652820332584) (lf 1564823) (lf 1564823)) (node (lf 14967038103) (lf 936845484885434416) (lf 14967038103) (lf 14967038103)) (node (lf 16980582645) (lf 120956614574106) (lf 16980582645) (lf 16980582645))) (node (node (lf 18144022470681) (lf 1026943869671735392) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714816837451367415836) (lf 9150539925943575281722) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 69825498701911) (lf 7231817306008113594376) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872513900345131228) (lf 8707800039481580060704) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 92919001325701) (lf 3211535) (lf 140753327095916) (lf 92919001325701)) (node (lf 2751766537) (lf 136351925076026) (lf 2751766537) (lf 2751766537)) (node (lf 55531042054213) (lf 936825693676134412) (lf 55531042054213) (lf 55531042054213)) (node (lf 843877) (lf 8781370831999322030092) (lf 843877) (lf 843877))) (node (node (lf 5838675991) (lf 3490133) (lf 5838675991) (lf 5838675991)) (node (lf 3288703017) (lf 7084360458003596869660) (lf 3288703017) (lf 3288703017)) (node (lf 123159329734856) (lf 1062937480976498720) (lf 123159329734856) (lf 123159329734856)) (node (lf 8657952877) (lf 6936714440123032567822) (lf 8657952877) (lf 8657952877))) (node (node (lf 121508719730843) (lf 756690508633669660) (lf 121508719730843) (lf 121508719730843)) (node (lf 12416622761) (lf 9150539916047970631720) (lf 12416622761) (lf 12416622761)) (node (lf 16711852185) (lf 999906881429028932) (lf 16711852185) (lf 16711852185)) (node (lf 2089207) (lf 9445615755937240875034) (lf 2089207) (lf 2089207))) (node (node (lf 123705863938201) (lf 98966515908636) (lf 123705863938201) (lf 123705863938201)) (node (lf 139101174472861) (lf 9298167929425630068808) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843297) (lf 7674584199774221926408) (lf 1843297) (lf 1843297)) (node (lf 140203773386943) (lf 114360215797796) (lf 140203773386943) (lf 140203773386943)))))) (node (node (node (node (node (lf 286727) (lf 9408965512754617893054) (lf 140748495257636) (lf 286727)) (node (lf 8265006124671624773784) (lf 117658213859356) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9298023808194401697964) (lf 9298276015816687157320) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332689952801) (lf 107761266884616) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 900812293645844612) (lf 3391763) (lf 7674728336952530599984) (lf 900812293645844612)) (node (lf 97318121824393) (lf 123158187999296) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377215173) (lf 1112510063635562508) (lf 125908377215173) (lf 125908377215173)) (node (lf 843849) (lf 7674584201973245181964) (lf 843849) (lf 843849))) (node (node (lf 10671546515) (lf 3539287) (lf 10671546515) (lf 10671546515)) (node (lf 106114751766697) (lf 8486340029205837201436) (lf 106114751766697) (lf 106114751766697)) (node (lf 5704933395) (lf 11006271524) (lf 5704933395) (lf 5704933395)) (node (lf 909361) (lf 103363622961166) (lf 909361) (lf 909361))) (node (node (lf 121506840682637) (lf 954848892238331932) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711688377) (lf 9150611973642008690728) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867253227720) (lf 1153057307447263300) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16712114361) (lf 9445669799132769419290) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 729663413244969092) (lf 70926889394241) (lf 8707800041680603316260) (lf 729663413244969092)) (node (lf 88255274378863047984037892) (lf 136350046027806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 135800021213210) (lf 17114341567) (lf 17114341567)) (node (lf 17248821469) (lf 8117450172732132589576) (lf 17248821469) (lf 17248821469))) (node (node (lf 774704907278172292) (lf 3195173) (lf 8781641074365243818044) (lf 774704907278172292)) (node (lf 59927477755949) (lf 123159664394326) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535120437257) (lf 882803942785318926) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 8191147079233580695564) (lf 1925227) (lf 1925227))) (node (node (lf 12416393353) (lf 3285391) (lf 12416393353) (lf 12416393353)) (node (lf 1482805) (lf 8412724189696705167388) (lf 1482805) (lf 1482805)) (node (lf 14832804051) (lf 1153011673150677028) (lf 14832804051) (lf 14832804051)) (node (lf 1007699) (lf 8191237152325639897102) (lf 1007699) (lf 1007699))) (node (node (lf 52231030431759) (lf 783720902490964012) (lf 52231030431759) (lf 52231030431759)) (node (lf 9224227824150620029082) (lf 8412616112101741101100) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853147) (lf 1153042462899437660) (lf 14832853147) (lf 14832853147)) (node (lf 9372081034554964132026) (lf 8781388857392947822624) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1613957) (lf 9482770506747171569856) (lf 130853695766576) (lf 1613957)) (node (lf 125906229502117) (lf 98967589650476) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862469153) (lf 16577003528) (lf 70922862469153) (lf 70922862469153)) (node (lf 1053968771944571042) (lf 6936615359831718608908) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 1812127763) (lf 3391803) (lf 8191345275000580702288) (lf 1812127763)) (node (lf 1062952877965025444) (lf 7895918118056491204636) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794253) (lf 936833390257528858) (lf 1794253) (lf 1794253)) (node (lf 139104127639781) (lf 8707854071681992327180) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 102815008776339) (lf 3539325) (lf 102815008776339) (lf 102815008776339)) (node (lf 417815) (lf 8264916051025648255006) (lf 417815) (lf 417815)) (node (lf 1540295950055694418) (lf 16577708126) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 2007157) (lf 8117288053041151606810) (lf 2007157) (lf 2007157))) (node (node (lf 122606218076303) (lf 1008916277022687304) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311925) (lf 9150539919346505515054) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492374438441811996) (lf 9445363544462503018504) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067049149) (lf 8191201133424225517600) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1237127) (lf 3178761) (lf 122059750096976) (lf 1237127)) (node (lf 15503515811) (lf 123157382692916) (lf 15503515811) (lf 15503515811)) (node (lf 141300197695665) (lf 1153057303420731400) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099008066820260036) (lf 8781343810401557757964) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 14295670937) (lf 3195211) (lf 14295670937) (lf 14295670937)) (node (lf 1071953480082833550) (lf 9371702679952213475356) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15906480269) (lf 792721498770374688) (lf 15906480269) (lf 15906480269)) (node (lf 7449927727) (lf 8707556835206096961550) (lf 7449927727) (lf 7449927727))) (node (node (lf 51131384569869) (lf 13422911560) (lf 51131384569869) (lf 51131384569869)) (node (lf 9076653869361316282518) (lf 9150422822457658785832) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101255881) (lf 1112518862144634928) (lf 15101255881) (lf 15101255881)) (node (lf 16980549845) (lf 6936768489915630878746) (lf 16980549845) (lf 16980549845))) (node (node (lf 53330676293663) (lf 1144039659006836836) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472891) (lf 9298276008120105762874) (lf 139101174472891) (lf 139101174472891)) (node (lf 105784551419033653416149022) (lf 87970057289736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872510601273245884) (lf 8781641058972081029152) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 548899) (lf 70927023841377) (lf 8191147092427720228900) (lf 548899)) (node (lf 1335331) (lf 136349911810076) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 9298276022413756923988) (lf 1564735) (lf 1564735)) (node (lf 70925010313249) (lf 129751499767816) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 106507) (lf 3162395) (lf 8117504237917893689392) (lf 106507)) (node (lf 101716705222793) (lf 139650862661696) (lf 101716705222793) (lf 101716705222793)) (node (lf 1026937276696404100) (lf 1062926485860220940) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 6912811049) (lf 96766418878476) (lf 6912811049) (lf 6912811049))) (node (node (lf 14429642887) (lf 3342685) (lf 14429642887) (lf 14429642887)) (node (lf 105564995961004) (lf 7822320292945868685340) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698602707) (lf 1112485875990003748) (lf 14698602707) (lf 14698602707)) (node (lf 1056877) (lf 129751902421006) (lf 1056877) (lf 1056877))) (node (node (lf 14832607389) (lf 864777999202385950) (lf 14832607389) (lf 14832607389)) (node (lf 9150449853405299277976) (lf 9298275998224501112872) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1117015867253129368) (lf 999913478498795600) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8523849851) (lf 8707863086577828479002) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630585349) (lf 8657838145) (lf 9445723847825856102436) (lf 4630585349)) (node (lf 95119098552483) (lf 95668786282536) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819226783) (lf 135803645329459) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474209) (lf 8117504215927661133832) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 7527046286980775231620) (lf 3440943) (lf 8707800059272789360708) (lf 7527046286980775231620)) (node (lf 59926403915789) (lf 136354475212896) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646789) (lf 1112518859862933518) (lf 1646789) (lf 1646789)) (node (lf 8255299691) (lf 7674728317161321299980) (lf 8255299691) (lf 8255299691))) (node (node (lf 10805780617) (lf 3252619) (lf 10805780617) (lf 10805780617)) (node (lf 103916265447589) (lf 8486529180390187106332) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832804051) (lf 12616958003) (lf 14832804051) (lf 14832804051)) (node (lf 2056437) (lf 8781641049076476379150) (lf 2056437) (lf 2056437))) (node (node (lf 88521357615255) (lf 1116991672963498036) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026805) (lf 7896161321232462676012) (lf 35738222026805) (lf 35738222026805)) (node (lf 14698569883) (lf 1071986461673111660) (lf 14698569883) (lf 14698569883)) (node (lf 70926889361469) (lf 114359947362336) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1543577607) (lf 3162371) (lf 120958896275516) (lf 1543577607)) (node (lf 8412526040113757855906) (lf 116559775957036) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691421873) (lf 846775145363636232) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315693637) (lf 8781289767206029213708) (lf 7315693637) (lf 7315693637))) (node (node (lf 1269907) (lf 3309885) (lf 8707863116264642429008) (lf 1269907)) (node (lf 1433647) (lf 9371657643955939688476) (lf 1433647) (lf 1433647)) (node (lf 1794187) (lf 990876586591281178) (lf 1794187) (lf 1794187)) (node (lf 130307497500845) (lf 8781650055176219508748) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 8043618171440365453450) (lf 3441023) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515687) (lf 9150539910550412492830) (lf 1515687) (lf 1515687)) (node (lf 14967038163) (lf 16577822828) (lf 14967038163) (lf 14967038163)) (node (lf 8121131061) (lf 7231862351899992031258) (lf 8121131061) (lf 8121131061))) (node (node (lf 7010483411371519295630) (lf 1008922874092453972) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33538661785629) (lf 8412553066105004310580) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976811344076) (lf 6936615357632695353352) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224653533) (lf 8117450185926272122912) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 40134926082057) (lf 3178765) (lf 122060555403356) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 138550545711156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595545776) (lf 806234502648332300) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074083391570215076) (lf 6493974566855176880140) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 954848893111255172) (lf 3211601) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1450033) (lf 7379472334386467536924) (lf 1450033) (lf 1450033)) (node (lf 5436465167) (lf 936847139521822752) (lf 5436465167) (lf 5436465167)) (node (lf 140203773452463) (lf 6936696425724523053070) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 103914654638235) (lf 16644137080) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639541) (lf 8412616109902717845544) (lf 8120639541) (lf 8120639541)) (node (lf 14430052505) (lf 990895278289027123) (lf 14430052505) (lf 14430052505)) (node (lf 16443416757) (lf 8117414153830718210074) (lf 16443416757) (lf 16443416757))) (node (node (lf 10625756967207516225564) (lf 1144052853146370172) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100906021037) (lf 9150593972437638709312) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202833862815) (lf 7674566185375712411656) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634616894) (lf 9445732852826087604256) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1204357) (lf 8658083937) (lf 7674728330355460833316) (lf 1204357)) (node (lf 15235063971) (lf 94568603549726) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 9372063005305799114848) (lf 4228341791) (lf 4228341791)) (node (lf 141302345490653) (lf 7674638242969750470664) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1171595) (lf 3490077) (lf 8191345257408394657840) (lf 1171595)) (node (lf 828755251310133384) (lf 125357748158536) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15503794311) (lf 1153019920293822476) (lf 15503794311) (lf 15503794311)) (node (lf 8121000009) (lf 120955675049996) (lf 8121000009) (lf 8121000009))) (node (node (lf 1261038683667218440) (lf 3318163) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 434227) (lf 9150485866255372320796) (lf 434227) (lf 434227)) (node (lf 1744981) (lf 1112503468176310308) (lf 1744981) (lf 1744981)) (node (lf 1056849) (lf 7231916388498450808846) (lf 1056849) (lf 1056849))) (node (node (lf 18144022454287) (lf 1116979578335592478) (lf 18144022454287) (lf 18144022454287)) (node (lf 11585104751533025091634) (lf 7084360466799689891884) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6241869851) (lf 1153035862406725683) (lf 6241869851) (lf 6241869851)) (node (lf 16980599019) (lf 9445795899922336022554) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 9463472261) (lf 141304358969537) (lf 9445795905419894161444) (lf 9463472261)) (node (lf 125905692565667) (lf 109962437656616) (lf 125905692565667) (lf 125905692565667)) (node (lf 1581121) (lf 1112467182413004808) (lf 1581121) (lf 1581121)) (node (lf 141302345375905) (lf 8191345235418162102280) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 9961593105863866925062) (lf 3375413) (lf 8707854102468317904964) (lf 9961593105863866925062)) (node (lf 130304007577765) (lf 136354743648356) (lf 130304007577765) (lf 130304007577765)) (node (lf 1646729) (lf 738675004706947098) (lf 1646729) (lf 1646729)) (node (lf 16846266603) (lf 8781532961585907662860) (lf 16846266603) (lf 16846266603))) (node (node (lf 32437673631771) (lf 3449251) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058213) (lf 9298194926834138529820) (lf 12685058213) (lf 12685058213)) (node (lf 1810645) (lf 13959299123) (lf 1810645) (lf 1810645)) (node (lf 2056439) (lf 8781713106670514438158) (lf 2056439) (lf 2056439))) (node (node (lf 88521357582479) (lf 900825487919087680) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504365) (lf 9371909854331165917228) (lf 33539064504365) (lf 33539064504365)) (node (lf 51133398294557) (lf 5903588682303826657288) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 130852622024736) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9666265043505212620807) (lf 3318163) (lf 140750105870396) (lf 9666265043505212620807)) (node (lf 8412526040113757855876) (lf 136350985551916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197744817) (lf 1112503466297262088) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930162274341) (lf 84671790792716) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 14161240211) (lf 3547567) (lf 9445804936808404729936) (lf 14161240211)) (node (lf 131403519221927) (lf 7379454319987958022172) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832771277) (lf 1062947928685772826) (lf 14832771277) (lf 14832771277)) (node (lf 1067481769849749676) (lf 9445804899425009385484) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 33537319477275) (lf 10470121500) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466535) (lf 9372080983420424912926) (lf 1466535) (lf 1466535)) (node (lf 1761431) (lf 17180917811) (lf 1761431) (lf 1761431)) (node (lf 7852564565) (lf 103364428267546) (lf 7852564565) (lf 7852564565))) (node (node (lf 8191210140627843072142) (lf 1117010364661170262) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95507501207548606221221916) (lf 8265042163909842763828) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9298154428528259072156) (lf 5903651732698609958920) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139104664527037) (lf 9445615759235775758368) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9740205152083657170950) (lf 3293453) (lf 130856782774366) (lf 9740205152083657170950)) (node (lf 26940786647049) (lf 123157785346106) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602263833815416992) (lf 806241099718197260) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504007335) (lf 8117288045344570212364) (lf 15504007335) (lf 15504007335))) (node (node (lf 954862087519273092) (lf 3375445) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 3288719401) (lf 9150368772665060474908) (lf 3288719401) (lf 3288719401)) (node (lf 1712209) (lf 999887084515123232) (lf 1712209) (lf 1712209)) (node (lf 139654017630382) (lf 8781370833098833657870) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14832345243) (lf 1008889888743620632) (lf 14832345243) (lf 14832345243)) (node (lf 8120639529) (lf 9371846801737359360040) (lf 8120639529) (lf 8120639529)) (node (lf 15101239449) (lf 936856486645727300) (lf 15101239449) (lf 15101239449)) (node (lf 974951) (lf 8117450182627737239578) (lf 974951) (lf 974951))) (node (node (lf 106113677910169) (lf 86871887822876) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472885) (lf 9372081002112122585152) (lf 139101174472885) (lf 139101174472885)) (node (lf 1144037465621479582) (lf 9445453616455050592264) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304358887615) (lf 96768029491236) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1335431) (lf 70926889590881) (lf 8781532974780047196196) (lf 1335431)) (node (lf 55528088969251) (lf 109961766567966) (lf 55528088969251) (lf 55528088969251)) (node (lf 8523341855) (lf 9298276032309361573990) (lf 8523341855) (lf 8523341855)) (node (lf 15101321377) (lf 7231970428395444469768) (lf 15101321377) (lf 15101321377))) (node (node (lf 1206980094170578948) (lf 3178785) (lf 8781713125362212110384) (lf 1206980094170578948)) (node (lf 33538393350181) (lf 139651399532616) (lf 33538393350181) (lf 33538393350181)) (node (lf 15436677254) (lf 9529876494) (lf 15436677254) (lf 15436677254)) (node (lf 991273) (lf 140746884644876) (lf 991273) (lf 991273))) (node (node (lf 88520954929289) (lf 3309929) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482931) (lf 9298113862040845713436) (lf 1482931) (lf 1482931)) (node (lf 1531274456545771588) (lf 999897534573559844) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1007733) (lf 8117414147233648443406) (lf 1007733) (lf 1007733))) (node (node (lf 52229017165839) (lf 774711504212951080) (lf 52229017165839) (lf 52229017165839)) (node (lf 138001394393243) (lf 9297996777246626889772) (lf 138001394393243) (lf 138001394393243)) (node (lf 8255135771) (lf 999920075568562268) (lf 8255135771) (lf 8255135771)) (node (lf 17114816731) (lf 7674584212968361459744) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1155205) (lf 141304224555201) (lf 114361021104176) (lf 1155205)) (node (lf 125905692598437) (lf 136350717116456) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222010401) (lf 738665109102297096) (lf 35738222010401) (lf 35738222010401)) (node (lf 15369789603) (lf 8707863076682223829000) (lf 15369789603) (lf 15369789603))) (node (node (lf 95667109314694) (lf 3359031) (lf 9445732872617296904260) (lf 95667109314694)) (node (lf 130304812884133) (lf 138555109113976) (lf 130304812884133) (lf 130304812884133)) (node (lf 745551) (lf 792718200235491354) (lf 745551) (lf 745551)) (node (lf 1941613) (lf 8707800028486463782924) (lf 1941613) (lf 1941613))) (node (node (lf 85232590957988797898440714) (lf 3375485) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 466995) (lf 7379454321087469649950) (lf 466995) (lf 466995)) (node (lf 14832804037) (lf 14764703795) (lf 14832804037) (lf 14832804037)) (node (lf 2056371) (lf 87971265249306) (lf 2056371) (lf 2056371))) (node (node (lf 122608365609119) (lf 1026926277485690944) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860077) (lf 9150620983040286703660) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718556701) (lf 7231754255613330292744) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224768221) (lf 8191147090228696973344) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1122439) (lf 3547567) (lf 129755526299716) (lf 1122439)) (node (lf 11745435815) (lf 139649654702126) (lf 11745435815) (lf 11745435815)) (node (lf 106115557105825) (lf 999897532694511624) (lf 106115557105825) (lf 106115557105825)) (node (lf 134706081079493) (lf 7674539165976971395084) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 14295670931) (lf 3260741) (lf 9445804943405474496604) (lf 14295670931)) (node (lf 131403384938639) (lf 8412471988117571960860) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480325) (lf 738678303241830432) (lf 15906480325) (lf 15906480325)) (node (lf 1957999) (lf 6936669404126758780942) (lf 1957999) (lf 1957999))) (node (node (lf 51131384569883) (lf 11678081070) (lf 51131384569883) (lf 51131384569883)) (node (lf 2023615) (lf 7822203205952626606120) (lf 2023615) (lf 2023615)) (node (lf 15101255893) (lf 1112503468981616688) (lf 15101255893) (lf 15101255893)) (node (lf 16712114405) (lf 122056126218266) (lf 16712114405) (lf 16712114405))) (node (node (lf 35736342749213) (lf 1117015862219309152) (lf 35736342749213) (lf 35736342749213)) (node (lf 95509714830349899516968988) (lf 9298113878533520130106) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690001951) (lf 7674539163777948139528) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513900345131196) (lf 8781587015776552484896) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 110512261111941) (lf 3244303) (lf 140753461313646) (lf 110512261111941)) (node (lf 3288670217) (lf 138550948364346) (lf 3288670217) (lf 3288670217)) (node (lf 11953940565910847266882) (lf 936847138179645452) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8121016421) (lf 9445453618654073847820) (lf 8121016421) (lf 8121016421))) (node (node (lf 5838725143) (lf 3359063) (lf 5838725143) (lf 5838725143)) (node (lf 4362477613) (lf 9150395794262824747036) (lf 4362477613) (lf 4362477613)) (node (lf 14027423944) (lf 1112518861070893088) (lf 14027423944) (lf 14027423944)) (node (lf 7449976913) (lf 7231862345302922264590) (lf 7449976913) (lf 7449976913))) (node (node (lf 10805813389) (lf 774704907143184412) (lf 10805813389) (lf 10805813389)) (node (lf 12416622745) (lf 9298113868637915480104) (lf 12416622745) (lf 12416622745)) (node (lf 16711950537) (lf 999906877402497092) (lf 16711950537) (lf 16711950537)) (node (lf 2023655) (lf 8117504225823265783834) (lf 2023655) (lf 2023655))) (node (node (lf 123708011454621) (lf 102265050841116) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100905971885) (lf 8486529204579442917448) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690051153) (lf 8117306057544056471560) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881521099734106334) (lf 120957285662756) (lf 9445881521099734106334) (lf 9445881521099734106334)))))))
set_option maxRecDepth 524288 in
private def p34373 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8426785670a2a16043ca877d09a2132c40189ed06aa0d6c3a2863b13b2172c8ae4449937a277426780211056271c3be8795117a460c4d98411139215cc2c0856713a225e44eb851506e203f43bc8505229e200c2198431132e26a40f189e905f21da44d783af0892152a8a7c6130c3e272a4f4c77d0f2a13442658021002a200c4f6834d06aa0d6c3a2863b13b2172c07749d98f2a1f844ec87dc93931df48c189c893b31b5c15f914f052527264e487950efa008400d8015123e127440189e50abe15ac2a883550cea27643a249c993921a1c4f449ed8f2a1df42689180938f206441589dd230a27b24dec9dd138e46144de49c7938e27728cac12f0109271e1c189c722c71dec8b149c7938e25ba8c9c9ed102e277a8c8c4cb231f12f427e518d8a76122a8c5c5270e89462612f82e2a30f049407651858ef6460e1c59162a303200c4f2914d88621bca4dec9bd229945fe2c884930b1545f61ad834d053145ee3bd838b0f1545e63bd878a91ff45e447f4223824a088a8b2c5530be9458626580150aca15bc245515f895e122a45ec42d22c9217e42f88bc86570c5c19549e58efa1e543ff41df83be25924d2c94311f1268e2e581ff1345088e8be82229347026404a915e8447268c1118813134927768be895a9397026404a8021002a03bc07984010325268e4e58021002a45848bd822322c220ac8be89a313ba008400a89e4a2fb1a7c111517b8b9617240775179929624c28bbc5050a4145be4b8882112c945b604c80970bde07428b2c09906421e841d55161844620744b84935926e24d24f3c015004203b24f2c3fd07ee03b24eec021002a1e543f0876713b31da407949cd8eca1f824e5c9c7044520564b5881512e526f6414882b1379271e414896a90bb217449c474781320c843a349bb9376278441089bc9377207c41689c2937310cc0e749b18a6e03d20eac425039d07460e8835d03a926b60f689ab90e225d649e88a0920f1da43ca87e08893241c224885f11a922e631285d090b718942e747618c76199a3a3c4210745088e4b7822313761d1c21d89ad0ef61d843c58387105e26aa3b0c75d104626c23a3c5450036276221dc77b0ec60e043c542239376151400d89d912b626ec3bd916d0f161d1c3af875d0ec2008c193801504a610ec111872f0a8a008442d89e5101e279c213880322ae03ca42dc5450ef61a6c42d85851396203c4e6842722c1216e193916488770054193802113ba1a6c8b989c684470dac18b8779137245bc4ee89e104460f1c19488b910b6222c34d89c70b0a25d407e8115022e10ec45b516f93720dac41389e5044645bc4ba85850d36272a8b7c31701fa07ac196916f022945d64a1888a9373132c26785cf002a12441938021137226f44df89c3044616e480c847d136e45ce2c280f2a2db0c9c0108015071a45b42bc80f29253222408a486390c624a43955171899e132c0c485d0a2df45ac445516d9376151400d849c91a7234c8b5c943117145a63d08802916f0dac18b827d04ea22dc19648bf90c622fc1a451678ad227662bf849c93771dec4ec89bb0f1524764a5891ca2cb008400a80f293b31d8c00a8761004227642b880f293b31d744ec9165104627528b2c7610ec60054010858301e526ee1c391650ac615d44dd882f13a94596010801507020e340795103822a0d248818888a2c71d743c55161a2ae200a8afc3fd03254576010801501dd456e39f8366a2b31e543a25157899e026404b8023003600542fa810103ee073a8aac021002a0fd407951538efa10c440188050e7e0b5c1b351518b0625ba8a7c7950fba0aec3f0514d938220bc4ef485d90ba22324bdc3210efa1e843a2433d863e0cf24bbc09500460054129825107fe0b2a4bac97712f6209c4ba508da11a1eac844514b825202228a4cff7208a0abc7475147856240ea1cbc319072d27ae41389eaa28b252c47f42e98f2a2002173c2e706b60ba28a1c629024a060c1065141842a09ba3f3c5a702951f8e3f3872f0fc50ea6190879b075144fe19083a28ce31d9c3f2466b8efe099c321867a88ef19ac398867088e711dc1a68472a27b0d341ad8296a2771dac333513987120a6289bc17f226b025401f80a8a267119c22b8366923f154c24e485790ae247a898c0950582139c02080aa9247248c46ec92f11b944be1c18299225b0d6c237454d8ef21532895c4e5007e06340545129812a010c27080aaa24f0e0c1c4820a85370ad40554295852a0d3c14d4101820604042fa9125899e009a891c097017d4486135863b0cf5447e04b80bd017e021c042810d085e0e2487750f7812a43da88ec4790c9e00bc2414855814221cc42a88dd0905446e1bd8470a23321d488bc92712194456016827d00e9444e35984d2a2230484076510f91c222ae48b88aaa21b16a43a2510b8d661b5a884c2d1016d441e2d684d2a1eb00c487a80a1811e028205bc091016d441601a82790caa089a495c72b1202250c49548b7869222dc881c94b117d44061458086a1ff136427f50f188661e5487850fd90de43ee49d887a823f047c1b350f99276223a87bc4db015543d61138873115324bc45450f38a0a1522878c77d0bde20cc40150ef8efe098c1b350ed8466090c01350eb8cfa1a545c450e984c619ea873c067094108f61b483af089508be117823d004d) (ReplayFast.packedGroup 6 0x460e3c0877d0be545c61ab87430cf5223e04f886f10e224ec49e888f10d204ec0028074a2db01948ab5169831208328b0c0d10a29455e257891ea11b132c05e5085805601d2449c9271125420e3fa881a9edb12bc7b5c06509391f063e087cd0e893d9e17186f89e2b1e242c74ea5824a396629d80ee93d71164234836693d3132c4efc3250646009a4e8c277044922d648b88b4939323d448784f9097e17024e3c03313a1271602384dd0a7e122a4e1c1b703760d9a492c9171249270627080ae937713342fa49a38efa10b48b448038efa200a4ccc0cf004d263e01e84bb091d26361c5829892e71e3c3ba880d0dd21fb20eac32103a925a64228575109121ee43d893b10cd2526092820c927327044dd89eb13bd23ae737815d1f79234e04c8097117b0d441a681d8911b18642ea483b91d613123c5c8db11dd0f8e01983a3814213e411ec87911a223d2111c6290ba9075621583a282030754080904912e2088c0ff820103f208f44ac862912ae02641f185bf12d21e2c4b181371ea91e2e45e8973101615d44b743e392ae026400a80211ed604dc1f1422392e2088c080904903aa133c265896b11a6203c1c38973084e11bc3c585d512ae16f4820478b831240fc305904087c7258c1f080ec8447132c41d84fd09460f8c4b88101209207540118015012e088c8c884b904e20e0c14a8299225e0d8c446896f0af21e2c21d91710ebe095414e82bf211a00cc49c8949009a02844aac87300ea21ae497886a92933c643d58f1c927338743d58e1891a725bc446c81f12d520ee31981d487c70254747410183aa118c3a384d1099602544b88963047a0f8c0f9810107760efc4b0895d058a0b2c12386d282032564231823d099e026404b8f671e2a04040d1896f210a20dc2fb43e392d625c426784cb0baa255c2de83c1210504063a4877308c61d1c4b18809020204dc4ab81fb12aa03ec1bc87831272246c4468114847b1d1c4b1809903fe07e44ab8959078204dc7b341df8a2e173a0eacfa902030f8c4b881df0202076c1fe81d508e5077e0ef810103b6234c11e81d5907604040ed883503aa3a92469c9c910770f8c4b881df0202076c41f823d93d225620efcf6d03be255c0f089490c2625aa0efcf6d02020f8c0ef81db03aa25c41fe883508e5077e08083e3134625c2080c1df03b6026404b84cf03a2040411e881b8aa617ca224c809131908f604c81db012e077c0e883e312e218744c6904883bf04041f181df209208f4224898d1385112682483e3099e11247b685fb0ad6271a224c98d133108f60ef90490202133c2fb8f6d132a263c40d899a83bf040426781df0bee3a920efc965138e20241f181db01320254752895903be25c430b841303260fc441d80e301c20eb44b1896f12d225841b9874d047a234c195410187c604044b8883308924122225c099012e109408681ce820304044b243e387c6271422541d5899e026404b85f70be615540ea49c589961402225c3e30f52076c26884cb12d6112c72c89c512aa07944ac916d084a11b41fc895d0db21b0482249c59d4a112c1f1896b0f52133c26591550aca15bc8b085cf12d2259c2dc89c5211e42242538e18a2ab133c8ab84270be53a960ed8099012e07448c14e5987c61ea44e4c4cf0996255c2ea894888970f8c04b81db12d61ea4267809912ca209c08089c903d6412442381d112aa15c42f943e38896259472c8f6d07c6465c0ed84cf1d4a11d421385fb2336467423989570abe45528cec1dd12a9466e8cb84cf1cb23db41f181db1d4a11d421391818ad617ea752c3e320920e0c4ee4e59a32e25621f1c44b07c625924a4c099012a3a9472c841f82c63daa1f1c841107220248cb81db013202544ac897312de46047b68775083e1e3c3a486170fde25244a6894b128624fc46383e303261d1c4ab896307820e6618c813707310f8e1d687b70f6a1b044ae83f907c6255c4b1815923330c641cc519783b6026404b81d10c3a076c22589e912c945b604c809722bb0d441a681ce93d3026404b89e88897076c8ae90491022112c8b689728897112c4ac515d8896076c04c809712b218740e84ea582aa0564752515192962522225d15d086e076c04c8095032a104c8a88809138e077c0c983ad01c2038c4b0896906d21d6c19588d3089545468248821032a45444e3515d8c2645748c1c9591edb026404b91811eda065c78d51818132025c0cc819f1db945760ed8099012e45b40e88617209220444b949c1937627028a7c59b034604ea6ebc1ff08e527b64e580a091b724f446d49e9884a11d41a881ce93b343e443749d193a2027a4ebc5370ba1274624089cb90f2234447148d591aa235c4a3410183b6026401180150036025c4e481d10be210cc0e7810112d607ac4aa49c992b2079c4b549c792b2078c4aa49c5802a006c4dfc129010923164a588c4937b10bc17141df92ae077c4ac49b787d60ea24afc15d1bad0bce179895e936715cc24e49af8042005409280ee931b26f400d898d135315cc4cbc55f0939263622489bd1346008400d801501de16042b5849c92f32624409898c8b9717ec31c4449889226f44ee91851382204c4e285cb0eca1a444df45cb8f2a1df48c289c10b960d341c488030c26187c34e89cb0ae626da2e5d1851382172c34e89b68b9715cc2c0914f0ae6)) (q (ReplayFast.packedGroup 6 0x4a060978082a4271adc35a85398a5214e43a251a18b2e04fa08fc03b05160c34909831305ae047c8d0412d8b2a170208fc12d023d49fe2ae8110a4fb238c93dc879013d49e6437809ea4ef155c08852758caa12a424152738442120a938c4b7010d487e01e853b243d49be3b387e0a4db010415a80a6a4d712c4934c05f0109499e3fa85f2a4cb041c0858026a4c743ec05a48939126220405a526180be009a92fc565093949762a9849aa4b748cc241525981de1db4123925786fe0cf292ac05d0105494e2708043015149460269108a49f11ac101524d8d261a5403a524b82d64872924c5951075491e10a8026a48b165c09e49539196254a921c16b1295199632e86650e8949063af863b0cd148de0229236a46b48d41b3494f8692253a912c03b0516020a90ec0cf0295486622a921ca3d700ac04f51e189ba011c91251d185ba448a8dbc04d0169468690e8082a29f0aa48cd511f8232048c1b350f385ba03024e3c04d016d252e06780ee92871e8421683a49283068c3bb893d800a02d249dc02501d924de143828f06cd24be03280bc925b11948f04921809a21bc87d80b692370c848f5491780b2447a488c08f138d21560198854920b0a9c90248fd88f2474247dc47924311dde049914e8537025414d46738eee19ca240c4790901121623c848488ff11e423f448388f2120a2a3c7790a8d15263bc85488fdf1de487947838ee61e0a2a5c7790a951dd63ba87ee8fe31dd43f847ed8eea1fb209cc093027104fe049813e827b024c09e413b812604ea05cc09101710ca618b8328865b0c5c19640b3812202ca05ac0910169027e047809e8147023c05140a5811e0292474c16b2341235e19091b69197235c4654349926e0d22428c93710a1234649b88fa90b3234442c489591a22252441c8d11105131649e84c4802324f400848a7927a229a473c91b1209239648d88fc912f246c44b46b192861ac2430c94310c1233e4a18940918f250c46340cb9296032a02bc94b00ad22664a588989187245c4674853925e214a442c93b1109213e49d884e918324ec488472b925a1caa358c9210d61131647384c4910f23a4262488591ca13121a4c8c3069121964608348819722140654861910e032a02bc86100ad2146432805680232144008485990b20042429c8530021213e4278010a47f026404b81d0a47b05b405484c70295270604a89c092e710744b942e98efa0ba23f3c0990fcd44863bf9120829b02640a64149813205220a7c099029d054604c8150a2e312a488e40c3812e030a3ffc77d0ffd0eae19083aa900f1df440348018efa20020a5c099029502b604a80ac815f025405740a7812a029a402c77d100943a63bf90e88cf71dfc33d421b8646086a05ec097017902ae04a80aa81530254054473b8e7645c24eec80913b944ae04a912a924f145c2e84915924e2452137c67904dd48ee02f8121007248e625b8084a46f0d9c0919235866603b2919c8db10d148c63328490a4131694904522f84e21924128522d895e27128d6c4dd235948ae30c9164a343025c8d0522985aa4502913c2d506cd48962998490a4470b743795221807a1374299921f8976122a7fcc1211ff14876232805ca4370114128521980660abc32b8854a42f0244434887d00e602d40899215832a081202ec05b00b9484e22a82db0621017602e83669ff33fe4077519d812a13948ce4ff9803a020a436c8d110d902361578ff88117022c009808ca423137429980490915483e26b862b0a0148363d885c284af1874425424f84ae006412740bf812e018c16f80bea41707041b352098b461d128e9c19313f53d167a2816123a53d1673a815b1e89224649e8890a40f481c0af81651e89481e7ec81571efd47ce01280f292eb0e0c236490b92ea242a7b7c4d5091539c604b85ad038e47ca72dcf6f1ce2396c0ac8eac9edf481c0aa81631edd481e7e2815d1e8148161548e90a40709fc03b520190d221c649e8870a3ff08fc14a51fd8552414a8fdc61b09f547e6024848c921b243449388dea3ef16842e851f5870608328f9c14b003a02f28f8d1f11d8a057c73151f182b6059c7c451a1836246828f7c79f1005223e015888ea3db016401c8082a3d746dc2ea51e5884a47940eb43a7864210ac1d34f479e8e05840ab81651cc13d1e7a3816702be394a7a3ce7702b63d1a8f4c4db0a01479e30785c2a3cb0d4423651e3824a08128f0c1310415477e0b390c8a3bb14243a249d78c26275a8edc03f02e6033c07a51d9820610bc0e751d7803e09428eac01f0499227648d889ca3a7055c72f51d18066193c42a51cfa35623ba03cc5170bad01de03c800100ed46a602691a8a39b21d48e5c8a303e1240e49b8902874b0c841d251a78fea469a446c5a11119229646888a4a3931d1489f87a6a38f1aec35c87448183025c06051c5888207ba8e1c013003e0b2c128517584a60ccc1b348f9a2ea23e28e0c09909a546fe0c185d0a37b044c07751bb8ffa17da8c7c4d70c5a463a8dcc7f50de946de3cd83a4a36b0e1423651b38c02170a8d8c33301e546be4f5820a919b249c466487991a221e28d6c5330ba1228e49388a2a35724f448551a984fe01d28d3c61d0bed46963b387dea34702648d0c0cf0fcd467e04b8059017946760c380a8a33700ac05051978f021df42fd5191898e) (q (ReplayFast.packedGroup 6 0x21cc43888dd11de120427c85170bfa174e2e984c70bb150de21782e4a86b055415480a2a82721c487d9413013d50ce26d84fea86300cc9dd542f806e4d22a16c7eb0bd550ae0c882b9015950a600b80a8a84f0e2414b542588be0c3aa11c5ad036a17d2a10c90d0b89507e31a8463041950760e09336a83706c405e541989ce44d2a0bc127282b0cc40765413800202d2a08c78b0901503e0ae940d8066027aa05c013003a169c0bd814f0fce02bc2ea842b07de235a9a4c4e7269150262b8849c8dbb10ec12646d58daa132436e540784d619eaa02c5ad0299099601389df04ca0d9a3cbc7970f32134a8c6c047095e4632a01c41d0fd95006009801f04a90b8617081bb01814ffe26e84d2a7fb13940c385d0a7f7135c3168500a7f31e4c8cc53f78ea616fc3db53f583b24fce0329122a7e31e3c3f653ef80be12742b58084a7db4fb45b98b710cfe2dba9f6d3ed0d321a345ff53ed980a1a0c60053eb8d661b629f4c79510054f9e26c84faa36716548d953838122068c2cd938301694f962d084d2a7c700c415780a0a7c3000404f53df856a02ba9c9c16327264e7a9eec515259d4e5e3139396a7b71a9c3d486d8a7b305ec05653d78a2a4b4214dc04105354f564dd85f3086620029e9c86b23794d2e9a5921ca7a306f410553cf899a1b5a9e6c5a70ba14f2e0309132a793185c93353c7807e063405753c58a4e14d496853c38b5a4f060b9921ca77f4ef411e939ea77b00ac9ddc163013d4ee69ce84f8a76f061c97253b5a4c6219a9d9c16b036a4872967c6dd0dae1e5c96742258b5a08929d8c85310e54ebe0de80bca75b06d410453ab88d60c4a9d4d26311d94e9e306819709de4e8c27c53a5910623d29d1c8ed21f646da9d0c19701694e7e30684f8a73b21b447a48618b4217ca008c01110c221929cdc7f50bf14e66235820ca72f1f3c2e7539591ae05429c9c23d013d4e462cb84c4a71f06f487948b3a1f622ca9c6c4f3033e02e29c5c5ad03ad4e2646d8480a70f1acc37a538591b246f29c1c883107549660219258a6cf1db49b35381819a0d9a9bfc48311c2238c455886d044e001c03a537d822603ca9bdc53b01e54de601380db04a94dde138830ca6eb21b403a41cb839602f29b9c8db09054dc631d8744a6df16ac2d49342910f2494443536d806a195c242536b90fa236c8b851bd805e1204039851723794da630181ee93af16840c689d6a4b3033c8ed925913814d9e123833ca2bf14ec8af53658bce151424e536385a202e29b0c14f25e2052a9afd3590901245e02f849f122e12729aec05f096e247a884c4f522114d6e272817b01514d66486812ca6af190425053558aa619ec2505329a6521f9a9a9c8c112114d462ea85d10ece1e5c3a2534f8b42154c30984a10dda17ca42cc85911c6120a216c7a1085a20029a6c4a900e54d2e215814ea6930af405553478cf6126a9a2c5b10b5e4d0e32c865f0e894d0609692fd1106243a99fc197236d4cf6299915e8c87099c321821aa66f01649138937266d4cee30985cea673192487a5337824e47b2099c133260124062d084e30c26174429a852712014cd62788884a44f02f49139122a6674b54052533185be0b841b3532f839607341b35227885e489a096c60302594cb60bb932b819e053a994c1c5264f134c0a787a307494c96434887123d54c8e062800b01ea0c9c115532190e623748b8531f8472009a98ec27d00ed4c6e0cc859b027546c609591b0a633155c1b352ef8cd61282905c2e101812396030806306cd1cae26f92ee8b3f0714905459d8b3a167c29088e50e55240696884d28a9314142a48521134a240298bc4df243d4c5615b8250a627011c8c6c4df23194c462cb8197112604ea987c12700b94c3600f8252a617471c88353098a2e2442983c12b023a0d9a982c8a31101452e01c914a929705dc4a5530380760212980c11b06cd4bfe0348366a5fb13cc0cf80b4a5f7033c01c8537025203ba97cc54f0a294bde05a90fd013d150627187d50a82175a97ac6b3220f026488352f38bae053c978c42b11ad4bbe33192a0a5db013403952eb8066193c974d2d5013d4b9e27382c1008202ba972c4e7057a02b2971c2a101414b8627981a301714b7e076876f01dd0e9e3cd83a6a33f02fc4e1919ea5bb04bc91252db80660a8496cc65525af028496ac9cb09054b4e43e887101414b4635b92cf8d6a1d12966c0ed01de1dbc19e4225836a052a07bc0f704494b2e34b8ae2a593192424152c789be134a962c5510a294b0e27989c6a58309c403a52bf89524ac272cc0471cb147e626f91f8a53b13cc94e52bd8aa2458295dc295146d4ae60128250a3f3198c8fc40f7864e03c607b801701e14ade8cd920121094ad600390f4a5671194098820ca56300ac13e927524664212957c7c30e894ab62d78744a557138c36992a98faa482426952a78362492a952c04504a2009407752a382ba04f294fd29f013d4a8635982b70dad3a960238ea4a53f21cc4358072a53b068c05a529b891a122c26986590cbe142c2d58744a5331f243a2529789c64a563e786d2a5271954241526b807a04bc935411f856e047a948c2bd22514a3e024866309214a36426884b0f2a201a945c42d0f42201a944c63b0cf520c641887e0a50f02f40308366a50b14ec248525189ea4942941c6490dad) (ReplayFast.packedGroup 6 0x185448d54c189ae5302ac0c6150a01465601c9194a20300ec880519f824247b4146919eaaff193c241557daa9e17aaabdc4d90a0155e60269216aaef0364013557589d617fc27c55738d2a4c92aadc4eb2ab555c602692fcaadf16542e1556d82ee46f23dbc863127e1edaab5c4a92ad30aa447e55678952559a8d4c4a92351559e13f937522e1559626d93c1896613fa994c01726514bce272818d019e169c97993c0aac7012c8de44ad895a13fa113c007044d4dde1679376aac3157c24d5285808e4a129d9c5ad2765557e2ca85c4a93317042759117293155762799364a51f137c947533d89ba4cf29d1c4ef27464e7a9e6c4e52799556e30384f8a9db067c27986030b2a53b2aacc0cf02a1555e25995558aa61622aa9c4ef273d554627980b4a6eb4dd447154ab8c66140a99ac595266923fe02c91d08a9b03f4a5588ff0a99553e20c8793072e254c3f6554d89ce02baaa5c0cf0291491e0349246aa9319b426f86689e833d040d18fc6aa8f1e443db4f478132025472dcf471cb51fbe2ef87eeaa8b1e4c1cb5543926a1e0a8a2d145127d550608681d8aa7f18cc28048d590ee0282226c42905c50dce1b98749076a1e4422688d50f6954f61bd953b8ed20cf2a9cc0971dd554de08181cea3b3026404b91d8aa6b0abc7fe55338e9e52aaa98c28b0599546604c9518aa5f10c4402552d88520eaaa95c4290de954a625492e8aa4f13bc931d26323d5233e4678932a9bf165ca6f89d90145112e04c809703a2133c225883f106a17ca8c9c5fd0be51dd63c98774902b20548c95325805601349928074aa4b19249745523884a11c2a90c3810ec60cf21ffc3ff0bad547e05283dd119b233443a551d89a2132c15b86d893c3200c37849cf92b61a7c4b74987930e27842df89ceaa371f4436c5519885244fa4c5c7db0db1261e4c385bb0b7a274a4c3c9870b72262a4c9c5dd0bc2264a4b5c96b004d48f60d8816d247a02a400e908caa2f12cc28149bf807226faa8ac75f22f553b6a7685e6aa27220c48c551187f211caa87c1630145543601892e2aa171f643a2550982aa027aa83c065004d54162ab867906cd540e0b99134a90313cca40550189b644daa7fc1c5019e4c9aa75c44329d553f631984fc8cff19fc51f54fb8aa62182a7cc05f010d473e8e785c2a943271c12d804d016a00ac03980fb0836528202ec37b00b9066e16e93f280a7014c0cd80b4a9ef04a404553b5a76a01caa7ac38d22c5475e00991d6a9e7007c335849ea9e312d4a77c05f093d53b648c8883016953ae3d783daa2d3117c8b454e98ae6022a0c2c1850572029aa73c0d3035e052aa72c3370499538e0ba8e70a9c30604231840ca9bf057409d54dda232028aa6dc28b06255366330865b0e89535e0fa892ea79f131c9e743fb87f61f8aa6ac19f175106760ce91b6a9a70194a68c675093d533e2cb8159027553360b286030b2a4832a65c02f094e1202a64c03309014d962ca88c121f6180c97e819f00964d92a63c4d70c4a13eaa62c9c30415530e254804d2561530631294bf896613f2a5ec2a90141249e0a98926a97718c428154b982c649ee2e1927b121d52de2d6855901ae1452a5ac1bd125d52ce4ec809ea963019448f54af8fa21b529cbc45b05120c4a391c5a10a4b138c9cb451f8a4a1c8c28f47ef81fe1fbaa56c5b90ea61492a55c36f0f0552a601593b8a5ff019c97f54a789c2122a9e6c17b279952961b08298a9472504437546b894e0134277886f10e643ec43580b7016a01d4a3580fb0836096ca50c3752205527e0ad8940a93b010c24853b9809a13bc9dc8072a937009400c80f2a3e701148f98254a69b01349a6549991e613e2a4bc04d09de46dc43d946aa92b0554a06549381fe1522a48c38508e1523e5078a0b0d3227e2a46c4a709f14c36009930ca91721cc46e9275806a49d2a44c04501e600941295487832e46dc25f813aa90b0ec4531548389de13e2a40c1a3236d51fe15580a4a8fb280c502847d141551ee54a8aa108fa2ab2a3cc18f01e151c63a687828b9317243b387dc980b10cc402419189ca06440574aed8cca01242484aeb87920f3c1de8bcc95d32bac1dc8ae9075e2bb21dccaeb07660ee45cb4b73856251c25b8cc0516e61a145b85477856e4faa5d4c04d276a01d25cdcba70d222ea25cace5705623d824d8c31f064a26c2575caeb172a0f145cd5475854a451c82254739c46056c6f2440983121022a38c2ab20052e7ea388ba117320ebc5cf5471a8e22e6c1dd8b96a8e30ed41e38b94a8df040c0ec546d805e496ca35c4a7005e01caa34c0330141519e27780b6a8cb12942558c50a8c71a7c51d546183121f4e3e985d2928343e487d84f31281443e2528482845b443c11652e980664ba2084c109004d517e33a84a0a8bb041c013545b809a02caa2cc78f27e21edc467894ca88713bc05c50e78cea439a5b7d44316dd515e2669455898e1b4a42fc85f128d514e462893e980b1a7c3448c04a8a31a1c34e86a11711513e01989ed09015136266944b8efe1df43785449809a01d2a23c15b0145511602280ec90ab11e442a5381808a03c4077831f2701510e34e86a10d262e1a5b7cb6f0d2a1a7c6004b6f96e61a445b7544189261642931c04d24c621baa1fc1950be950f649e813aa877131c841c61d210550e62b1849c8bb3)))) (q (q (ReplayFast.packedGroup 6 0x88446a8d2f00660a9405088771186561ca0b84e313b232ec04c85a722263544382918e91ab235469455a388860f62a0bc8d51a5e0174019847901220c7418d8d61054a028443b886f1186213cac3804d19e648ec62c48d591aa34bcac784e313b200cc23c8091063a0c6c6218cbb009a12a404c85a7109e4ec4889886f11b205846a889270e0a33843168d3691ab00ccad1829d056e235469788ab282e341aad5c5a709a5463e69b918f19c1486690c820cab47563c27189d9062a568c88095a91aa21acca3b910b28961f5432d92092226026465d55a98e0a34da880c05f096a4402ad3c78b0905568e6978d070caa214e01982ab10a60282915c10303ad27664ec815b1a5d1886310957a93b3276418e8319281a21bc87c8941027204fc0ca85931a8601749158d3e93b30c7418c959f19c2065ca0689d90271568625a90feab3f05540ad8ce8ab3b12942ec558f80ba34fa981c42305d54b8e3ed9584a5634b8c150885390ee22acac74221809a310a042c5950bcd01761108d5109ea11e4048805d0b2a5684acf8129260612f401c8853010930c6048831d06364ac2429c2211aa213d4019847901220c7418d804b10a64ec443f81532b390176ad1959f02524c0c25e803918a60c546188cd3019e569c67b8633232a05ac9c2820d00ba03b2ad3d59f02524c0c25e803908f202440b193b100960212ad1d35d2b3d5686a188603033e21bc87d88c1110a02e4375c6eb0bd54c0ead1959f025200cc02f84b724764c0c6768d13286221dc45595a0ab4b11f409655a384421c146a8559fab3e310cad18d36ab3f08846a884f5006611e4048831d0636310c0268853276221fc0a981632b3b02d40ca8ce123c718cc8f154158c0250b2958c85310fe4422690c6332a2d30960ae959c97b704aca0a422198a6088423c809117b64ec4a06804b009a21bc69092e90caa4ac42598c24a563088425e92b09a432f6ca068875222e21dc46188ab10de024423c93b1009a012c629822109463484a0b8c252b3e46549ae8cdf2aba3472acfd19522960a2c67095872b3e32faac3c2a52b0d567e0678099025200ec9ae8027046203cc28b812d1a85309618a8c25187230fc24e8099019e247c2ab8045248e31742799365187a05ac3198125270a48daa0bc03306360c5c32a82ab04554e160b581b32a9610841034d2189462f6ca06886f012211e49d8804d0096314c1109385187231340ba891f1a42557462e538589464ac65ed809108f24ec402589bea45f128c8ca4bdb844202440a9816702c62f6c25184a91a43314c18a8d21137e309461c8c4d187a127424f80cf058618cc09285570cf20d9c22e820c9a43314c0198479063a0c6c00e80130096213c46c8d21090a145c07a80ef06fe017c00e8315184a30e46268c3d05864bfa690c03308f20c7418d804b109e21bc050829d0c92195402f8c4d187e0cdca004bdb82a600cc23c8091063a0c6c5ed801d0026012c9c2884f11b2120428b80ef0252310a5edc16302a6314c110803308f2024418e831b17b63484a0b8c39009a4ac49c2884f196e0094437886711b2028403a8483053a48ba690c03308f2024418e831b008a310c02692b1109e21bc46c80a1090645c414e86491a42564626c910aa82f033c0a9803318864e1623c8091063a0c6c026884f10ce4e129b9c51701de03d419b812519d12f6e25a919519c10886019822118a634dc9b98bdb00be247c0948cd3094a55d4477887111b65034240848302a6059c28b865501e2330419b8cb697b734dc9b982212b22017c2528bdb281a21c447795532aea247c67b4bdb819e00e418a831902a6059c0b18ce9282e04a48a5849d123e03bc24f855719ee157c87785ff07362f6aac8d3731a6e0884acf85172b22012c8ca5591806611e4048831d0636213c46c84a509014dce69b95a318a656449b98c38ab4713bc019847901220c7418d804d109e4ec446c88ed2b45564669b84ef006611e4048831d0636564442793b111b223b40b18c3d2b47532c2dd948cab2334dc27782210096013461e9431123e21bc9b28c5ca6e734dc23c809127664dcc0b393b1281a01344388c5d11de56429b9cd37044200ccad1816b2766033c0269373058631329b9c4ef062a012c0268c2518ba12742ff849f0aae129433c923709f230fc477865526e5568e9d984ef08f2024418e831b109e23b46218d430bfe5232ad0c31b062e195411482712295314e0ae940f13b25672110d5a1096e058c0b3815d02a6128c019847901220c7418d95a3109e21bc43388d911da0284a6484830b76520c6638c53019e46f403a80450442344aad1c4a3006601346298c3d187231349d98c5d024a55d447788db2992120c28b865501e20cdc61f55a1894611e404884b727625034026886f10e2314c87c88ef09de55d49cf959d18ba30f49d98c38ab3f00e40909242ab3b0c7418c91a0a7630c7418d8033276250328a6d14d0de1566e0d984550411566606794f3004d565e31d90e8ab2b18642e85593896e452aa72c04529c956462529574ab1f0c6c18b80310455249ea6489272819563623c8910ab17138414d49c1808627028d1c1772345274618d831713a1561e18c831702c2561aac4c5a52685561e22083d6a677168499d55858b4e05f42eb42c382de0e6c0d9814881570b0c055558389ae) (ReplayFast.packedGroup 6 0x1f3c1ee83d902b6110c66e4ccf9aba413419f8cec94f729ec0504cc1997e314c6b04c2d8a6e561244dc4c7099a1b6a0d6c4a3123d015e05d805d279e1b543d481ad1502226c1a280571aba2f44826489b9136314c6168bd1254e33025e8c319062e00cc5e84c2da54e32fa02bc319062e00cc1a2805719ce33a45e8c2a502ce547a540c6d50f5202ec18c831700661f3c53d80a110ee230c6948d2f2b46355a53dcd29054a34ba44dc319062e00cc6b78d61054a028443b88c307ba056c9538cce90a3025c8d1817729fd0d160198d6f1ac233cc19fc2a52b0e233405041ad8daa06b49e7833f18a64a9c65d433f94f61b520d6c7d10fb61ea40d68d971b1233b4629943102c6331c43a8175222e39c48d98d8c835b1ea402e8a7b19c2015ea1881630c1a015c43a84a7277e445c25f85c280af314c1a3833f068a0d0c23c808f2862058c30688752762228c88b85c30b2a214402b889b111206b408b81ec94f71f6c69f40bb80ba02ec64f4a718aa21d12535c1bd0181150618e831900660554a59813882170cbc12740bb81760c341878383062a030489184250216018c6168366817702ec2a083152b7e0b5416c8a7b22423384535831308ca29c4540877d14d129c646b8a70979f1db419e4a8186322a046a84a6baa7a0c54adf8a7b22420b6416a80bb14d529c667b83a494d70c6418b847b1aa22f3c1208a6114d60e9437287a114e12f3e18c8317052e29b41be83a514c129ee16c82d50176150418a95bf2a7a1b546708bcf06261194534873914f52f3e36a83152b7e0b5416c88d7179e0a2418a8a7b125e1ce44e14bcf86320c5c14b837d07162f443488bce99ef1cdc3d189c306ce1b64030908c94db1cbc39e866c94d3270c94340bba7e629a43248541062a56fc04b953d0066023c16a82d9224233dc87f9373094602ec974815314da5744189845f19c133de18a95bf0a8233dc189845f2b52340267bd53d062a56fc2a08a6905aa4484536892f05b20b5405d95c694db338422f95cf062529a62a083152b7e54f436a94750fb61f44a36830f05aa0b645348289125e02ecae18a6d09b21b5c35a90e9094129b653683150176570c0db90ef094129b661e8ced094a33da534d185062e0a5c1be8a690d2229b22a0c541062a56fca6a86492b5a43fc25192e902c234baa6ac541062a56fca6a81db0daa571426c957b0dae1ad453d830d061e03041448425107e11c253dc31905aa0b6433d88d714f219f453d55c5862a56b4adfc2dd0d66488c8e886f5061a0c3c060810b08660e0c87745418066023cadf86490a8257349b9c31d063611e442cd0ff017a128c02588588a834fccadf8649062a4dcc04b953d05aa0b6489080bb2b9a136487f84a325d2054c0b185412ba20c4c22d95c4aba30c6418b8241060a298420690ed0f8a051c1d5454188f6573ca3a86d9099a1ad433685411a7d573e18b829706fa0e2c535868514d9571e14495c6ab7f11e404793cf0daa1f6cae795bf2762012c05e55cf8daa1f143e8831526e651b418782d910020b54a3a953d0176573426c86d70d6a19ecae782892b89573e18b8d51052e0df453586e514e151b618c831728d9573618a95ad26e70b74359922323a20c3418780c102160e0c22790ee99ef0eb46798c53008a32d4067817526e639c4a65878b19ed572e584869f15a9572629385d6ab8f0c5494495c58942570e3c0810d06cd57063e893e8a9ab34bc0b094d51a0d56feada8153243956f6186830f2b770e0c14b55b982c2058c6b755b7996a314c67955b582c6055466755b189c61f6c0c4888ca8bb016404b893700fe5172ac7c11b23d954f6a6f95a12a792a0654086e514f554f6ad488ff1aa153c6241878b8f1655d2a6fc05d193d5356019809f10ee230c18c83170556214c1ee8649294f1ea436a549d866e093aa0ecc5300b202f4891842f062a32ec616941ca8eb0c6418b831328db0f9c1fb8a60a70713cc9c1531182b24c422a6c74f0a9920860ae94de86e720841b9540b89e65352575c4e528150ee657583b8a8c3129ca3653ef896e4fba92cd2590441274601689d0930f054c4c354478562511aa28c3ad28e9451e154914696e351445b8408d8562023293fc06724fd032e18e80ca8157139c05544ad89aa12b23bac4190ee950ae3179460a82f1394a1553f988324fe297cc5a925f1275e27289d6a2bf011c8af53c789ca4f1a618c3f72a79235602194a684431384a4e407989b2138c6c4405d806611e4048831d063653c402e829d0142310c437804d109d0176a7888d5006611e402e958f09c61f6c621804d18624fac6a8405da9e2235402e8033012256d432495b7282e1f6cad884cd044201e2a0bc47901220c7418d941718b156de23c8091063a0c6c26c84e31b123164252804d10b156d602e8d3f11aa56ce3ed86d4a9e3235401995b329e20a7415f80a110ee22ac882c31b1a52441468354f191aa563c3ed84e30db256cc3598d510d6a235469495a9256253c4683866b21d25392ad9d58f2b621acc6a895a12b5156c646a95af8fb6138c15d86d8ab5b56a46a84c31986234a203cc03308f20c7418d884f276223640a980790909505e02684a910b14ac632a918f80664ac2561cac1151e2084561498b89c6262a4ecc45f06252356697803308f2024418e831b11aa0a94050886f109e)) (q (ReplayFast.packedGroup 6 0x56fc187873f08d6200a466c5ef0be2162a0e5c0610395226627187db1a0256ba42cc5ff0c163fba3d9c07f27e60b6416a892f00b2025c01c958f23da277c09393372b861ca63bf84a080ff4fcc16c892f11fe0164147872900fe127c24e873b021a43ba394c28f27e60b6416a892f11fe016404b89df122e570c250877f0cd65172392c163025918ae27186d3099a173a2a0c2dd07bb1acc8dc43d9ab4e556a1ebc59b11090d1e19b91f3049e044c1388076868b128ca5843438512042a19fc5970b2a3e0218ec59b033204f218dc5c30b8e12fc23e84f8862f0c7c190840a83bf0c94190814e8357041c0819444827f3e840ae8f3c8273129c022824f04aa09c4012944501ea044c28b80772466532a036c6070c22436a02bc05729bd017646b814e80af017403693fb00ae0a7401980a110ee22ac09c833f053a077a09cc13f0272338209fc06d00ba18b4abd413980ae01b402e829d0066028443b88cd1a5e230c18c831702c20f5c222920f1aad01762a0862b1a6e015c14e8033014221dc461806d00ba34bc3e787a906320c5cac38cdd07b2110c4748d0480bb015c14e803301420c7443790f910ee230c03684e30b6a01741a3872906861c9418c83170d7e0cfc0ed831b1a5e0f741eb84430f6624fc44c8345197604fc09c859b03550d160b8834486370cfc0198479011e0c6c18e8057053a0284437884f009601b42718153111a34bc0ad834519a613ac2ec84a3232a129c61c48538c0a13e2315c0571a5200cc23c808f06360c7414e80a110de213c02591d12b59150603685410c561f6c02b82bf09c60a740198479011e0c6c18e80a110de213c0258877115606244468d3713a2350c275922f0bb1150603687db00ae138c14e8ce110a632ec2a08195125d214e0198479011e0c6c18e80a110de213c02585a702fa56142ea8517289e128c4cb462b80da1f6c02b82bb09c60a746ae862b031222346b284eb00662162315c057057e0aec685806d0fb6138c32a8c2c80db015c14e831d063600cc23c808f014221bc427804b0c5601b419f806d0066015c14e80a110ee22ac0efc2bf05de4412036c91b0066015c14e80a110ee230c4298319062e01b469f81df1a5e0f743d7957b0c62355a429c91b10a5274668389d11885214e4298a7b067f338419f8d2e94f7214c02b82bf0e364ac4689485390a6246e02b829d211a00cc23c808f06360c74050886f109e012ca0d48cd857634a2429d08d1a5201b402b829d0066028469f8479011e0c6c18e886f109e012c43888ef10ea445c15b8d2f10b634dc0ef941d10a5216e0e380bc90a7214c2538d6e90a730f461f8c5d10a65694aba406d80ae0aec15f806d0caa342a42cd59d01410d162d38222867f00cc19f405780ba015c64f4079814a23341eb405780ae01e49fd83448c5702f40d8908c868b42341a2864900ae01e418e831b006611e404781b110b10d168468079036202ee9e7924a80f3015c26c80bb062a0c6418b803300f20d146798a810c92463c48d809f10ee21cc46188dd10b61214330865b0a2e34bc152958707ae0f7461484430f524824682862b0b9d246e26c81532b3e29ec65a85a7019e468c0a781c50c4a246a53dc649231e00cc0b08d11184e29ea540c34500f22a02428c5a710a10d1603c805709b202ec18c8033068a33cc0ef809f10ee230c5e8864925d2463c251885b184e0a94ac394eb1a0a18c427d4c2789460c5402284a9122e31325e8cc2719d2529c5e84c278066027c43b88c32b0e34ba42dcd112b0e337a0efc1672b7233a203cc05709b202ec01980790c9230bc3ed8d29231e31240ef86610cb6314c04f886f10e643e446e84850a2e31643ed84d9062a309c904885a98b3145c18e8319027e164c42d4c53989232ec0aa8ce083bf00cc66f8cb702aa150404f819910e6347446e86150b42077c2424c498fb613640be85a7199d30be03c864901760c54036918f185e56dcada92e90952128c6248c53196e33dc61c4c49862a346467b8c58985f01e432480bb00da00cc676887311ba121428b8cc700f219248c78d0680db0c6c18b803308f2023c6738d611982058ca1880cf02ea4ec4974887710e622ac46e84850a2e01b41148c2f1a1501b6251804b04e201b48a58c4880f356cc03c4ccf8c4a175203ccccf094601e418a8d070952310c67bc03b122d333e846807919e600cc676887311ba120428b86d50fa21c646938cc7819e05d46174cbf819e30be022833701e901e69588cf280af02ec18a803300ae19246678cbf19ee3574617904d231e0a9468980a10cc2196c43b8873198e230c46e80791b12121447492090a2e33742eb94d70b9d33de65f8cf700ad32fe65f8d36998f30bc18a8c53198e4a9c6c6c5b1255932fe66780570c9200cc6c684e30fb606244468cbf09d6350a6c6c4a500ae19246678033090623744788d8d211b32ec6298d3e9b1b4ecc69f8d6faaea350a65fc4a50fb6138c24188dd11e232fc27c4d01899a1752679c0bb1a51333e02b80bb006633cc6678cf78c9202ec252803314f7120c471887914f533ce67980571a6e1f6c271864901761c6c6164cbf8bfa1754266898a985b11e40478ce7185a32fc0aa854127624ba40cc804b0946247c6b24cf380ae34dc324803319da21cc46e910e99db34fca188ce099bb0a9418c83170f52) (q (ReplayFast.packedGroup 6 0x4952544d611053a2a2405986bf0066117c0c08337185a10143cd864f0906236447190fb10da489438895e9061e4fec16d87dd07561d9c65f55e9abd2475470452258c9e0a7419b81810066120c37d88e310da236487d845f2bd238448eac04502420a2c8ea9224ac2302cc3878f12abd301349769085022609c4af48202a76b01349da4a89816623f41588a892c1f1c3c82b4a898c9e060422f82af0d7e11ec23b8a97151225242bf8ab71056401a98fc337263d5836012801901e9582e31495b8ac1317f4a41560783064a92b02c31f06421012b01c4c709fd4cae09281830a6e4cacae955fd819e48da98fd31f29c9017600b805cabd70ccc97f5201a336480497655df8566527296bc64925ad02ce91d80b2a04b1dec3be884a988f1ce433340b38e2257f4623960508d6409431b80b32bee18dc23580330c9e120c4718879014a054c4a440b3abd60a74189830f04e20b3c0595025abbe00cc327848311c621b443c88d921f611ac026919b11f601d414e82712c060c2c31182cf25864092623c711188e581625184a92be23822affc84d10921e243fb92ff2a0b1274a82849e988f57f4327846b2c0a18dcb03829d2c061bec708829d06260a0c144830f05620b6c6238c451c0a0d9c0c095ff0419581e019848311c621e4052815308d618dc4a456058e2257f432780330906238c43688d921f611ac47e829d2c0a188c7048033009a01d4138830b059e02dc2799066ac0b3824b01c64f0066120c471886d11b243ec026807325d601d4089815304e2081caf4d5e90615580697f891e81670134992908502a6219c10490fb016557ae019919b009a21bc43990fb10d601cc03a811304e257aaaffc103041157f63888f0b096657c2a15d5f10c6e50ac2bd9168985f0acc61755fb878e291aafcc045248557de1578df8abeb192436255f39b1a0542af8c6370a0557be092893aabdb06548b253898a2e4e22af5c20b062257a60ca82cf28b5579e0ca8206abcb195c362492790e2236c49340b3832a02ca8c5c5352315571e0b191e699ef05540cc8cf6a3cf1eac8f34d1dab8e066468e49978066173c2ea851702a6265aaf1c5a702fa1752673c33719cd33b60bb8cecabc3029432492d481ef001c07b55df91f637f2ab1c01d2ac5179e27885e6aadf180cab755dd82ee174aaedc18f0ba557660ad81551f911f4e0c787d28b3b165c2ce55d78c6a2122aead0672b0e3d6a913c0cd244d574e31485370ba50f9e21083e711ad574609286290306174c1038c3101e15176092853728b946c602291b0ab9f167c06054b382aa52ccae355cd842e009a9cdc31f01e51abe30e939a8b331abc2cc8884ab8f055498d55c5a6ba41d2adfc711208956e60c485d2ab6f154c25095b58dde17caad9c649068d56b61bd8366ab5314dc66355a78ade1282ad2c87311ba3572ad1c64910a9567e382909eab3b0a84801558f80ca127ca0dd3f304d6337a91ed41b2479561e27883d6aa7b18642d091baaa3f0494a7fc17f01d953ae29e833b01e5537e28b94caa9ab05fc053541b8026506aa3cc17f041946be31a91aea8eb0ccc078546d8f021df42fc537380ca4dcaa2ec18301dd50de092941d83020cdc078537d8f62057c2e153738aa606f430f85f909421bbc061534f83021174198820d266f15cc078532d884611ba995d53b01e14c8e9199323207d248e49186c48887110c7f053238e2641a298fc02528894bce2138804a58301cc03a811304e2522295cc52b23d9344629b8d10a4671c4491952b191b245c2956c71b1c054a1e0cc859b0bd548ce38d9044a45f19e42505227819e074a8f6c0d125f1465643488db24e9463e10b86468a9f153c933510f8bfe37ca882c0650aa61282846c8ef11b635727f7c7f90f4d3f9e9a793e49f4303d479ec02504a936260b9932a9adf1c4474d4d1d83da03149be4127824e34726b2c31f0646094a6b0c003299d095e3fa82569abb00d49494d578316029a6a1c31f06461cd43a1866704a534fe01c811b019a03ba69bc28d050a0d9a697c175029d34a63f488449a4f040c1b34d1d8666511268cc59f2345344e012824c9a230cdca3c41cd839a482a423c4310846211a685c4a91c1117062cb85c09a0f019401f89de9a0b2244453932326350ffe8ed817309ca169c9e383ff25e517060ac85c09a03040c06987e699ef111c30481ee99e7034c0a84ced8b4e175a2f3c1990b36179a432c8c710c933a6067817301dd339e067817528890f5e04983d699c316b4aac4cdf925e50dc9f9490b82ca180ca66890b238933762548dc08fb3334c2e887d92411333e2548cce99a717542e985352411333e2528e089983169c9964cbb8c1e32de22281ee996b025c02c803b13bd327e16c80c1084a0c3a62ec24b263d316600b92b898a70c7c1918254989b0a24199824e9893012c96091d69887054419280d725a12ad655a8685156d30fe0b081671fb130f6aac81929873165c0ae85c2985f0cdc0c08c2d88be1032614c4c7099a1b62613c045184e093ca00825505060a2448d832314d1309e18f833314f52f46031922695030b640604a7b80ca24bc0db922693a31dfc3c080650941272e7e581671fcd265e05289cb090101fe097807e92370b640dd80c280ff01fc04549178b2e16546f148ff8bfe182c72048e985ba29ac17086b30dea) (ReplayFast.packedGroup 6 0x520c81685fd0c221f4c81b562d836e400c7d295931ea2054c0b181551ff240b27a8cf512986383a7a8c03308f238047d2804d037641a47a8809f122221bc439851721f621ac97e92ed2aaf40c408995569ea3054c0b18155205a3d44ab9c4d70b4e22e629b88b8837706ecab992e8ac570aac829562989664a8a80ac1b716e64052801d23b2b2606dc70781b72986400aaf8c1812be1589e1458e12ac4b1894abd44b580be12d424e56238906192436a562184ca09a41b3561f8c6655eab0ece05055637e2b0dc30b06eb0d3c1ba51f789c61b5461491f70ba9577e02688d911c6237487d886d11e2577ab0cc4bd298d585e0ae8940a4af017c25b808922f61642881c0f524ae03ba1bac34d05d9096e1ba804d138e02d412d9102ac2b033c0b5814e91ff23fc71b86051c79584e15d86d50fae4b3aacac5a103065652b08c18108be0832aaac7af23654a8e30f9554934b070c1b3459d857652ba1cac4cd0bad06862768f328197141c444888b117e032c43189a5034216741ca92a30a4151ae8cd8033227651aab07c61b22c9440e07d841b220554969ae9030a3ef054ca9246158c2a47daafec0cf02d603b2afbc8db1a1557c622f8948abd3057479f55e79fca05747a453dda79e4f72a74c197299d486646b86d49ff34bec7b04083824200e40419219024200e4a748ff8abc304a407654a7a94e0c6a0ddc4ef006606eca4681e103d24ed2984c15d26114f4601993d104e25122aefd2ed09de520c05a81130bfa579aaeac7db09c61b6a9bbc04d289213bc9bb80b692bf257c6f85593836e3c3aa16c2cf04e20c2a82ac4f50b36068ca1641b7836e23f4880864f0d7e11ec23b9054a61f0a2c6aac05f2b25021e01c8087261e022a47ec8fd1aaa0ac4388904cab774e5c1868313084644cca4855ad86ce0b5c18895a3884e1bd2952c42b03ad342e24184810c92145c95242d785ae342a9cdc32527355606159803308f6384caef81532bc154d60ca8148a9ef05d490e4d559aaa23f29cbc31f064609326aac1b71aaa440435f847b08ee06dc6aa864f20ab12d454b4ee3897a53da6aac1b71a320a2cac04d198e2254d2685c2db06cd311eaa9823d286106de0db88fc8c6f120c24086490a2e342a0dbcc470066193c24188e310f206dc31b94311c1518de15881b71c0a311c31b81b725d60554ad48dd89a1701141598337031e3e82623c1b7068918de47e95f7036f06dc35f803308f645c4471887910da3b8c6858637277a4bac47e815302c2055414e8d190182448c009801f0096018c0308c49210a09c4184824d084a50ac3b68c469a330a7435f847b05ba0b5437d8d551ec6354c83990551c260a2468c4637836e45c47718d0b272e00cc4718879014a01fcad1912300c603046718ce529823ec40ae81671e7e3eac31b82890b3d568e37d95a2a72f01fc14e82b10df6568c891806300c2338c6728fab272e327c1b355a385ba3eda685c1b71dc623f414e86fb1a16448c187830d00c656ea685c2dd1a154bc61578f9a9dc745c4471886d10f21afc23d92eb11fa054c14e82b125e2568c9de81551dc60134842827127a253048274ee39dc63c1aad1d17111c621e447e82b125e201fc7758fab22e2238c436804d210a09c447e9581853a4bac0a986bf08f6384a771ce13066e09c403b811319ce03c429b8ee2a5e323ec03f8f9b277a23eca608ffea2eb01146b2801f00c245d2676d1a319824bc467655578c36555aab1c553123e16240709562aadb033cab6557f89ae5602a15c31f2b594f4601995df066e5394324802509065114471811310da4bb20dbc7111c1245c4471886d0e221afc23d92eb11fa054c14e82b1209a06dc0aa95351c2609c403b811319ce3d6a1a3c2b3068d48a603282830cf248a29d7c61d24cd44ee050887111de21bc87d84ef240246dc0f294829c27011419b95df29ca009410b913b01e936c64d5809e8c6f568caef434580fe379a0eec461061506ee27788ef11da23c443890fb10d647ac8db81dd25d906de03f8fae816716b430e916480ff02cc9f981bb094602cc03f81bb094652ac05982d905ba0b540dd84a30e1e18dc23583450c6a27444978065093e06dc39d836714d71e2494646379c26129c83643d782de080a0ddc0b303361c3c059803307ae1bec99a93af14d6448c0608063037655fc4718879014a054c6d8846b0c6e57c49468585041936c60a98db11b6629a42328948a75f0f5c37d933501660b64059870f0066193c24188e310f202940a9907f08d618dcaf88209041a06f42c2928ca66b1bec99a4f6582ce056c7bf4f4b8b66134a1ebc70f053a0f5c7a58f6520fd4cd6388906a9e970ac414e80b305aa0b646858d551aa63d2c82a4f6588d60c3a7a5d39714d10f5e059870f275e1aa415882af053a00cc0478479296a24bc0d8864f090623647a593d109e20f5c99a8f651eae50ac7ae53d193a252d46a293d120a13d2e80095871e954f469cb8a7aa75f1aa40198479296a24bc0d8864f0906236438295d4a5bb05acafe434385660d0a92aca6b05b2187c0de946d275e018c88f8a6908ca4f42685c2af200902ce68580b3094652aa66cccd919b60d9a912c4f31109475e2548e349a1748ec8eb8d0b0165475e25280b3816623f2544c28b23ae4b724a4c633129102ce05982b11512583a65fc1210516))))) (q (q (q (ReplayFast.packedGroup 6 0x145c66346418c8219ea900c4a9036d035e2a880d6a3bf44cc94651d5a60e526a8dfc0cf032546f60aa8f76a2d3128c989515b8cc6137c942493b92765392880c03f1aad213e15c912888cf119c42640d781ae213a315c6270f9e138c31593c50da52dce2718b72a153168cac450a58f9e1b5280ac61d1099400e0e38ce09ff3033c6974fc98b2e05648f343db8f5a0f6a4a7c4e5012e4d6c2d3817b265110fe21f894e923321e448c403d807a277a7d0c15b0d7b00c4a3f46698c7a1af439786689ee3412c1558ffa9aaf0ae46ab4f5198ea31cc1b34ee380764e5a711c7171dad384e36c86d50d6a19b2116cd5d0caa08b209fc163027d0f5e0d883d69c031e042c54de58fd62aca67dccfb19fe0d9a6b9c15502c63d726a4c7db09c635226a6c03311b6588a44cc18f11313526ac2857316e5342e29b852498c705440a5816f07492dce3ed95e287df0fbc0a747c78f8e542a036c60d00d9257e30790c6927b1cdc8ad408d811a24f2329c181066e1012297cb150d0a2c5a290c52f01a203ba07cc33701f1141e4af816302aa37821c9c4e3237d083e43e887f11b621ac926848281f3011410740cb83021f6cae940838106032c07c813d013612f452695311dc504f607c8083036e48ec9878b7281f3564c06580831a1606dc6a4813d01f2383c0db82750066028443988dd09061924435886f21f6513c28b809b009a4804a2492c1063e0ccc1c9850725fa00cc050887311ba120c324886b289e145c02692c106660c7c0db90751a9e318a283c08f08f201349d88cff19fa096c63184f31fd50e4e0c984b3140503e609e8d49036e383c0228033289e145c0db92010226490c1c98f610066480408980a110de513c28b81b701f10e4e1c9815b02ce3e2a1c9cf7102ba429209ecd49036e4fec70780450066028443988dd0906194c325864910d621bc87d944f0a2e06dc23c808f009a4b04ab68d732762414c09e8f4925fa3e3c31284b32ac504f62da90f921f63ed499f9487032e12fc283813d0a420e4c47b8d4d10c535ceaec8f7102c23d226a4c033014221cc46e8d5d10d621bc87d944f036e38047fc8d211f49342eac98083036e383c8348d491a9a51aa1edc44507b5318e25985ad2c1e247c0e492fe827306ec62c40cb81063d446858c631ea20acc0658c631ea20acc09c4c639ea2020c6318d0b85165602631c1b701063d441598dd300660284a2788730a2e21ac46e95b309052e569c5814e96e700cc96c8033204e3e94050887111de400a4a4c181129124f65b99052909f149c28a46378e2e415a1a3c4b315290a062d0916483770a2414183668107020c80a81b7006606ec140809f10e223bc1a3910120d118b64fc868314190d1e0db8fb52ab65712140c28108f60a740a9962704ea576497d8f708377564c0dd862c8413065c49e94ce83770a74ac990150106032c0db8209037609d613a816102ce3f9213acfc902c64292104cdf502c2388a0ddc1b7010657640a990152b260a7401981bb04ea0824140c1611f6908260268fc91ee233042d391a30856560c85481d728164bf40818271041109d682681611fb906ee026803309de06ec7a491a3032a2ea49da80b504e2044c104d5f710f9032e0db803308f20cdc065820925d2027c488864910de21cc28b940110d6331c1a38de51bea38e44a08c471c7e38cc259891e84130cdc02281b70066054c10493d110d2236c107c4830902192428b8fa0841337d40b18e38819706dc019847b031e18dc70988e304e221e44369449013e37d40aa95a91bc9020e80a8045053a11ec065828b151247549cb864906764ba433381530e72020a065c29d2b26405409c81b70412342c8b48e0f0066027c439886b10de11e4488851725d2194c3258649053a04e40ed8045036e026c047804d18c64c94976816b04e20a0413a811304a2083c427906901962e5407cc94109664a8c83a40cb8066027c439886b25da03e40478479009a4ec443790f9122235cc0658114a2d306dc8b491bd1c72059c71151bd82a601140db8033009a46f4852815d024a18cc7b892432766145c854848109e6236c90b51bd836e059c8385169a3be4132685d593202a082402281831a16135c092853723c62524a2e92432b2a115406681d89a1706dc8344c63809a011401992e9013e4c94324887304e221ac46e8c592379082614e8139008a06dc019862d02a60824631815d02ce3dc409280cf276603bc8548517282255d2631c1b720e118b60db803325d2027c439886b0d2a51247074209853a04e402281b70066049429b894b28e614dc0c1812501e2574c3b4862909de11ec10496071a16199caef873d08d61f7a104c271242a2ea209cc1b708f6060422f96271c2609c414181390412252471990c9264a05740928ce71f0508260c0845f066e1014b0281b7006618dc471886d27a2318c719862d041245a4215911e827311ec0c09627066e117c0db803308f2549409c8e39024a339c07893091bc904e6aef92c9027154960928d10a02b3d440db962b2029400eaad95249ff3145c019804d03764bb497e9557204d3d46ac990032c5a357447188790caa4ba40db8f511ff241c4a188fb49ff3054c7da81551ff11f4e29b87d2ac5b06dcac990031ea200cc23c8fa52c5a027c48888710a2e23bcb179027097a017c4df562f988e) (ReplayFast.packedGroup 6 0x198c12948fd86ae0d2c19188fc9933341c6504c6f86460c9404b950698d70d5c1a5829700520aec22f830a98c3013405b887f10d6317e255911498b70c8419281b102de052261dc321063e1f6c0c4840a986734ac1508d08943b0afc20345d980664ba405081530bb122ce459830280531c6c0144a1b992e0a9469849df808a09524d8c4ab146d2646253946a815700fc05548fd863e0a64126454194c629cc1dd8a8c805334ac2a08ce3186600a4650413d8a762352014c4ef136200a40cb81552a4e277c09e84a3132223f4a06809f18a2000400189c52622316a4c8c29d1b0a34241578d4a827b13bc4d88029032e055450d952706aa0d6409a81cf09ee04f44c88c51095e287a50dc8ef282623b24c8d55b13224d746be49df936200a40aa80a311fa13bc0cb886f21f602d4025835506b204d40e7803912b2277a47ec029032e26c40aa886f21f213bc87d80b5000a04ec2c9804b10e223bc4a0952706aa0d6409a81cf18be06b427784f709f204f450f84af11f900f623087e4805332f401489b1191200f443790fb02a631141908325009a32c4a93403d82a647ac0518c6102ea0ac46274029936200f44378a1b013232240a9809f0052498250dccd727c632e46c282b3053a330c0b080a2807b43ec01e92fd18de4d7466a403d807a31bc66b403d8096286c01e80991979286e6358323063e286c50e86572816005404c8cb90516094a50ec96d2815286e3a187350ccd26c650e8095193232ac87d8a1b136213bc61d8c5b009a367c8db4c3b9362287450d8cd102e630ea658d2fd032a05442d68d44987726c450e8c3b196233146abc4e122bd33466448cd11876494c6628cb1894e51ca655ca1b143a26c44768cab196232246688c3b0956554a658c1730e22335a655ca1d1953025464c4a1b943a26c4a088cbc936326c450d8a1d8e22323250dc35506b204d40e78711032e00fc39f873506420c7c50e8a1b1aae35c43f283bb1451326601b92609363325c01f89b09867338c2a08d2b06ae0d541a58359274e30cc7a88c991941264602f803d0962264264cc155193232ac14e8ca9014532ae0aa8d851a1200c404f8ca990de25049ae8d44993305540cb9527188930ce9d38ce30a8230ca644c35506b20c8419281492716077a63cc5a701324bea634c2b71b0930ce1908c33198232f2619cc3318d21294644916918a231e46bc935502c6549a644c4a522d231ae6378cc498d345a465384a7193130ce63493d1194230cc6358c5b262e35e2635c4ef2aa6058c47788ed10e243ec04f80a3000200a4018829d25fa02d40ca935518d63216191831f0cc60952635c3211972338468f4c3389de0c846198c6b190a31e404c9553007a23b402590fb25fa02d4644819519c1326661a8c9918df00e404c926098d34f44634804d195232146378d78995313bc19093a3277e51fa634cca7193232a463484df277e13b42758cb125ea32aaa3fcc6b032a067c6708c88a7a30d5c1aa834b06b23d446508c471a814e9e6958ce30a820c8419282bd285e4f446228ca1274e32f4a088d41274605cca9a53a7a74e4f1c6a04d9fa5fa06546cf54738c1a00bc64c9553277200fc477811311b6537c9cd53d1a7a211eca179464a7a350bc27393d122be31429e8c4ab285e0af494f8ca718a24d549d193c71af14d561908325032a065c0cf8cc527a235f26cfc321064a33449e88d9ea53f139c8af51e780864cf24d8c18d13613b8e050887311ba12946ae4d8585163b8a2a0cce30a82341e04b8323064a0194023802698df011c18f8325005614ec07980f50226054c94f45419a0e31bc69585411a6523f63a183570bfa18446c2855324ce4d522a0c3210a82330404b835506b2325c47e91e705ba03040e985a11a964bee2719112a3cf3514032874306ae4d526d3cd091ad70aac6984c9786ae0d541a583591ea115063a183571ad6369c6448c8d00ca4d542a08717192d369e6b58da71afa3604032874306ae4d542a087171b09369e6b587b3012e0c8c1928da718b650c4439806511ba009c0228c4128ca35726d3c479094e369c306816328624efc488887310ea12fc276851711ba228c88b85c30f52025c191831f064a0194013804523ce0b74060819503da07bc089843701e24bec93a8d1ea5f70c8418f90030326101c15d92751a45479e3a1835726aa36aa6d3c74306ae367c6d094730a821c5c6d34d6b8f661bec6b58d7918b64bec6424d6b8f660c84306947f18a235f463c8d83277a400c0b18875198a445c2cb8c3923ce1ea43d88d851ad611843fa861d109151fe1ab835506960d647a888fd8f6613dca3288fc9a0f025c683547380ca4d52637cc6f06aa0d642ed81d3125d31be69587b3188a34aca398d4128fe13ac9df957511de236c04b8323064a01940138047008a00fc637927518f151fe3d9809706460c940328027008e5192a39c32119814986191832524c150460bd9396a8170c8c192803924c14f462d68150961b2c341dd8b02a76b00e4094939a86830d041cb53b194ee299c1d78a86a72f169c0ef532981de0dfc07a52c182aa4b0298dd5a7093d4c262528e28a5f7129c0db52d990de50c2946c06513a20a0c144928ca593227c0f652c1a1f2561c006931a9a5f033c1cf8d2ea51b4cbc05e528585621b1290bc4af00ca011c04b9598a42b)) (q (ReplayFast.packedGroup 6 0x19147a5513da27a0c42a35c689170d519634f86850d222e127a0cf411ddd514e89f83a5019e16c499353d386b60d34148536583462ea2952c04d233300bcab3420989de0824aa951958a6e56525e6c517095256325dcc6b3258d2ede46d93d2976b15145d0c4f302c64d925ccd32127792e5eaae886f2779278e0c189e281a7468c660817701a64a925a5c155128221bca4a4b47887616424f1c12518664ff43149143040a0fdc1bd89db884a11ba26ac4d5097247ea4eac7e31561269ead286bc8a6b14d499d49a1992e0574a5143cda32a51221e2c3c5079a0f541e78bd4879b0f145d083d3172d0f161e483cd078a2e623ddc7910f6a514c8cc47b986fa54ea38fc7b90e3e1eea4cdc31f06fa0d9a4cac3d1077e2f324c9c99313c627542f189949327264c4ed85df1335267e4cf82fd05ea26824cfc99f05ee269a5a2cb45176a2d1c2f18bb8968b2edc5a285dd16952ede2ef85e1176d2f4e1d883cb07862f4aa28d55b274a4bf2929d45124a532f61508cbc80bb505c02e5439808a53aa53dc5372ba1216630688588823274453d437388220dca92cc17324b14c5e30c9316a223196c888534b819e4d2aa09c4192a89035e2d780d6a82306fca9e53fd8306574a677c02919dd36460908d90a64f0264993488f8126223a9bcc04526f14d462669350a7c31e742695211897248429efc4a901054f46435804d04fe12a484253cb935650329b2d36529da21bc9f053a989564efa9d3c1b1125d4e3e25781250a764a8a9c5c5ad038e469a9b1c047024a4d5629d9242a6830494a3c53178b424ff297ac0cf02e616b40ca814aa53712dc4df527d89de01349d4948ca4e713cc04890fb110a002497e42e1817e0b84534526b896652c221ac7fd08aa10d2929d14720a5480e23595d6a2d30a742ec420991de0824476513b805a09dc03a490d890624342e15111842e329633a8ca4a10318340b194a6a02705fc9364fc7805e21ac46e92732891375e015913a9b4f474405f93ca9b3f0b0436b4d85a29a0b8a6b8c6f1229a47ba6b5c55f1ed535a622390569a8313546a04d5d89ea4d8a3f3c4a92405034e03380d3093a04343f34d5b8f561ec482b4d53855256726a5c4311001351615082a920592fce211842f041520364098819101a2fca5dec03324fa12125ddc64f0caa3a2a5d3cbbb174e1a2c5de4d41897253f212dc07504b64bb2698c0690c8134be2d381770ba1000639281632682243c0008d2590f24eea68fc5b11a5d34368a18183186630c4ae94d098a6618ac32f865924121492683c01300364a6a66bcc3d2809082644890fb041105e60bc8e708317062c89a4cd5a2ae004c99e4cd1838e17da661c517024a4a8a60bc5a90b5613343fa93eb0dae1bc43e4937097eb18746eb4bf18fa24faa45dc15d23d5225e01580a482d30cac0b4889711752c0e0ca85450bf2177c7e34ae995d20a94150901295d34204155900887732ba41dc8b0315f60ec457e4b0387860edc5814bef97e22fd45f78819182d32f6155903a97eb205c4178bf497e320ac414881317e132e6022833704a9329635a8646994315e4a1c4c9ba24610bc05e45ed8bda134a64cc4e30f9e4faa64bc15d013d31de0ad82a5014931ae02093de80bb05ec2d384e50c5246742ea959b00b928d6026955085f328d417c8a2e989f1324263842708421e9a625c71102413106032849e9867060c09283149857138489b49df86ae0d2c14c8ca0824304846358d3293230c7c192918688c713bc4e343218072444218ac53701e104866a583150242118c01983211866129462589df0142513c439851711ba35746278c9b185626449da8c40989f0c8c18f8c4e93bf0c8c18f829d13be369a625cd4b02420c84191831f1896313e15b89de989704840148d4b094a118c6258c330066369c050870510e621c446e88ef2aea3574692938f1a3d312e6a58121064230cc2318c4b1ad634246a084e325421c146a94c4b9a82129423184e30066028443988dd1aba1c1468492a11aa530ce014818118650c866358d4b0242118c324832102a64ba43a187350cda31a4a32432198d6352c09087430e6a0c8415b866c864300a46a58121186631ac190846b0c92118c01487430e6a19b4634946525d218dc0ad8167197a325c6a043218052352c0908c330c9231ac231803306420c7c6258c6928ca120c97483b9189e1c14aef8d7511d23292625cc6b0e861cd43364c3386420c7c22f82bb0809118e639802902fe4b92090c71b0642352c0908c3300520c7c62584a7005e32646508c770e2e35a42318caa99330d5c1a5829888c7192424188e310f2028414e8c991ab61f4423184069867330c01784a70052049465c871b1a1a31dc6198d5c998b1f6cadc4cc38e36312a65cc31f064a00fca7f4c3391c621e461980a099630c7c192803f2a3d32ae191831f008a094a654c4e7226d3286191831f00820b041264c3b857e30ea64cc2a51a55048601c8120992f05c49cb49118d66138c9f24121995200a418f8325024203b49cd81530a2e325c23c84a51221321653b8a6707762ac2635cd4b008e32646558ca1190a0874622804d09de12ac62f827d10ce43ec05b82cf19624adc6358d6a996332849488c9699431c6c6954c859a120d5c1a58c8519420adc14c4a3d8d0a1a7c51e4caba4d600a2650c323063e) (q (ReplayFast.packedGroup 6 0x2e3627386d2858f1ee41008a2b058e2e2e0a980e5014d0b1e04e82c706fe4d9c04e87b9040211cc420823b0b022dba163c6bf058d1ee60a98b87084a051c092954b0f7228ae5158b7996f2055c0ad8e6c96f3395c0b08f3e94573a447ab81551f551ee60a38b87084a04945c285d10f7203045154ab5956a414c0b2815f1e912a8655085bb0b7a302a550cc090b7e3052515c1532a96039c2e9837f044228ac0728a21226a506405385e326ce2ad43278aa115592ad68298fe502ae3e2a550ca79144a2ae41e081e11e810886110936713811ee604e812508e620f43dc4a2ba096416c0b2815f1e851ee60a9837f2a76025407280a726ce1ee411a8ab49443054c550950a8bef2de42df8b828bc7131c2fb45e18bc6178451585dd14412e268f890509557415c8288605209917862ef85e115552e1e1bf809d16592e1604e837f08462cb6092846c965702f417141f783ee10940e94269884609a4a154aa983ee2aa2592c069245d1a2640e868896331154a154b1582c2056c7a14b119ada059c6bd4b0f94a60ef453b4ae18d8628421cac4c907290efe4fd89ff077e2842553caa714fe0ef452c4aa787aa0f0452449379e8a4132043c937010d178e5598aa70bc6288a4bec77b0efa210a344cb3910522caa343c2b120bd0cf65878b190b722c4204ec14701ce0dfc18f833d013a1dec21d85850b06038422b846b226620f42e980d9037649b44be86871cb62f4459246878d0e2b5c344826d16291a1e350868704da2b824becf47130a1a844be4b0596322c141df8aee962f491c33d4ae395c61a7c3428ae095c72b8c3448b34960f1b6461493d695531094581468d8bf22b1c828468b8d1a1a2c3518ae08d1b2b5c3468b14947b2c143458b068b973dbc24589c5098e172a2e8c77d084e50aa04eca3d067a2aa418685d1048e518c04e4a3d813a2aa451e8ac988461dfc135942a95771a2455d409d828e29f4564809d14ad2c0e59281ce813b04a404e468f962e2b8c3478b34813b051c19e85d101c22adc06c824b24da039c04e8b03138a2cb2581cb03165b283c1de8e05209612a454d4b038916131c0a78a0f077a3a447ab815d209d02760708a0f09460dfc19e85d101c22adc06c926d02260ef47488e05013a25bca83804b00e621a446d8483095e412a564caa90ba20cf411a824712da2ad65648b6e9553174419e8241156e0cf412082310ba22aa44b6869d168a2a5a554c33d04822ad42e8c1250ba20c1c0a38305067a0a0c06c80e127e62cb42c0856f1606266c592877d039e2aa2581c425084e2aa63488a0f14ae2abc5548a2714fa07841de8b02965b1a443498a9a8fbf1bd426692c5238d17463ef85d10c920cf4596823515932b245a2c49704c12cb619e8045067a19241288215024a2cb4a48835f2b752cb6324831f22661dfc56447df965a1f7a597cb2f15aa2b941df8ad0965f17e48f88b4507aa0ef45b44b2d8d361a5c51f47df95361a6451b468195ae1a6458b467f8d024fb22e8c649067a005401180e10cfe094415b8ac90efe038426884cf09960cf4073837f063e0cec0928f470ba2175c41f94910fbe0d6c39e95ad0cf50cf60738c31067a132c07084cf0bae04947a389568d07038433f81251e8d19fe4c4869912f90cf61bf833d0e5a03846189521179e051c18f8be5285644cc2138b9b174e514c33f868317c22cbc60c8c1b183a0ef440590568d072cb455b467f972a415c5c286830cfd2e1655d86991716202c5c64681970a1a0434d869717112e165c2868b0d1e2e1a5c2cb850d4630625d3c37f2a422f3c14b90eb01022a6654c8ba70d0e1a7460c4ba798021a145ff4a998cfa1a4c54c4b9b86fe54845e79465060e0a5c0408b9b21d62e9c33e8697177d43ae1bf829700f643aaa32c37f2a422f3c564945396de125c875c64304c12f961bf80d901ca54845e7825d04da2b225cacb95077e0f5456a869916112e565ca83bd15ca1a6459c4b9597ca1a0c5b44b2d8d1a28ea592cb95029109b6133826c828f0dfc21081472a4a0cf2564d46521d651ac60c426d84da09820a3c4210e8e0dfc0708ac9074a44fc49e814701ca491a550c5bf0b7a2a82590c61d10852b3e2528c4695931084a29921d227d2b1e5638ac91642178c5964ac98bc2177c5924ac795922b1c2ee8aceaa4f018c16a80c2aa4b1cbc1d2551faa1628242dc8a04aa17284455285bb1561541e62e8bce84c30394abb425d84c20972a7fc02f09e64c9404f94a190e621ac43790fb294148e602f812f247153f6aa4848aa593065c4a092c89a4b349448754eb8d76134aa29c4c728a5532625494c8a64300cc9908c96a9bf0134a76543f812243ec44280b50b2650fa969c03325a64bf296ac02f25aa466a8e6d3bd02c64732a43c19f1ab91ee611d87b88963283c2588a0b0e961e0a12ec25d004d12c650784b10d3e27e2258ca0f096254cc4fe44b186fa1db4120869d0d0a280c50682630c760a5c258866c8f3b1e743ff547f89c616843e787230baa145c0a9958c9a0f455c2578d0700d2190492e547982ba3b72a39c097222518be31787cf0ba5218630985a10aa6247c8b288611373019c4dc4dff805a01c213cc279201a09fc6ff427984f209f470c4f4b8332289231fc63f04351d063a0873d0b652d5e397873d0cdd2d365a686e916ad191610d87410e7a) (ReplayFast.packedGroup 6 0x3ae4750815905461eac57947dfa8fa056473286571ca91ede6488c710cae31ea3bcc0e500820fcc1fa80a70ea2147424780d906821d841f083f706fe0c7c16382010c3618c43bc87b703ee580c7fc47b7aa961edc7328e5d1cd21eac4c447b782b22ccc56581991d9a1eac76847799cf631b473f87ef0f5607dc7298b53166604dc5f147518a3a0394247804101b20d043ef83f307ea0f841bf831f0ef2029c75881251cee1edc0538c870ea21fbeaa58aa9067a167a3a8c0a7190e123c7588e610ea207dc554833d265d1d463a8947b0c363d2c76247b79d7604a46e184a7152d1de628e80e5091e010419b83410fbe1d841f983f5014e3b1c75886571d111d4651281e1141519368a482a31d0100de01b80a688fb4bc47da43418a3a1f7c3b0804107e60fd41f083f7086e044c1a085fd040211f4325856b01ca036419b848f0ea21934aa58f6b15511d465088a0b28fa1d44361803120391d465088a0b28fa027c361887523963f4a326c163027e0abcaf3464b94b227ec2df8a4e88fb11f428e804107e6192c5d3434188fa147402083f3174e01041fa83f70d06193423e851d0fbe1d8402083f507c20fdc1d68341216e039424743418ea20d0450547518d862e6a1a0caad156e2a8c53c83411571193623e851d00820fd41f083f7075a51eca3e89890c9a1b0c55b8aa314f20d0640f87490f2201f44a2893f126a23141a094708c9b1f7c3b0907088fb01041fb83f50a3a160c34185710fbe1d841f983e101ca0cdc247864b149a294452a8a591492293c52987790a0a1d4418c879108fa52b480c90b711ee1934431464b8fbe1d8483882af0c9514762c2804107ea0fdc2c086830a3917de34795268a3b1474072856f0b02192c020837f01b20fcc1fa80a7089e1f7c3b083e107ee0eb418f85f70ba250ac2ee8da3055e321a2fbc0a70d1e1fbc2fb8e968d1f1a5c554464b80820cdc3ef8ffe8a3b01041d683f707c20fcc2c0856f07ea1a0c28e85d10bba28ac3ef876101ca029c19b8a288bbb294452c8a4914a6203c5138a5b127e1774347451d80820fdc1fa85810d0628ac2b787df0ec20fcc1f083ad06fe0d6c09280e508ea029c4048a99145229545288a591492293c51387790a0a1d4418c8791128a1edc468864b0a392a6619b80408fdf294452c8a4914ae27ec5278a53142e1e4440f93f7228a1fba53ec93511a208848bb829516b528ae2c087df00820fd41fb8683208117de1579070858f2a8416345b9945617dc2de85b915b128ae5bf8b830b762b92407c81f101e2f0a514cd451d8e0a8c74445f78bee2b72513ca591492295c3a49546933f01041f983f70efe2b24a15826d133e0402510c4d1004d26265528ab908fa2a724c2c041066e09b4a15844f22911f7e09487de92ef354c8a4484184ba50ac22782928fbf0104340820106fe0c7c2c083370b06189c5b787b9089e43bc54c47b9a7a611d2340c04107ea0fdc07385d284370cdc10d826087831a041e04763a30218e23b0c04107e60fdc36a469786c62f42346d1bd1f9d0cf6031833c8d1736ec13e8e828d072884a8f46818d021a0c09b8a09103e2842341ca7f103e29da340ca23103e28a21e0ca0f14fa04dc513433d86b60d8c19e43999fc63b140aa8f88867b025c1329122858f2ccc58d85b9164d051e265825c813b105c1cc4081aa86251203ec3c12a8d01061bf809d00820d6c5964041813a051c073837f0ba22e145c38425058e1ee402080e100fa10ec2b88841107a1614094868d0ba60a6419e936701021a84597433d85321a2c178c69513f101f616380d901c2027403e833c81032b5c5828af515de0bc481d407d86fe0a4c89c807d00f6020412082310d021a0c34b8989004d1a0e4b680268d032614013433d81c203641638b8706be2e14073837f067a1db43b08bce867b2dbc34085d1013a1604421833c8d03039c5c28b8706be0b1c06c80e10ed20dfca9d809d0ec21f7c5b78ae30ba20c7c3b181250d0211cc10b87cf168a1a0c4b647df825244e23b1c0e7170a2e1c1af82c701b20104070876906fe54ec04e876101ca174418f8ae312ee1a048e195cc8ec3174418f824115c618ec3404757940a1d34507474ba0764814829469b8e9a1d4c59c468fa2a21dd2020d12b008108861bb947080830884070837f2a764b9c3f1883d058e0102340c7df0cf501061bf953b01c201040539367141e1a445054221813a088419ec12508e508861bf80e7170e038411082c7084a174404e812922721a043b195210b0a160c2b892e70bf22b1c19e868b0ec2126a345cadf0d422c4a19ed06f0d260cf2340c0e70d16192434d86810b0215bc5158ac70d1e2c745668b3916461d5c598468f8e961a6456c8ac515ca2cc456d468b86fe039c1108ab506764b9c5df868b0ec21a6c340468b8d161a3a5dfc58110852cc62dc9492956b039c1bf8bcf0d362c6c5998adf0d0209e42c08ab48d372cc434d92ca96632cc43518ade974f293452b869714a92e6e55c8abf0d2e2a723dcc0e10f712e5630185ff1f752e2e7e7860721551a063408b128c5b18b45054ab58b7228ae5948b270d322b723dcc147170e1094aa542c7970e10940a381530f720b1c0a4856b003a160424e42c78f7208040a982c7099244d451542c786fe02743dc820108e620fc51582c717164d9c5c686271569)))) (q (q (ReplayFast.packedGroup 6 0x2514040c935026d01ee21385ef1006347c0fb4037828e00dc040807b0b7e20e40208461101208042bb833d07e60f841d6821b0d8209e414880af0ec22d92057c3970e92304405793f9181a231c564894d12e62f1a1cbc7bb0832304434f8b80852305640ae8e6f01563f0213cc2fd05ea2e045b28b5f1592553c3728b7a84372d6434f8bb0828f010423082a3048204a414a40af88321b949fc895327e101ee020845308c215dc15183f706fe02bc4e9814716fe090407280d904ba50ac148873900f6086a0a3c041075a0fdc2bb8809010202bc1f08bdf1072304c3a88931067a04dc60740af80820cf41f083f7015e2f9c0a3869f16d1051e02083f707c202bc4da846105460dfc12080e501b2097413c40af907201042298461067a0fdc0578c23028e50ac3bf8685184109e60948290828f0d8c02083f713de0fcc5e2837f01ca0364136825d0d8630845c986f717961b9c17e9046815f020401b88390082114c404820105460fcc1fa83ad08321e4c13c8931072e1fb44a688c727f205640ae8415073250ac297825f01ca036437b8147015e39f21ccc76d0e7231b419b83988a5f0cf42c08b70882b0104229846106fe0c7c877899e872f0cf402083f70dd21b941cb822117922b2460f439780820fdc1bf8abd063e2b248778b6084f323148a88774826f0ddc2c087830e9a1d243518bfa81030c7c1bf804107ea0fcc19e845301022bc434f827915a1020609b831f06fe01041d683f707c20fd419e85771012114c41c80810a5e2ce459e8397126210545728279a1de160413c43978f2610644629151072e1fb457c86e515922cda297c7910d821ed434d8749163904de18f837f00820eb41f083f5067a114c0408945127e24d4462813704e210543c8869f072e1edc57b4415808220242bb833d07ea0fdc59c8221163d04de49f9151063e0dfc02083f707c20fd419e880908a620e4040813715ca2cf487784190f261fb43728b36826f24fc462831f06fe01041d683e107ea0cf42298839010204dc49f9151063e0dfc02083e107ea0cf4404845310720204877858104f22cd459d84190dca4fc213cc69d0a5d0206584869f15aa43bc2c08a3c806f0cf402083f507c200dc04095cb010200dc13c8839008211841fa83f70ef2231c4a687df1592189c20a8ae715ca25cc56947df810200dc19e804107ea2b8a3dbcac915c51de6040803704f220e4020846107ea0eb43138137082b0bf48204137a8262b9a040c279008211841f983f5026e1de40404397882a0e5a3bcc2fd0d82039419b8627213255343254081826e010419e83e107ee020434f8be6810304dc41c8809010223148a88775067a01041fb88390d3e308a3bac04107ee0eb420c8793013a4fe43ba87ed026a176c0fb8b4d15921b945aa4081810204dc0208809067a0fdc49882210b021a846034081826e01042bb833d07ee020434f8c0e8ea31e4c4629151013a4fe43ba875116a1020609b8577067a01041f080810ec31a7c5ee4081826e09e441c88090aee0cf402083ad0f22020460886c10e3e24fc4629151013a4fe43ba8751169d02060208809075a0ddc3a480812a8d04de01b8839101215dc19e804107c20fdc1d6813716fa2e045b28b7f08321d24a2c86e50dd22dec5648b5e806f09e4020846105460fcc1fa837f0482039406c8627006e0a440a380af0c9504de020833d07c20fdc1d68136806f00dc3254751826a176c0fb4137907220242c0861d0ec21d4409a813703ee2d0434e8b3e8ec32d8c34e8b668ea31d445c8869d16ed1d469fc87931196251c9fb8b8f0d3a2dd213cc62704f11a36a7e866c84f3010419b80d901ca11841f9837f04f204a4148895d04b909e6020833708c20fcc094827914590cf62c1833c8c973a5c2fbd04105423ffa19ec04101ce0fd41fb868306790e6605589c10cdd0cf6020877b01b20fd407283e106fe0cf41cc45df8a0e370a2e9c68d1d610e661cc804107ee0fcc15180e701b20cdc2b8812507ea174c072858506fe177c26584c70bea41bc2f085d10bee097418645df87ee1db43bd83f3063e2c1c24584768a93109c40143998a920c7c02083f707e60a8c3b6877b01ce036419b8571024a0fd42e980e50b0a0dfc21186c3012a02642659155130e47641cc8b070916264c5ab88371005152602080e70ae2192c3a883f507ee27dc5028a11140e282407f85df0ea615223a8c04107ee0fd407386828d87108c13482648c9701041f083f501b203943bd837f067b1094a15833d155117de213883708e9147615490408547039c1514341903e294a151c7510a3a03942478041066e03641a0876107e60fd41f083f706fe0c7c05382a30bee1edc3f787790c962624a3e86c302b239923bcce5d1d6a0564570864a8bef01041fa875107ee282c55185bf15710a8e3bc82a301ca01041f983f5014e1d4428e848f066e0d043b083f71ce617dc73a81291b6e129c5898bf90b7e300a3bcc04107ea1d441fb87de8547039402083f307ea029c3a8851d091e0cdc1a0876107ee1de415185f70fbf080434145f79cf639cc32b8e6a854701041fa875107ee1a0c318837f00820fdc1f083f507e61d8428e8341066e03942478751014e1de43db86830bfa0c7c06c87ef02260a8c227942b0bee186c5dd8e5d1c923acc0ac92c885471f7c7428e5d1d6a) (ReplayFast.packedGroup 6 0x24fe3bf826b06cd24d6378826b0de924c601882ab01412486a8985ea84cf0d9c0dd914104ce093245cc1772ae5149e26b88b88a4b1f3c27182b70c561b64614866125a2149c292474ba07a0b44830464d8c9a25dc74d42a78e96494c1538e8e8c9b25dc326490d807648e227ec4c709f923de35984e328964824a394861a962218244cc625113123cea6c80d1230d23463e88337057e5382467c25f0a5d232e01994bc919316942eb48c78a66582a3ecc4b70cea53ba3e3ccd30fb2149c3e3449b8f021dfc24d48c5a152226a432c07f20a5218e477829d1a99217633a918e90830d441a681d690770e241c5858e8d8f1b1c36584d28a434e6c90484e30a424abc2eb4837a6de2ee240fc37b0706094a40dc2bf1971203e25387ef805e4dfa3f6c4ab26391f7e27395028f771e5c8d247b9853a4a0a3dbc6d90dae1ea4324890c8f3b182482a479380661f6c4c586d3053a4b5a393c7270a951e0e88892bd0e891de6471886d11b243ec9bb4775a35613149ed85c28ee70af4aa647638b2a177a3b0c5ff0b2a52623abd11711e655d23a8c1bb06211d360bb85a723464d2c0eb47498bd60b3c3f486f48dd3033c0b9803f176d1b9e28884a0896b0aa425a8fb48dcb491c32044b5896a1c1c7db44b58dca19241508f9b0cc63eb438d8faf09b233941528fab19c60a74359898b0db23ec43e294d9096a4ba402283370dcd12d62548de70aa212d2373c0d102a6057407a8f3f0a164702372c2a5053a3eac36a87d11f721b9438e8fae8dcb564436a87d11f721c2c7db46178c2e51fa361c4a7009a3f1c43f94668d83326c0e946a3805e496ca24469d869a0baa34dc0690cf2127a347c649252d1a26026944910f64422342c555039d1a0635995ae8cdf0abc8cd463f8f6249ea2efc091244917764fc83011401174608a885d2a65172e1c391788b7f109c8f7452f885e349a28fc755078e0ca208bc5ab0be5043e41a83f708dd0426087810881fb03f408b44b98f3a279436c448b81de03cc19b819288a713bc2768e4e87eb07dc699439783ee0e5a1ccd0fb146907de1cc81f701cd0e6669084b307ea531c0fb835706aa0d2c1ac84ff21fe0e6426d8cfb1b423234254816325d21a4454d4419aaba21ba1fac029188907de0fb956507e9105e1cc8b6e882b076410243f5805234ac622920118e50fce35484f510750f06026938287331cd41a594bb22f10e5e1488d3283ef07dc695807f196231ca014c02906ee34ac6588c73072e01fc07343978522312c6bb4029805234e41bbc4bd09fe132ca054349836243ca1a0c5950bfe49ea190c61d10350a46190802905210cf60aa819713ed0c866a08146863315e42b9884c854712e42814291895a34e213cc35706960a646a1426d9242466a12cc603010908862598c4084370c7c192832083ef00a469c4147989634e2073c1211a7103961679466814f29bc1d78a7e80fb013427780a11bae528495b407b809a5182020c60b0c1e3f3201bc1f7006e0cf4151804107e60fd41f083f706fe0c7c09280e501ce036419b80a700fa118422781470d06086c3f7942b00f61a3c73083c11d95086e3be8cf51b52362c3088aaf1562202c559407b863e0dfc02083f707c20fd419e803703ee049407280d901ce1a0c19b87ef00f635cc7d8407b87ea0f841fb83ad00f6255c4204147895a55ec23b407d80820fcc1fa812906fe049407280a7066e036407381f7006e0cf41f083f7075a0c7c341821b0fde192c52789fb14b2292452b81470e9a177c03e894511a229f428f856f0952293210dc7810efa358c6438d1b054217720a3ca590682295a03dc07b028d07de01b8680828f1a0c50289f914221d5c50789ff2a8e233c11041379f7e2e547de40ffa07a0aa474940af806627b4242407b80f61a24594407b9052208c59c403782520dfc03d831f00820a8c1208201006e1ee422790ef0ad6160424d40818b5a3fe203dc58100820cdc0728037040215dc19e82a30eda0dfc07f807b08ea109421380810c7602bc337856b0b9502be151837f006e080402083f707e61db419e8577066e03fc03d8475010210941ad80d901ca0c7c057863f0db22c1c24c8a2081ff1dfc5b8407b80820f841fa80d905de113c2b5807b1552025c07f942a80f7039403d8037040215dc02083f307ea04dc4e0848b0b96132c3be808109be261209bc041066e0a8c3b683f307ee11dc70980af80820fcc1fb8c2907ea0a8c1008577066e02bc01b84cb09b21d8c2e880ff84da0202057c395138a262c23b409d9016290a040c33d16e101ee02083f307ea27ec19e804107e60fdc03d8b5d17821a8c2c08baa80f701ec19e804107e6295a03dc04107e60f84524808100820fcc516879106321dcc3a985bf00820fcc1d6837700f6105c04e88c91196251c03e880b0d4602bc2e8856b04b20d2407f8581174502be02083f30b022eb203dc57700820fcc1fb83ad00f602bc52d407b806e01041f9807b142d02be3c8880b015e4fda040c037040215dc19e804107e60f841fb83ad06fe2d645d88b9d06ee1e440a38bb3101604dc040809d27f22d0c0ac815d084a39fc88084748103020446441478aee01041f083f3173a0c6419e8bb10ee600dc1d685d10ad601ec12c8baf1686105c04e80ff10c904de2bb804107c20fcc5ce833d17621d241fb807d015f)) (q (ReplayFast.packedGroup 6 0x14dc3e78b4698e30afc5f38025197131b629e833501e531a60d8868e9897033c0b592cc966f281c59b4c43888e183c0f74c378c023b0a618cc9727763cfa611d17d2311308615f833723e5266e568917d1335307e1508ffc94db29b43994c1d8b66191428980268e8302ac93747338e8216cc399866c983711244ee91ff27d5306606880cf0b6520ce3ca88330fc10c064ad830112c9266604c8998982f20cc9f44c139b0a1bca578cb8d15771e5c57887e0955302649a284d288871a7c55d4261a09a2ce42218fba81bf085c022809715525734129826101b6037c5b44c11805e4d7a607c04501e646fc5b44a3394761a4451f4a31948228c41dd8a32941328247044c0d8caa2f8a504c27f04fa402a345c27f0d15264ea398a091325302e95c94d897c700bc9ba84829337266c12a4bb1824a2ec232ec099019e0a4402482b3066e2f8cae6865d280130260ae8dd8980f138c3598c991ae251ca601c6b7231530063248cb897ff1c6c81d4bfb824a339a5fcc71b1c312f9e19b818128892f961ce87a697930acc5e44be39a3e14e46634be182c605848534bdf9e3e057444e4bdd854a412a5e8c2a5209d2f3e0a9940c930f261c3a24bcb89c64b8a5e4d4e5031e0cdcb064bc78fb6063c15f83370816103421083aa978b0afcaea4bc38d661bc25e0c61d15b2162c3c4932e977f0afca574bb9a3f215cc9474bb38a721fe408b411f8d66512c08f4b5189c62d425d8c53b28392ebe3e2840c975b165c9be4bab808a51725b1c6b716c52e9e35a918e913b41449d98ede83530b4c44e81a897474ecc78d4b93853a0aac5c94b9da6c63d325cac63527312e4e3598c992b5e415a5c8d221186e34246ea4b8f802e4d825c3c2bb28492e161558f0696471acc5914b8382ce55525c0d5750bfe23b41d190fb05ea02da5bfc705208d2df632a83d896f71c44acf4b13962655d25bbd19514f729ec45e932a844b05b41124b75807e4d225b4d47527012d9e4a6858c96cb539c96e4b638b56134a5b0c2bf29392d7e3be80cf2be6250c4bd8cc70a1653da5aec433270d2d6e3e4945696b316b49d74b55805e0f625a9c36506be073c8cb4b518d664a525a7c7cf12fa18aa59ccb392092111481d4b4d86ca0d7c0e7946c968b184430390e48a6b1f5429a4b438252033c0ba8e5896832d042639502968305cc067936114212cfe067934b264d2cf6a26918296771e5c59b4b39888235a259bd44b221a134a1bfcac723b60dfca9d4b3581264e42599c4a525252cc615d87c527d52cbe3cb85b2965b0aa47d44b2990b23fa2593d3cf26c12c8e16286d6963f396c8e94b1da84211fa58dd3a52ae92c5e0948ac6962725044764b0d8f5e182c8e794829127224c9224b0b8b2a17fc2e142b98a2653620c8c2b903212c2601683cc960f20d49f44119a65e04622ddc5bb09012c162d093c895ef0a7457b4af984fa203a57bcc9920912bd69ce957495e7059c9064af18e6616ca577c53b24b1265e3de92988edf094412782170ede1d12347c16b2a9517663e784e323ee0a744cb85d9099a1a3a574c1a309e6057497b4ae7896a51a2572c50f0a22444c58b4ae18ed64772242c02f09090f4e27192e319d90f3e1e983cf14b10df61be8241179d10c6218962092534a2c80a842c900747bc9f0880288270dc4209892891d7012c97b441f91d6055420f48eb91d63cfa515c4b31ed5147e1e3851e92ab00ac4aa889692ef03d42bd80ec8ba3058c51543798f0225da0f4c37903d2174256fc25f0de5217e1a9835f08dd147e3aa851f0f6b217c3da4adda40e413256dc3b120752b663bd8e0090631e543ae883095af00cc9994ad58ef61df44224ad3a07e0b447854ad186a25292566c4cd27a9043e213810e95970aeca8d499587962652564c03309050a0630982808c2b135c30a4ac7807e33a238fc75d0e3d2b160aa8d1c841f12ac1074abda04a57fa55ac4c7182d08b601a822c9553018c8ba4aa589924d4209fc5b5027d16662788598954704949a74aa1899a310a54cc1651975047e634811e952f068c79f48b188420dec1f0846e913b22744584a7f87ee446a53ec4232b4529e60b9817502ee11c4a9184211879296e2bf84fe8d0f1a1c82540ff81fe417a174c43305d11d2e3a58f0894ab04846bb4a4f869e44b228fc3690a3d29165748eab1d420a7c7424a438ebe19b2020c041215618447e74a3d824a03ca515c19f25ed0c161c183048eff1dfc1af83630efa3d9a344c27f0d1128a61548a27a1fa466a510c2b10f62029488c85c4942f1d943334a09812e281e2d594ea879b09f425483cc848b08d41228026940b2c341d783c7161527be30d957a93db06d4a0249d38fe61e9a4e0d305238924ee0228337057e060449d46ddaa2a1b72290c1250a6e060c290485389d6214a4dac7172091267e00985510939264e2d494d8931316aca6c4985930a28da4c3d18b25f1261634f8a9a92ef1dec2c34973a0ae0a948244953945a0bdc5224837906e137c24648f985b646e2467c389119d17362e6926e907b10dc18082f88a5f16b46684523870a108c2978367020a17ea209c0fb082622fa07ec50501fa23e4291430588460c1423a471f907a172a194c71f10be0ca24a6c63508750c1e1c1830708dd251e0fd91b4928b0e0c183846c91cb4bfc250411991ca030a01bc119006d) (q (ReplayFast.packedGroup 6 0x56f20d2c6df01ca06940d3871b04fa12ac0078d5303520a541e690888353003c0cd8f0c834f09f425584eb006249d432a92bf11c2238c46e87ef25d20f64003804f00a222ac42b886d11e20aac38b82290fda52341b681e9022a1a94444888b123a45ac339872106550696072800f0062354c35981a509de0134255827d2986317c9928ba9256e1c5c433886b02a6065414e82ab21f623c42319483059e17f40f086f30cf2069c1ee89b51fd2415c22f841a834f069c85a90db20a2137c56541a581ca003c0d2800f0e3641020d3c71b212d06960d286b328961afc09081a7033620dc79241a783363cb20d2d2bf00964744786400f9aa606a495681a901ca00c435f81211aa61acc177944b04f614a42ff85950f1609cc70384df001e0a7436b93eb15521ea46048340801f13bc01886b30d7e1b7c050886f0d261a8487d88c1133e43d40d281a7000e003c108821328ce177c16782d3270e22bc45687e912061ac439385e484e717fc27786b3289600c435f81212aea0e8c477829d10e2325c6ec8e0709be09ca294c5290d66512c35f81211c1a20dc70345298caa12949748c4702ba376470693b31bcd09ee0d4827b1aa6372a139caa90dad06a613d80e51aa61b7c255827d04e60a5429484ef009a4c949df8af5256e26d40d48cbd0b7a1f445204529806214a43c5871b231a3c5a294c27d0956354c14a8a370a5222742578a42913b33d496d8ba28a531c6c01886bf02423c6c6518eed277621cc46e9275106e3c5a139c4ab01ca09ec01886bf02421acca25827309d617fc57a878b2aea0e8c02688ef053a21c464b8f0909be442c5548eda84e709f425580e50062354c3598273009a512495b8867053a43ec23182cf0de619e4ade441b840e509c185427384fa039413d80310d7e0484139841b17be290c4cb8931192e22742578528932f1acca2586bf024221cc4358c5f009620dc30586bf02423cd4257849d093e19d44cb4bdf883609f452184df0d66512c01886bf02422f7c64b80a1053a442c5548c6897bf137c359944b04fa12ac35f812110e621d4438886b222e23bc62f84f9000e12fc5ef829d27d6442c3d48aa9187231a641b8ee497bf00c435990f50c92442c36982bb0f5230e493d81671139290e79384ab0c3e154ca118ee11baa065435787171e55106e359944b0d7e048420d860d1485106e359944b0d7e048420d8a439de220dc779441b84fa12ac01886b32776058c9c98873097e21ac93d8c5f0e2e1ea4003804b0836137c9f586d3053a4ce220dcf271e56154c30e87f524ce515ca2f8a43108509ce13e84ab01ca09ec01892750caa4afc47092e90fde001c455815302c6059c14e82290e2e0c9c7758bdf185a1f4478941a989de00c40d482a1074506a601884ef009a4ee4a4188ef11da23c443890fb10d6325c05a80b7289203ec20d82730351226e40e8aae84f7354c6eb827b0bfe13ac4e880e500621afc09086b30f161c6c2558d85074613e49df829d197a23bc478887110d6325c04f87ed02a6044c7d4903d1eaa011c9538c69019e137c55480ed07d6226a4cbc5510aae265a13dcd5304f6375e0cd92ac9bab05742cb888e84f709f425580e51aa6066c14a83cd09561c6c821903d04fa195497487ef02ba32f4a718f5481cb3a5c6d080e51aa612ac13e819b052a0f346d0827b005a1e2c0728dbb83361c6c7504da98c7228e213dc0e51aa636840cd829504f50f362578a3684f7066c38b827b0c1a39b49b9871b1d4d09ee13e871b1d4e412430e8a3881cb36846d480e5005a0f3472240e59c9209ec759804d0956445438b88671d7243ec07283dc9b533684359944b0d7e04846d484ab1b7620dc7254dbb84fa00b4359944b0d7e0484277804d28921c5c43390fb016e0b3c6dd88371da136ee1ee8e989b5336842558da12aea23c4435802d04fa368ea248e44906f455c2578013003620da4cfc4ef21f623043a494428a53137c359944b05762cc488593430cb2197c294899f0d1936866a98db89b0b2bd402591d08a3301342e8427b809a2bd210fc1a30bfe49f2008c4a708f200b402680910bfe55d493e88ef11e206940d388db10d6532c24194490a3209ec139821f00212bd662f84ab15e935ee3cf88428d831b0405e4b7d8e36129477d8b7d1e3535de450889f112243eca1e4d73894a0824aa9908d1e9935b625b849c9ad312dca7749a7894a35a476c89a71dbd35a6252815525d22fcc32a8ce89ac700cc7748f3f1666238c43c950d1f423bb43408eee8c6f129401984ef0caa18dc64c87cf22d12df601a8b7c9aa7017c94d4d45806a1e2a4d3c161134d350e25283d88f1712943c58b329a4f1924a534d1d8d66134c53686d30f7a307660e85b30a1e2c9231bc6371dc5346e0dc927e99eb195496d947925d133b60ae94a3281d33a638b8f028c6f0aac31b49b58e3626d24cbc49b0d3618d44f589971579188e16d8455061d09ae311826a97e72d4464c8649053a2b5a135c6b323721fd45e1826b17e60b8a116c27d0459231e3ed88c699cb1acc55a84d28eef057c3bb410b857e042a669c6d5279e4e52668c2dd038e32ee2d693871286556265bc609196d32c60928c709923057c72f4c878f7a1fcc4214c7b90f6520254bc19f152d16fe2df86f498e719245a848f796a2196c33088f6968f18a49fe8c33024a) (ReplayFast.packedGroup 6 0x66c3d4827304f60b4e2d9850b14da0b1625788d484f71acca2586bf02422aa46c6863b0de60b3c13d84ef18c109ee7928f2709561d5c58542738d7e048404a86b32896139c15e911318521e5c36b87650fc2339423d873309ce1acc15e86d70c9200b4253848311b243ec35f8121012a512c8898c290eca066c2c98d8d0c761bcc16781e308c63c320f1c4a70f522c7428b837e834b078c20940bb809a2ea45f181950175003e0d2800f1ff9084e6c69112841f291c52483af149507a638c906c83c312bc0f041a5801e06948c6905883c3137c359944b01322aa496386d3091a12240098767093e19d46c64031a1563f3401890ac834b003c74a81a51aa6003c70441a5834a003c93a88e310f2543481f41a5801e066ca618f0a8063165430185e8801f00c40078e8081cb00bc107400f8062354c6fc8031001e03940d286b328961c6c80486bf02420caa0d3c71b20110696007803101ca31e435981a50956138c3c98bff0e363d3477d815b022e1ee497441a589561afc09080971222274427186b30f2607a43248ac911c621e4a34829d0db2301c33a92a881cb138c35f81210d661a04a2581a5034e0a7464c93eb22161f543e18f7101ca19649a181e1241214b401080150d1a1454249914d13c1069e359944b0d7e04840cd919b10de21c487d88ef034e03941098463059e1bcc33a81e1002a4cf2109c4ab0d7e048478088531a123c0a0d3c1a50d7e04840cd8c791dfe3d3c2319481059e069c80d41a583361a042558c7909c61acc23d81a5053a4fac88587d50c9219b456492e90c76236437990fb059e118c76c815b1df9069635f812103361a042558c792336045c43988711db23bf446e88ef02b62b245f986491e0606944298f008423067c0b08cb683c3138c35991132556197c90440e58d021acc48885a1034a069c010865f0cb2546413d403181ca36846a980310946003c07284a5138a381a018c00f18f2039435f81211aa60784109827300620b4c48885a112ce381c10895b116a61f6c48880210b42138c35981a51316121c32f86590bae261c1f68fee842332f4162895c806331e410882df0fb613ac01884e30d7e0484359944b13161b4c14e80a1074621bc2fe86051c0e197c32c8b91241225040a985d485bf00c463c86bf02421acc65e80a110de0b7ca25832b9a1226d2169c71b1c3509ce27186bf02421acc169827312221684010801b0a6a184c2a991830be6517c3fc898685a7138c3c984eb197a0f8c2fe85d9136909ce96d8e1a84270784018800f18f2039435f81211aa61a0410982d32c3a09cc3408c79014221bc8c682df9ba23774a4f8e1e85a71acca2589110b4206940d380212a32381c32f865904f7261c3e18fee84e71acca2586bf024238a438b8d091c81084e34080310c6e2ccc6e48dcf11c621e47d041e1801e03942718d5313a251cc0cd85a50b46084c35f81210e36078470a4213801e354c0cd80e518f2138c10886b304261954974815b0f2640ea109c4e30d660a8442a86490f2607a2108c71b1bb5039625582730426084400780e50d66512c2758c79005a1afc090827d04f63424169885311e221ac6d142d39ca24d94734427b9c924d9472e4273801e274435f812109c651cc2d285a303c203946dd821381ca084c10880e5001e354c0cd868b24ea237447888530caa1c6c57b880e842312ac10880e5001e1afc090827d1c8a13bc026802d2892219c87d80b7059e069c74c421384fa19543518e4484230394007809712223a620d4d48b2335039600780e5095606a414e8c99136906a613e81a918e626d20f4c4e3164507869a191e081cb066c2558c7901ca1a0413e81e9009a078495b41e984fa2e140d487170c922d448f08f2a83c31c5c5c941a9a56a4ada0d3c91100421acca2584e3270e1bcc3fc86750a6a261a0d2c91100460084359944b09c61b4c3ea87c3194a261a05ac04d016a065414040e58d02138c31b89a716ee358a007cd53001e03946fc40bb8c9202ea072c00f1ffe003c0728e80827f13bc026802b094e2e02072c00f01ca04fc0d284eb095655d49df88ef10e222ec38d81a6834b1c6c0d486bf0242343c0d241a98e36403a0d3d009173a3e720d2c837201104fe072802b001e1afc090819b027e13ac2ff84ab2aea0e8c47788ed11e20a7443890fb10d622ec9bb86b328963bfc76c84df1552442a09fc00f01ca04fc0d286b328961afc09088370e2e40820d2c3dd059e1fd40cd86b328961afc09081a508c621f4438919b053a069a0d2c8371dfd04fe007900081cb00ac00784a7034a039427585ff2aea0e8c477829d10e2236c8f5848302ce19245ff94af1369039609f900101ca0a7435f81210d6626d43fa944b034f2ad419040e5822e32740728ce8827f129c01586bf024240040d3829d27e601942a9937309421bbc42d8c31027e21d443892e9222e23bc3248d27279e464a0d3d3f305be073403284a70e36513c28b855303961c5c250893f209204ac5e08b2a834b003c359802b1aa6066c77c804d041e118c16786f30cf2045c14e95bc822f013425392d50d2a4ada072c7f5178619d4253802b0d7e04848cd887311ba154c95c861d0906499c08b87450c922d6a007cd53001e382c00780e500621acc255827d034a0134a2492b710ce0a7487d8463059e1bcc33c864b1aa6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd060078099008a033c92380190d66512c1778397056e1cac888807b02d2054c255832b021b0ccc07080eb25fe0d9c4cc8c5d04621b546698313021a29fc38f883f0b150cae0078045047a4c1c079832b0a2e15cc3b083351716181cac68e76865708f4007804501e650e428b85730af214ac3a28335190e0cac42c958d1d890cd65338a5307a20edc55888d714ed08f65268a6507a20edc54e88d714e905a6067804505de0e5c15b81a701ea03b44bb8565093a007c03381bb04990066007872b03360064987816884334e1c213830a82d3373c6de8e1f1bd62b3c7104019801e0adc0cd807b0e5612ac828821901321acca2582ef072e4444067816902a608f4669801905a757ac62e407b85b64e1c213830e8033026402280cf248e12ac10c84eb0d66512c669864909f20064477811310e247ac755807b1c8d08f60a984eb032a13e447788ed10e243ec8f58a351c8d086630385ff1f89078e359944b039a0b6c5ae41cdab864bfc24e4169819e01148288135034e03d407685770afa25dc5018a9514ca2a6c30385ff0e9e0dbc0b441a7819e026419d83331b1a4d2c9b092ff18ba1b5208cc2dd01824e1c219800f24520adc47480970d66512c1778397034e1fe408c8c0b1899069e0228433056e074c93281ab047208c436a8b07061501b60368b28803313ac25584f9047a011406780ed181e054c28b876123d63ab2007c00f00320634a0c40199aa60064704800f0156069a0d6c0412165069e00c8ffd231a354c0d681a70032282482c84a91e16013460641ad80ca078c0d6800f0032069c69c89d11aa6282414a809509ce444c65481e3140e073410c85a9220a098423986790cea2dac3a284930669078e0f18341001d02de02684f3289221ec05b41e38fbe003a0d3c00f0156003c1778397012a139c15e93eb0f2e442c88981e305a6003c15e81e080330f3400780190d7e04841bf81a6879b1c6c00780191aa61afc090837f079a380a20dc49f0ac212821e6c00f0032479c00780190d7e04841bf83cd1369104e2b684a0879b003c00c86bf02420dfc5a88c990c920a7413e880f0e3640f21bfc09509ce444c48886b3057a4faca258c99255219d46b84019801e02ac00c42c58fae1b6a056c7a50749006600c80ad001e1afc09081e3034f1c6c7fb40ad815a00646a98df8815b46340078019058a02b438d900c815b02b40078019058a12ac04a84e7222600fc0d3841302fe0f34536837f28ad104ea0c87df1dd23e8c0a98b131e7d069e3ef81a716fa1c6c6b940ad801e025427391130d7e04840568340858b02542739113057a442c0f08a6c8033003c055801883c7139c359809509a6281c15e944b03c509ce02694508023087c008401984e60b1400c43358a7a072c1b38787066a04ac2c5838f17ea03c2162c6bf02420b1200cd18d00310fb64a1952b07490f36359809509ce444c35f8121289605b401f80cf024a4b7c9668d8d069e19d460940199aa609cc00c83cc87b30194620856709410f365fc871b1c2a351470d436d894a3852056c173015909ee0df87fd0bf1078e672827a803309cc0f180190aa62c944da83dd137a1aba00cd18d03c60064139800f1aa600fc1b6437f8f2e2aec2d98c190f92142c881436d812a139c88986b3052a29b45c68797183a01a4609849704fa26c21a0c4e7012a32a401f834083c746340f1434180ca02fc49786c10c8a49920f1c00f007e006413986bf0242078c162c219136909ee36b89cd18510866007809509ce1acc3fa8bc30cea2cdc3e48b8d0ebe2c820f1c065012a139c88986b314da347457841e1807e05ccaa640ad93a2019410c85b10b5a306401f92df224a190c98d4019801e00641b6827b001e025427391130d66512c35f81210032192413981e103c6054c6a98d8d0c760b1436680ac858b139c35982950db20a7457c8c1304fa2c9434d85670ac216e482d427b801e00641b6800f00ca025427391130d66512c35f812104333634a69945f0ac215bc56340198d7e04840f081e30d66003c5c68153012a139c88982730d7e048400c41e38d66512c007809509ce444c2d682730b261afc09082190dae30a432487650f52363431d86f3059e0b1413d81e315f21b0c78f829f1e310b1603294d328be15841bf42198d66512c007809509ce444c2d682730d7e04846a982c5043247fc36683410cea36341b6c76d0ed6476a1a0c095229a1bc46098803069e2c9434d85670ada2134236816d15c50866162800f0d66512c04a84e7222609cc35f8121171a08641a08d8c865701b40208fd6843319d4323821918250b16007809509ce444c13986bf02421acc19582c50d9a006600c83418f9226d200cd44b1b1a19d4323801901510b16007809509ce444c14e86b304e62e343248af9058a1c6c84442c589560b12195c143125d0b162d6864915f200b4162957511de229c13e822715e90b1638d908a84e7003c6a982730d7e048497280950d66512c27382bd222630a43cb86d70eca1f84672832b0e66025427391130d7e0484359944b057a30a43cb86d70eca1f8467285b30a160b12195c15309ce1b5c2c986bf02422aa40b68e070dae192401a832b1c6e350c6f8432b85be12943db42df8c1a443a139c00f25ca054c007809509ce444c35f81210d66512c15e8c290f2e1b5c3b287e119ca) (ReplayFast.packedGroup 6 0x491c01880eb01c20cec1998d8d25fe541c36a8cd302d2570c8b087450f7a10ec31c858a8063003c0fd81930132033c03d86b328960bbc1cb810306fe3554018423d847a04b6974847f1d763af49ac8e748063003c0fd8045056e0bbc1cb86b32896064c067807b0132040c1bf824d248e475400782b705de0e5c359944b03f6064c067807b0132040c1bf801902a600c4186872b008a093400f92470cc2148c8888d8d0d8e192428b8ca10ce604b425182db047b3abc8558f231f9a0004856412d801e1cac28b807b209a0adc24f836f047a1bbc19a82df108606b2018c099001e444417783970d66512c3308d8d008a0adc067807b06fe093400f86c70c92491c826872b05ba33440609387061606542cf81c10fd244cc1c28c0f0a2e00c425182db1d5e38948558fcd215a4ef488c812c85b74ba475d8ebd1cea30446e040318c9212742a282db05be3abc71290ab1f9a00c448c93bc85bf19245de8cdc85b718e41a0826725d206b2081c00f03f6064c04c8045019e491c0a9807b00324134359944b05de0e5c15b872b22221b546268cd302d20d9c0f181030946303ca1c852b0ae6145c3a283350f7a099cac681ac84cf3aec61b8ebc829736340a541fb80f6003c00c904d0d66512c1778397056e444413781fb04ce069c1998f45227e4bfc62e951d130225fc1d8898314fe20d422589350bc9099e0078045056e0bbc1cb86b3289609bc07689770d364c1a0fdc00f056e0bbc1cb86b3289609bc0228019209a4a8416f8c4d09963d1408c92ff0bf2491c01381cf0206078c5b481ab0af204e6118948e80331acca2582ef072e003c15b81390752198416d80450032036c075823904820384199821925fe541c892951d0f061ef43ca843b126a0d9c93b855703ea162a00cc00f02720adc311800f05b6011409c86b328960bbc1cb82b704de006423281f303f64bfc93b82d704cd006600782b705de0e5c359944b00320b6c1378045075204e408f831305120a0c0dd837f25fe197c88f951d01e619cc3de8557089212740888573032a192c82b827102a6191c19a46738a565362336d27705ad0b6e0078045075204e416d8239056e0bbc1cb86b32896090410c826f06664bfc01386610cda11ac2e589ce8cdb003c1d4813905b60adc1208312894b12ac2528e1e8cbf4bfc25195048c8b4c6424e46378046093216dc00f0d66512c1778397056e011421a82db270e1fec4794435808a0bbc1cb826f01da25dc34d911e875304e400c86b328960bbc1cb800f056e4a8436a84cb075218dc0228c4d086a09bc923864506cd10d616d81bf0869192e14181bb0c8b447c68d4637801e0adc09c86230c6e003c15b8c4d008a4a8426581390032066c359944b05de0e5c13792ff248e4de41b3911f24ee1acca25911f25fe054c08f82b70e5606540fa81f32a82078c189830f0942128c13882310dde526c28b85791096191419a86470c0a182c762958d2169191e47f86470bfe3e34765859b111d191e7c98ed11baa436a31bc00f056e313402280190daa0ea495084cb03361acca2582ef072e177c31d826f25fe18dc2fc9247004e2e24a3781e304622da42bc85730a561dbc3de864b161e18142ff86468cb3057c734464ba0ae18145568a390d322aba323cf8d02b63b2a322cbef20ad18ee16d93870fee241a31bc00f056e177c626804500324a84265819b0d66512c177839704de4bfc2fc8027248e51bc0f1823116d215e4a4745df808a3cf42ef455d8de2124c2fd41398032003c0cd807b227e064c72d86b328960bbc1cb82b7027209bc322863b001e0adc17783970d66512c03d826f008a457458192ff06c2157408181ab03c6122c11c824118ba449431b951c8c8b074431d426f808a007401280cd03760934199836705ae09ba31dc2ef072e255c2fc837f06660c4c1c294448273003c022819b00f600640c986b328960bbc1cb82b72542313436a93cf09964bfc09c9247004e17e41b381d103c6570c08181ab091608c431bc3130ae6499c53f4139819a04e22fcc045248e179203dc00f056e01ea2f2c36725fe155c98381108bbf0114a22940101ea14a62b289770939006600c93b30a5116f61bf83128b4b154c2fd4529801e006429480990d66512c1778397008a033c923816905a6003c17783970d66512c04c80190a52033c022924702d20dfc15b824d003e148a195c32b173e26545ea83b717b1148e06785ad05de0e5c189830d0a46524407995b70b4715cc48f45238b5a1fd48998523038649fa2bec099019e011492381a70a5b4c1c0764169819e0adc62681688a530b6c0e48cba82d32694669401982d20062244c4ab094a38b2243c80d15850f3612086d486ff0a2497f90ec86832f5c5d283d117f905a6359944b05de0e5c00782b72222033c0b5816905be0b6c0d9866116be4e1a16fcb270da90066007930f0031086616d8218821b0434275876109f223bc47a88db114a11fc0f78fce821b043416f81ee865710dc5e98b9e85bf228445288db139211fc85a410d9cf24ba47e840198682003c04c8045019e491c00c86b328960bbc1cb82b7222201ec0b48153021a003c15b807b008a1acca2582ef072e1cac888832b09464c1c07994390a561d14984836f066a0b7c3038df086df1acca2582ef072e18e42af87bd0fe612744b480672265)) (q (ReplayFast.packedGroup 6 0x2640a19247048a167c36a82e30f061e549c341a7801e00640a5811b024a069a0a5c3570295069e00c800f034e06f42b18b25024d06f60d3811b006207cc0b5913f00321acc0f181bd04d608bc118c93505c61bd2117c7f90b9a086605381fb875241320f1c031034e03740078019023607cc0fa816b227e1acca25911103c62b4409c81d927ea234c032822f0daa07ec4258219207e413419a8267054a083a10cc84b136907ee377836f0a1212820f1c00f008a1acca25911104a60e3c10a89c305c614ac9c3836f03c5069e00780190062046c0b580450d6603cca4480cd01a204e41a7838b034e0b8c0ec88cd270d069e0f981f5296a45fc89f86b32896006400791110de2069c9f481e383c6029c82641e3879a029e2a080a7076a0f1c53041a7909a1fcc94c411b801e011401886b3289600640c98099019e491c0a5811b125e069c98380f2834f064c06780450132491c88882e3270e250c5af8c3d0ece515a08dc00f003200c40c980cf008a0264923814b0d66512c98386b30062064c04c800f0032033c02292470296512c60781270235052e1a582991955049e4c6930d1941046e00780310326006406780450132491c08d82e3270e1acc609944b181e049c56881d70ff217bc3fa85f103c608bc24b858e824f003c0c9814100320b8c04c814322261acca25824f0da2049ca8883dd23c9049e1c781cd063226d482682610a81046e359944b001e00c40c980cf008a02649238c0f0286444c0a08019222201946378ca10b3e003c6078193019e0264a1c852b0e8a046c11783830daa1ef44da904d04c2292c53183b714e5046e359824f071e1b444e995108063354c01840d9a096056c0b38f768063046c359842f001e00c4199833b063e512c00c9111024e069c06880d90e8a080c0a58c4f0da5069e01886b3023610bc00c8127034e07ec092820283f70d74359944b04d2109a0d3c6b3001e0ccc19d81fb048a132c0d386d283f7003c199833b0d661b540d3c12502970814101883f1066148a093c019023645f4359842f001e00c419d944b2222052c067812682970c7c0a581279cb60bc4505411b801e00c4359944b024e046c6aa416983f6413208dc333063e4bfc02282311a6e08ec08d86d7099603349329276824f049c007803106660cec18f86b328960064888812502d2033406883670e8a2c9434d89350fe611bc2b3820c82d30064018831f001e0ccc09386b32896049497f804501de32840d3831f001e0ccc0b486b3289604940118215046a17e417186d5270e43c4087820c834f0114013896d0d2225ba0b4c6b32896003c0b480cd06ce4cc433c86f282d3025c0229247138617e2093c6b3003200c418f800f0666049c09ccad108fe0a62093c00f00620ccc18f86b3289600648888127019a033c1b38e5b0cf218b2093c33308da0c7c97f8045024e008c11a85f90daa069c58f83a71cb627fc50085dd15b5049e4cc80271cb6255a018c1690032003c359944b024e04e410c8ad103b600c4826804522221afc4c881252bfa279ca2280f103f6007401280d1194244fc12a830706821b443b387970e89086600780450961049e0228127050a0a3410c8367064a578210cc05f05b5049e0228d6504a6009410a80ed024e4c0209cc6b32896003c09c801912ea086209cc0451aca04e2294c459265a109e21393868a474cb437a44b1abde094a018c03102d30d341ad800f0032354c0b4442f886610bc37a4169808a0a649868253004a583429480ec8063003c35f81210d66512c022816904aa009410a803082d305a400786bf02421acc0228125288a03c400e8025019a094c18384b08897112c82b44b193520832183d44b060e11a44f5847fa1de2b7a225c44b0cb23b2a225c16702b63e321e6c84d075340ec1b9c71d20ad0dbe3b391588683281457f8afd16020dcc57d4169801e1afc09086b3289605a44a2821900be34dc16dc0cd0aae046c0d581108433003c0228019043a086472d8f47019e03b49239138843327f45058a010eb20da4196916b126619f45068679131a283c41584b082d31afc09086b32896003c022813984a6009410a852c806301142964019801e0adc0b48019043218ec1e6401982d2003c01886b328960bbc1cb82b704de049419992ff00320b6c12081390cda0c3216dc2ef072e1acca25800f06664bfc09282b704de011495084cb26f2491c118836724ee04e60f9831280330bbc1cb86b32896003c0b4833325fe00c409282b704de011400c904d2222069c0778ca103f604e462e86732a3a1ef43ca897920d904e617783970d66512c007833325fe0adc13780452542132c09c802683f73d946488eba82d300c400782b70c4605a20f1c6d50b9a47ca0b4c00f0062047c15b80190d66512c17783970e560114137843502d605a409280f303c609c414481bb06fe4bfca8e8ca10ce649dc3de8795032a07d440a8ec3219a42cc7c38e35095237520f1c04505de0e5c1268313061a007c23281f30cd905a6018800f0e560adc359944b023e10d40b5815305de0e5c13788e900323134a00824f04e20a0c0dd864b223e47cc28b8ca124ee07d40f9954103c60c3c25084a3059e1bbc42581031d5e389479190ad005602da081d04d066a563413340318d66512c1778397001e0adc888807b03f6064c04c80cf008a) (q (ReplayFast.packedGroup 6 0x1b2c2ef41198d66512c00c800f066e0afc18b840d0232116407541198032003c15f8337081a102c2108317086a09bc22d811903a21792099c337008a339c067817529ee331c9a5924712ee077c0d585650936073491b8f6b1081006600791310031046e02680e52901043e02f82670076498401382b922250226099805f04ce00ec044849d0466042469b40199aa60062081caa7077d03ae0f1803081c354544b74031808a03d44bb94450d3644e4126801f24bd006600c814301c21acc53e8947034e00c4007804511fa116407583e7021e093401181bc81d7003c0a181a70d660064070804511fa116406d8a7d289600c49f584cb05a6003c0a181a70d660064070804511fa116406d93eb0996491c61483b314fa251c0a9944b0062198c12680f3003e145c33980eb03260e9c0f981ff05e249dc8d78c8502360c1c192905905be040a08dca59148e0eec52440eb94fa05ac23987f30dea1e9c0a08b2a81b7036c0f140e1834e050c359944b001e00c433080192222011447e81510666038406d83bd01d61b2c10983a70236258c4b283b112b9046e00c81a7001e23f4359944b0286444401886610d96084c0c98c5d248e1b1c59d806725fe2aec21791ae81d703ac06d80e1001e0ccc359944b0062198488893eb0996317497f914d085e046c24b849903262d9c10543bd801e0904359944b0cc640ec1d0830118ba4bfc8a68497149a0bf451b4151834e0064007804511fa1acca2580310cc244440a886cb04260e9c07183b2846b259417f895c82a3069c0a186b307660cac0a8816b074d05460d383b306564fac2658c290032003c02281430d66064c0678141125e05420dec00f008a1acca25866122221b2c3638b3b0f2e306433980f2834f050c359944b001e00c433086630c92006488886bf053a08dc12382490d9e1b341f6821303260e9c0de81f314fa24bc0d383b922262cdc11a8a7d2896009c923806705c627ac2df43b992c625841dd8970846b007460c879f04690ece00c81a6865b0cb41e78a6f07aa291a196c9fd13f60f4450841e3802e344a0a1c1430d6600c400c800f008a23f419683b907660e9c087c3330d6629f4236803728960b8497f8661077a043c1e181e2877b1acc53e944b27d630a426583330d664bfc2378c5d01a2274ca6c43b3801e00c41dc81430032011447e832d08d226dc0d3847f07660f241de8a72876729241d98a4a88ff27fc4fd83b1140111a6018800f0286006402288fd065a1acc1d381a7154e27fc50083b514210ee60a18019001e011447e86b3077211641268025003e58344bb925f288911668be83830271109e06880f512ee142c4b386c6877300640a1800f0062011447e832d0d660e9c1dc81a6865b1acca258661222236349a5857c82870cb400c8142865b1acc007911100621984a2586cf0d7e1924331829d07da084c1d386cd048e08fc10e8809065a06f422c8469024a03c44f3863522264bfc3398ca11af506f635f800f003200c412386cd22221984359944b0d9e1924331829d07da084c1d381bc865b396c4fe8a1113f227fc1b58755065a0eec3c887b48427026410943ed8242295463f8c5509524b52093c1271056206456043dd860e292cafd8a58879b2634592856d0d350f0e49a89bd0de908660a08218841f017c007803b24e1038e071820e839b1a6c0e643a1894a41320a8d24702a2250c1f686f507420b8a1d4c42f24150e9e4a1952b227d0dce417881717ed0dbe24491d721650d0610289db04190276520809d147d0cd62508567093d0c96302860b1d8a2f4484b430792e63a7a178c5ab1fdd0b6e54d880b153d09ae29e80f084d3011404c80cf248e4b72133c7810e5109164e8877e83d318e46d48a8705f6294a0a1c9b503d240fa018cd530061038e07183b72909038e53083c314e502fe637919e806300c43598019001e44440a580bf069a10bc8be80e30676036c070811b032614a4105894d03e9049e5458813151d046e217944b2be60e841f640e3803202fc359842f22fa0d340078031008a4c341298025023614a451e80e31352082a08dc00f008a006405f917d04a60094986814b0062444409380f302361614a04412783261acc217944b024e1bd421495f3187a1d9ca2a41278d661fdc4a187fb187a1734a2a411b803202fc8be81f4817f003c00c814b00621acca259111017e046c19d833301b6038497f81270326050c0f1c1e3046b24d4117cb2b0de9078e08788330415050e36986d509960912093c33b013257cc12292188237003c00c814b0d66011408d812504ce050c4c681272911050e359800f003201140a582670062046c0b5913f2896049405f814301ba24bc171938703c609ac3fc85cd0da6131c8b281ff0431078e89f81e3046a08ba133c34f042a04e4129423580ce49da117c367224e07d6519869f0d2a2ada0f1c1ff182e06f605381a797fe41320a1c00f008a00c408d816b227e00640a586b32896049405f911101e652248f9801d0042034409c8383069e449c595938702861b442f68c1682871dc40538745209a40ec3f98372817f003c00c814b00621acca2581a706760ccc07580e10286064c0fa80bf037a2c942c582e308764e1c3f9883128ae1e0a0ded5c32a8217c449a40bf817e29a20a1c00f02961acca25833325fe03ac06d833b008a) (ReplayFast.packedGroup 6 0x49da075c45b0d66512c59283670d96131c2ae81070a2a536417883e516d1036e03d86b328960bbc1cb800f057e09bc1094041803200c4359944b05de0e5c007911100822cc495094d90cc215642d48b370042036a020c00f003200c4177839700f6131c359944b057e444402086d506861f5c3e287450ab22c942fa8367020e036a020c00f00621acca25801905de0e5c020845b00f6131c26582bf04de0dfc2a9830d2b6a2392020c00f05de0e5c03d84c709961acca2582bf0626084c12182330376041c08485f4806304440188019001e0afc0208bf1026618e422e8451035a07f42b38b25053207fc07541fd8d3606f624d810c82670444018800f00320afc0208bf10d6606b40de86db0f8a0fdc2a48133049d06f60078019022206b401882bf00822fc488886b30cc2172c16f87c5008a0fdc2a4944b14fa116412689350de21d14118802315ca51cc285858b070a447c23a414393a2117417041338706050a075c33701d50446018800f0032010488886b305de2cc49509477089e116c1cb944b0cc201141fe83f70cbe109c3a24031801e006415f80410d661b5c018800f00320afc0208bf10c72044416281250ca62f9c3d28c188223003c3308019045e00c415f804117e206b45dc91110d6604443e280450892512c88987451ae2144c287850b089218e409981bd0b02125c0f4cc5d01e506f624e8a83003e20ac0fe81bd153610ec20241338c72128c24e801f03fa06f420282410876049c3778139026506f61f589a3049a46140934111801e198400c82bf00822fc411781bd01c2444c19b840713460bf424340e193ba45bc0704031845e003c00c82bf00822fc40de81110d660b1416f87c5008a16cc6b885130a1619e48248337006203cc0c09139020a07a2162c00f00320afc0208bf1045e412435984d328e6008c4b2895d29ca308c17941bd801e006415f91110d66026488982450b5e16c40d68d8d29b20b120d6c2bf06460d2c1ab829929c904460078019057e010435986d7045e003c00c82bf00822fc435981ad0f8a011447e944b1836536488985131ae2491c08880650752317498381bc85eb18243008fd88223003c15f86b30222458c1a682d3ab8208c2088c12727d21bbc8be8139028204420d6c1ad001e006415f804117e20b4c8898045066e101c3d289a30b66306417a84870a1645ca17ec43b22f2101c1a687a507550bd654e8a95104e2a0a0d6c00f045e006415f804117e2128c24d82df0f8a011447e94d91836444c287850b094606b4a7a858885bf003c00c82bf00824faa169c01500461b7449c41fd880207f412691850b190ae630888590c0a3f8a117c00f0d66512c177839700824a8400c8b31045e536211ec12517cd08be06886b328960bbc1cb800f057e01ec18982130376133c2ad80da84271acca2582ef072e003c15f807b0b7906b62518586834f20ac3488bec82a326cc28a4143a2fa2b4414c90ef04be1be20a0c1410c02182c8484141a12e1814847413985f20bf44a94133826612ac1b641378232069a099ce170952421a096ca8710322aca08cc829102e2b02088caaf0d3e28e2086d2ff0c89010600c800f008a131c15f91110d66512c02087d70f8a1b2c65c8c53004a1d142a880db8a561452020c6b32896006408c818102a6003c19b804509be139c26384cb057e1b5432480410946043447e811107ca29f422c80db29ca491c00f93072936145c65085730ce61e9c3f9812c8223139c00c8119030204340078045057e23f426f804109461b54330864902a6132c2638133066e1acc203811115a245f409c81d3069e04ac49781370a2e0c644da823c826f1acca258337008a03cc3c1801d0f4208ba088c019001e0cdc15f840709ce04640c0810d008a23f426f804109461b5433086490d66512c0a984c70996444406d94e5248e007c08885171942054418c812d825a04da088c33729361e0c1ce9306821b137c02084a3001e006415f86d50c921acca2581190302054c2658337008a139c177807b072e09bc923837f260e5394189949b003e10dc22d84610a2e15841b38111032a0434096c141025a06b20a0c71700d90436086812d20b10416036906c8083003c00c82bf0daa1acca258337008a1a6c0a088fd028629f422c94e5003e1274020949b070a04141b34041801e006415f86b3098e04640c086d50282011447e814308b2539400f849f093a0f94a2581530a2e158c339855f0f4e1bbc3f980410357254c17e82f5145d04de557869f1b51010627384df209226140d381370082184416f41a791362ac20a1c0190232060400784cb098e04cc15f86d50282011447e869b0cc20cdc88886b3080e050c8be8139131a44e40d3801d01a2037424e849f12f651044228638834f003c330804509ce132c88886b321da122c0a8884d13461bc424c883a82a318e4422852b12f5050e00c800f066e0afc20381190302132c26381330daa050402288fd0d361acca2580db29ca007c24e81430ae20414360856b109a268c22686f482870cdc02284e70916158c339838f073a155c49e41418d36003c359944b09960afc177807b072e09bc1bf94e5003e1274189845b039a0d9c08292768233003c00c82bf066e050420584cb098e04cc02291110d661b5408c8661126a491c068897a828300640078337057e)))) (q (q (ReplayFast.packedGroup 6 0x99c010800f22221f540184089803200a4488801b04ce0084271800f22220bbc9509477072e1984018c7c3130d00a600c800f0d6600a401880bf01120d2c1aa80e108d902260078019005200c405f84e322221acc07588f716a2512c53e845901121984904846d25f60e1c4e740eb801e00640148031017e1acc23980e1857e262a05fc4e30d660adc34092a1289629f464c866108e20a2408340318052006463c86bf006202fc1ac834b06aa0d5c090839718aa363c6648cef03a60a6413f8199142902fe018801918f2003c88886b3017e2d4464c87cf15aa198415f823f048e041205fc0310052006463c84e3001e444435980e1017e03ac954923f12b2259459c95391e7e068c7d940eb8032038401480310d6603ac27186d281d7003c63c80bf09c64444330920925f651cc91f895912e2259459c8f41078e0f2c4b0824712b9038601880190b6a003c88886b30d7e0eb415f8bc50fb61984070920900f64bea070c77b0efa121c6ce871b209101ee10e815112e22594070824112c21d541b4832880630064271800f0d664a84a2580308053003c014801909c64a840a5801900f61f549fe407b801e02fc88880ea8053006463c85b5001e444410e86b30d7e19243318661005201ec05f810b053a0b0415b823f048e1b341f683a724124bec08083b912b625844b8904d06d61d5438e83288217006464c807b0052003c330810b225e041c294846e820f44441a5837b2412041c97d410b8062006203dc029001e19843318649003231e488886b30d7e01ec14e82c1056e08fc12386cd07da0914082c3a724124bec1dc8301207501ee03d801906be003c888866106aa03ae90492fb002a148203dc07b017f1acca25407b8052003c331864900321afc018807b13be0e5c50d83ec80f718a464c800f0cc231e4888920925f6008400d8015004644fc4b5895d12c625941d88aaa8063003c33084e322221acc1779477072e1f0c954920929b2462c01092c48053003c00c8c7909c644443ed8c3b0052114422e8143031218a40fe960b0f8e15ec1b284148053003c00c8c3b03121f6c15f866118f2138c888840900520d7c1ce92092b925362014c62903121f6c2718cc50baa48241b289d1093615ec0ec820a803300c425b800f003200a4018805f00760afc62982672222127436a87d70f8a29c2020c03b00be4a02014c03126ba01ec00780310082006415f8bf10d6600a405f828b051a29f423a40db820a0ae417a895f1fb501b60368f271fa2065c7bc406d952e3bc40cc8ee08053003c00c82bf00822fc403d86390062017c01d80bf048208cca8a802901b6043c010923f12d625644b2896f03ce20b40368fe081b71f141ce84068053003c15f8029050a0a3406d4029807600a411a9260817f083c018407b80624d7400c8041006201ec007811f0076017c13380bf08a2022206dc05f04ce12dc0864089857e1acc16986d880f7003c018803b27de003c00c82bf00822fc4018866100be099c01d82bf222212dc0979257093a0cdc0c0821b175e2b82020c00f00620064020803b00be27a436584c704ce1acc25b869b021a12742a894d90ff62f92020c031001e0d341a7803b00be27a42658267096e0222018c00f0032010406d803100f6154c592829916c101ee007801901b601ec0208031057e0d3c085832f227250042d18c2081b70104018800f003204cc0d68111003200c40208133001e06b415f8bf10cc2444435980db22f203aa0a8c95d12ca256c07082fb209103ae59b823502a2259206dc0eb057e2fc43598353069e0d3419780db09a60054011895d12ca0b8c12682f3131a0546824882b12dd04ce03d804100621acc263813314fa054430f847510720c820a8c6b3001e006402081ad08b201ec01882bf065e078ca7291b1003e168a099c00f0d96131c33080310266154c841800f003201040d686b30062069c5928299057e45e406a904902a204e20d3c42f0ffa17ea0a8cb2528960d9c47281cb0dde08c2099c0312876010400c86cb001e0afc1978407069a0d3c359944b035a198403d80310bb644442a992b912f608c47b593070afe0354824813305fe27cc52b8a510a9a291a099ca851516298c2a689f481ab0354412882b157d0356545881d151901ee0078019057e1acc03d86d7001e006403d8041006206b406a81118cc20afc88886b308b21b6459b83f7020f011431b40d5801e006415f807b17e2010401881ad01a903ae4e8899281ab003c88880d481b716a44c440d58cc21acc59b8c1b046a412203dc0410062006400784c700f62efc06d80d501d611d421291ba81d70e0c08540d5801e0064020807b057e2efc07580d5136a41b2075c43b079a093a06dc00f003201ec02081ad0062464426382bf22221b543eb87c50e8a156459285f504f606e41b3810b227231c206ac0d5105e20a454540d5834e2aba03dc00f003201040d680312322131c03d85f30ff2302a03dc553006101060188019001e444435982ef072e512c020807b16624a84a6c86610ab216a459b80210036054203dc00f00620bbc1cb80410d66512c00c82bf2222131c06d86d506861f5c3e287450ab22c9403d92ff06ce168c06a851481b7132c007803105de0e5c02086b32896006403d80db08b64bfcb0085530b461604592836701d61fe42f794d901aa) (ReplayFast.packedGroup 6 0x4b3c82480e70355027600c800f05ce00544f28023013a1c7c0538cb10159029e00789e5013a0f9c38f811903fe08044da80bb139a1e6405340bb8cc2196c3e2833712762f9c07880e70a1a1d1204ec127230a458c21d8139069a027481d88d701c502de38f80ada25e07d2011d049004641b2020c4790781006600a80190faa1f0c27182b7001e02b436b86b5016e0a0c020801d0026517205bcc59175502b632d80450faa18a4092853715b21482044c271016d00668ad80d101120adc00a80bb015a2a2483682b7001e0dbc00c40ad801e01144e68737020602b4836410388aa119465f40ad8c920dbc05640bb856e02ea068c089056e117c05dd4db06de003c83680198e0a3b5c8728f3b21be43147218019006613ac10f869501763e62056c70500333b5c87290df00324312044c2b7001e00544f2808907ce117c38f80d1279e02b2068c01501121c7c22f83e7001e27944e68799015b1c5c053c11903fe07e40a68169141e204c5094089856e003c00a89e50112049a04ec125127502268c2961b22c5010633d803784ce29c425040238e1a3b5c8728f3b21be431409f8e4280430be441e8106802b4ff4898890d001e062400a8023006e0adc89781f510be00dc15b8015031244bc527800f0046091c9448b71024a00842b981ff01e100860c48015001e4bcc0118037056e44bc1238249149e4a24020866316e2192409295fd08961b2436782370042007424a80f312ee145c0f985e10425008682b8a4f001e4a24330865b225e4bcc25085510e8a027401084d30f4a022204ed125004e1d1c3d340418886027201bc00f0312005401186d50c92198c01b849b008209c41be80a7196636746c3814b18cd029e979811903fe080499b404186a60d7c2378363001e0bb418640378daa196c00a8189001e00dc897951d08aa042201bc00f0312005401192f3006e293c98181ab209240ec09b810311620cb201bc01508ca115497f951d0daa198432d8c29001e4bcc0c48041049608e401b899901a24b448e44041802a119422a92ff2a3a1b5432d800f03c60c34a0388e50aae011413240238876172c39886610daa0adc0118a4f225e19ec986820e802b003c00a877b0efa121c6ce87051b6500564868014806302b48e0913e804701048bd84b70e6243a4a77401580460adc0c48015047645f456881fb014e09a489f40158046062400a81f5056e087400786bf08764c348b3807b006220143ff834d0e5e45e2018c12d006101ee03d91f8806310ec82b80a706de00c42c2820b041a08640ea412d82a204b200ac023056e003c17381890d9e1b2432d8247028207ec06a8015014e412417c821b06b619ec221421b815a134a0a0c023048e19843318189043a003c35f917906a20d344028269069a0e3445e913f0416029c2bf83a10061008e10d86d50cc206240fd802322f60df406a83dc80471b540c4821b03f6198432d800f04460354011842d0281088e10d800f20920b9c0d54141a2f205041a7869c84371b54330865b0cc60624007951d29b60c4c138828922f60df4084835d0436121c8a9830e84371b543248c2920ae0dbc19583c50856492c836821b25d2371c0a58e5084373cac85f90b916263df2109d0bf177a3b42107c4a10ada127a09bc1ff026d062615f8c29041e084c27181890445084e15f86d504ce017c3be836306be198432d800f185e039c17582130281083e15f86d50cc230a4007820f09c6262c0c483950972134496886b70baa14342ba821b05ce08bc22e845103f2318c97f83ab18ba102a117c40d090e090409c904884370afc61484e3031217544c584d1072a1b540078c2d0ae6092c3729560841f0afc36a86610cb6003c10d84d125a230bc173820f08ba114497f821321d21b9c876421b801e0afc36a8c2f041e1144173845d25fe4bcc36c84cb0cc2196c6148213046643a412190ed0942127c19a85110ade1d143d383e5073e04041024213801e4bcc15f86d50cc2172c0d59049026e080449d420f985e0afc36a86610cb6003c107835b0cf60b9c1098d6922f9084e0a0928b0ca5083e15f86d50cc2196c007880505ce05041208181081905060d59049090e05048bc812d069e15a42bf9346821308cc14490e90376090c08488e483d318742a7411982322acc4098aae83b32744ae741d3894e2d520e5c627169d06e604d841e835b05ac53c41a797c2272a0a8c82306e5052e25386a282170d5c08541438c6255ea099c65b174d04be29b95da80fb00ac03e41218d7e0a9a08fc0450915044641b8d06821f02441f9410b86c21a5a083c2f714b90416a448575276220bc40b8a8e820349940ec40d181a214ac0f440eb82ce49ea073c35306c60a62070c4e71b3d02fe15b86d48113110c518407b8af24a3a018ca9d14ca2a7c541878f1022147a014c2db1539008e21d85cb0655006601994f0802b25944b883c712c1003e6a986bf01ce01ec00c80291222022400d826700460054010800f22221acc01880bf0e8e0bc44c3866116a2207c239941108dd02fe27186b302222f1203dc0190052138c29a808900f600640148911001e02fc018801b04ce008463c91110d66261c17881d5050101ee00780190052244404480bf0062138c2da86b30d7e0eb415f8bc517e201ea05fc34b06ae0e5c14c83008063006401489110036)) (q (ReplayFast.packedGroup 6 0x118c1678117053a00bc23582a706160bac13888db0b764c9217ac7050e2201f401784a708a63b247278ed3009a2c2474682b705ea39f43bc860d273e08249d194510902120c9dc88f11cce065476785170c92044c022886b0132033c2d694b719c2154c62495cd287225ec2fd42f5856e114c0178e4f009a129c0728717236e519c76b8195059e11ac31a82eb0616236c13884832892192443593cf11e24594aba8ece85e72c2474542f19916323c74580111d990bae026886910fa5124a16946685c70bac17142ed89ca02549f28a070c261ae48c593cc85d705ec2d380d709ca154c309910715d6460c9ab8aa485c7139404a85530b422d4c14082c509a6457421988e5039e0d8432042b989ca44da11ac03f29a901f615c807d0e2208d2139ce4d1d9a09cc73d42df9a922dcc6b58bca85a7138c16942db882211948a142d3812e16845b184d30d6a184c2a9918b0e462b32162c61329f50ae603e870520c109d637d8e9c80fb01f43888274854f13e4478886b11da43ec0159376851b1c1438b8f3a850b1c14727427b8e0a388a13ad18d245a41c2137c7d1240509ae54b8a34847f14fc6974031885200c203ec23f00fa40f2132c16b024a1a3c10282030c6a22c4afe80f1002626a2126c00f2645042657686650a86042429c424b82ca057c79f4249a836128211dc4af0475090658d9480847f01f4120823e84870e5c0df424189ee003cadf423fa31a2dea117c871112235849dd407d80fa08ba119c4af03f908be38282290e22383a0dfc23f037d08a627b800f1c21088e1ba9620808712bc021407d8e0a01f210dc7a3045d00c61d287a3006107ce29891ec837f12bc8ab85530c3e497424d801300d24a2433d848d0e7a131c8b285f3037e2004b00911f1e29044622f81b107ae549c88f891b003a0b0a054c229076e468203ec22300fa0444119871103e612bc12580439882019404b84e10086562c46a80a90c86086a0f9c24322da07cc1264233833601f2088c397033604446158e9c82231c4408894b520ee4e9c4e884ab2aea23bc43888bb04663e52088c4ab296a24bc9d38195011a21c4477957520663e4413e8dd4811b22ec7b1407d8446355c03e8241011a1c4408841e3898e57b2088c39703c63b4c8ad804d1d1a137c64a811115ea3b3a0f1c24922b6012425581e3005601342ff8ae929523e54089935484934634026903515ea078e9c790e0811b01f4124826b0e220e5c27b800f047e099404684ab0056013427783a3256e17fc13e9030811b18d427b800f03c60232132c04d04ca2bd438b903684d7092403e83970e2208fc25584f7001e41d427b800f2aea23bc43891eb02ce2ec482942658e2e438a11fc23f095e126a124cd570e2213dc0078e9a8483088c03e8d57072e1c4412084f7001e393425584f7001e32bc11f8f312aea23bc4388047024a14ec45d92431dcd04de1588136847f12bc34d861f0aa6497413d8675223e2ecc951407d9aae0e5c388823f049201f4121424f84e24c7a03ec4f7001e39ec0158cff19f233f402685b5095601f41278ae92aea2bd479f88ef1f4a1974438827523d5093e25780470a76123c548869b19fe3fac8ab8553257200740338a930a0a11f42a391b10cca239c67d878d0ff2254420787f1153d092612484ef2752092a126d18d21c1092e8c68ed2849313bc9d484f7001e183402684af0956514454a8ecd0c3a091e38b8ed4847f13dc11f82410c1a13dc0078e4d277a21c447784f7001e12bc25587172aea2a5479c861d1e6109162a9861d0b0d090e8c68ff08483463479b423f9dea003c77b423b9ed608e603285570aa61b0211bc59524e508d627b8231801e417a111c70509ee088c1184233856e01942088c2727e611941448123066644841c78413188108c6388905e845f1e942694223801e41820d4c1a929ed08760b286030439087e2d68cd6843b067c4e094868437037401342198f5a1ebc84c41a189d60682109c2a523f902be15480ae842324149298e9a841f057c508420d8c9e2b5a100c4cd03ff07a48e341fb867209aa0d0c4ef034107e631a85d88173151402fc05f1ad9015627986030b2a533402a89090d5249ca02ac19f0b2a53340b28909121e43ec4609273114a4bf402980b90bd61aac0f780552806107421f41f5a49a1b120f9c4eb2751078e2578181008e04945d8853b1d4a123c2c8801d2482127a0d5c4a72af105f60be85a70355075e7398b151f850756a4f886f288d06ae8d181a9a69648ac6734189a43a4d2c69f81d682af21f405c414d8c6a05320a8c4f3029505360b58204829700ac28c4141a6962d9209fc1811d4904e614a8a2c826f059ca6e8af28263055c682412d833e242a07bc11301ed046627985d08213471c42e410782e6033c5db41058c4e1f4a081c7e50ce248c2075c6492a51039e27a933e81c733dc4d5949481a300cca5c40bb9256152a05bc2bd278d02b610881612795029e0ad91ea80f71c0c03d409d854206a203dc00f0e2e41aa011c4a707c500863d780ea8033023c87d88850dc6271a00ad131121a006400a80210fb6060c3148c33024a0ccc1a040218032005403d82bf0d9a456c00782e713ca008c05b81270eba46148b1843b0fc20084098879b020a40ea03dc019001e0b9c00a89e5013a198c26f928f00f62ee43b385310232) (q (ReplayFast.packedGroup 6 0x448054241802240aa114c0111bf908660088f9e841300447fe42038022408a0ffc0111d0d07e6008902883e7004468b41e980223aba0e9c0111d4506e60088c828357004474a407d89c601f20d3d03b04324122008cd530021068620183ee830f32e4acb94e482f716a40f441398fea46e437b84cd0926499a084c2ef0c9a0b2413f8138820307cc26385ab021102fe3148183228614dc0928d0d008a26bc077820512960094212810080231c4400880be8247169c04c8177019e01149a592472652252c680836682371fac52f40f784ee44ec07b807680231c6c008410d923e01a4009801d093602040ba839b17b6043208bc18102460cc4959855f01e1041e2d38177167d03963d88a1081c3250c2d240bf9c1e1c1411440b78aa62c1205ac5a109c60b141408d0b0a6e080a008c0112466004427b800f16fd00560dc940c80230044895801480fb1f3c85286270db230a44be85cf0c7a300a011c4e50b4e05ec9ad8b8f0ba9005600a801100fa0e5c05a80bf016e13dc00780e101ca1c145a2810709c613dc00784a70046523414e88ef1a9a21c43ed940d292a05844288f7281cb13dc00780e509da041e275907681c3038427b800f04f5038605b80bf13a213dc007862b0c92074c3828ece817f13dc00782db1f6e02dc05f80e105b61c247dc40e189ee003c07080e509da13ac7f640e58f9e129c2ec85fd291a218c01140e180ca2744007841112360bda05fc4f7001e09ec3e784f7001e4ff43828e7c816f13dc00789d105a502d600a871103360bfa00ac011002a02dc0708015002202dc02680b5002a004403e84a7017e51449e382b50e222c2481840bf802a004403e80e5056a0ae405f40e580224f1c00a40bf8e222c247d240b5872e01f40088015016a168427280950c2602fc8c182ed0c2616848b28fe713720b1205fc2e3016b4edca0b8187262e186428b94cb11b602d407280bf1e2103962728187111a4c5c3b386190b4202549f2918303fe1eea05ac02f09de06aa00ac01100fa129c27b8397016a041c041800f0342005407281170e0a3bdcaad860711de0f8c438829d281a35340b087db1e41045e27b800f0e0a3cca072c02f094e013408b80e5053a46dc3bc819509061924852811b234609aa08dc4f7001e1c14180401589ee129c041800f034207e414684a7010613dc00781a103f2138c58481a7023618a4382801520723d4c42985a7124e23ba0d3c4a709ee020c007870520ed041e27b81070e220822083c01100fa13dc1cb8d6f0d7e003c3828107192a149413d40b5802201f425384f7034e020c0078617016a0a320d3c71109ee069c104ce4d001e0a12101c2e92675069e008807d016b013427780e50169041e179800f16123a32046c77d08610046008819b0e2202345ba82fe80230044083871109ee003c7874107834e0044046807d0e22013427b800f094e00fc101824704820824aa99451020e3e3a120c03f009a129c7f582412aea3cfc083c8ef020e23c2123c4f7001e129c14d824704123d82123c4f7001e0134277855301ca46dc0ca86af0e2e3fca101c03f005e13dc00784a702fe061412384810a2e04940778b9501e2007406687e304ce1a0c2fe833524fa19e40ca8b190405069e008808d00fa3c3402684f7001e129c15382730e22069a153c04d09de13dc007827305361c447f28f8b01ca4cfa14dc4ef005e129c9e18195292e46dc089887d27122b1a139c4f7001e404c0bf824704e62c248164273894e4472123c4ef005e129c46e88db11e258240d5401180221c1478841e382da4eb2070c7111e1d02fe37f8f0e802302fc046807d094e013400880e10e0a091c7f682412aea078c79f4247809a129c104955328a23e440f1c8ef0dd223c2070c07d011a02fc00883970e221c140f182bd09ce00bc04a84a7007e1f7c3b980e10412554c66d88f11612154c95c886b1ea62d8ca6c8c4925de4de2070c03f0ee6054c05584e7009a13bc04a84a71a063f2c79f8b0901ca154c95c859716c63e9c8db94d9161a06547fa861d137603820f1c4a71fe208249d192f51f2900460f1871120261c146a88ca91b5e4384008903483c71c443828ca9009a13bc58480e50c3e40d48db81e30535069e7f2945121b102fe03e808d0e2241c489880bf0e0a3cba05fcb091ffd023627b807d011a02fc253800f0336020a05fc08d033613dc046800f00fa129c05f81a70e2209ca05fc4f7011a003c03e802f094e069c05f87111c9a3b34178811b0bfe55d473293b911de044c46d84810a2e57e20d3c08d00fa13dc00787111c9a13bc026855301ca46dc0ca86af048d02fe27b808d001e1c44763408d854e1c4403e84a7072e0be417d82ff0e0a02340d380bf02c63eda05fd40d25d221d44388649222e23bcaba8fed0caa1834819831b0f5202fa0d3d1050cd60bac253802f186221cc43a887111ba445c47784830c92069c15d881b210249d47d341a7894e00bc618887311ba120c324887111de21d488b81a71f6e183418d87a90daa0adc93a9004811b129c382925513a201949d3841112360bdc18388ef10e20232183d57506031c5c87242ff8e0a41ea17ec2b7251a486a17dc70520e50be63828e9c85ef0d3c1a8863505eb1e248ef42eb80ca216a153c07d0e0a0bd48398f11094e311c7db871720fe13bc253804d01ca) (ReplayFast.packedGroup 6 0x131c11a829d20260bbc1cb95fd189658549a594e7064e0d4c95983a5010e2d5c176812d073a12a4116412d893e193c55c40e589b6062a02dc05b01ca559474940e585c6016e02d80e513de003a072c05b01ca04b4111839509320a3a086c64f081d03b69d78685234d039602d812d2aca12241ca95650592275c07280ed2aca44041fb855307961ec41838597032e00bc8b8864f0952236446f88e3163a43ec451911710da145ca2d8a99175a4bb416782d30bfa044c09c858881db559417440e5aaca00fc17781f702e6033c9e181c9038603941e78b09073a154c592930724690396ab280e50aa62d64387832281cb4f0c0e181c9019e05ccab2803f13ae0bbc0fb8553164a2d64076810d07961f8c0b280e4821b033c0868bdb12ee0d9c19b8b0903e503b61e6930706ce2c24076833304051226096805b051f55949ae82ec810f2c5c2b98086825b016c11181aa80b713ac096805b2aca0b220b4d2a51f51016e096816900b50a1e14a8405142905a6ab282db2aca134c1ca4131aae221f4ab2803f005e14dc0c693c7053a0ad4104865702620c1a096ce6d00b63a64ab8887d11b645c474d40b988f2492202dc05b0172559400740b980b636e4ad0800e80b71424ab2805a81171c4c701405b8a1213e402d8db91cda12f4045816901723b1c7548e651d9a3234301859502b213cc4a08d771212310c0f7956f09123b5205cc7131d1d022e74d8e9901163a5c096819f09e640eca668909118202e2045c0cf025200e405881751a3e322496f80ef0a5631d43ec874480b714246dc82ef03ee12f409484ff2976580c04589bf09920a1c147828b00b6512c1b382d7177611dc2178a7d0dea0c3c4d182cd1ff239b40b48a248a13354c17645058c72036c5114259833e13cc48980b98172096227cd4c1225606aa27bc603124113be26c93c0889b0adc22644ed8f520aec21a44eb801e12cc213439990de06541cc44e1a16a55c47e744d3a6d655c2268d201254a425a267c4a925d5132e04184a3298d12e69008324896f1c5472042578fea1bd449a82d722661e2412b44b189e6067c30185950e924e32255c7890b21122621b87a90c622af2207c477080a122217dc2fb081d129e25984db23f5088e30d95168283033c0b58099056e0114226814129ce0a0c11144a5953e20644098bea893f1eb43d88364893b0b8c24cd2a505d5125e327865104cd125686e8c971f2d12463878364891b48ec139448ba4760d6a244c295147506a60d488e3005e013403a932510d2054c4388489233506a643c8bcf0351122614e80f9042506a6017887910da466ca2492ed053a06a410941f580561ec40fa447f84fe01340179199289231ec7f5447d88f24e0a238c0992b5511be59784d287a7169c04c84d3278a0f4a1a7c6b3001e512c26c8acb0576584c1a784350eca4dc2108c2ef042104b674c812d1d2111b615481aa88d34a9414642cb82aa0be2108c2cb0422292a081c7970205118e26486bb0d7214e4248445f935a028a22dcd19233511661928701070d114e6f487011be911460ac816307510bee0cb82fa84db0c9416884b504d9113e0fb8c508847026c0b185d2861b43f49f141079f56026c0b38b79020e3ec2111c30d0626108c111444d8b5e16c4a6c93ce889706541c8821e88932cd443e93a0888748ec1a8443f85a2410a206c65726da0ab4491424f881a0eda0d4c113049d03de01680f6834b05d40d441038092040a07dc0fb0349044662d811084230bbc108434f899a35c211fc4dd047d042e1a7810a886b101c9f54431880e444a214d3e7001d109e87f800e81bf1ce406f414182d60502212d147233510864f287ff0f3e173a20fc2a90729107670c87011c7110560ca91a3152d104e20292ba881f2a5c1ae440d873e01fc1a8440b872a01fc171440985620292203c4d9001d0bee0cf82fa853f09dc9288441053e22ca0b4c19f032e398a008c01102d110160088a0884c30044130433f80220cfa201c011183d10060088ad287ef004456e43f3802224da1f7c011187d0fb6008920687cb004466543e3802236521eec01118a90f5e00890d287ab004462b43d1802233321e7c0111b250f360088d8a8797004482643c9802231f21e3c0111d810f160088c808787004475f43c180223f7a1dfc0111b310ef60088d14877700446cb43b98022366a1dbc0111b810ece0088e748753004472f43a780223b0a1d1c0111b390e860088cf0873f0044719439d8022409a1cac01120d10e3e00890ce871b004486a438780223f721c2c01121250dfe008908686eb004484a43738022423a1b6c0111abd0dae0088eba86d300448644365802243321b1c011218d0d860088ebc86bb00447ed435b802238c21a8c0111c490d3600890ae868700448554341802242b219cc01121650cd60088fcc865f0044858432d80224342195c01121950ca600890d6864b00447dd432380223f8218dc0111fb10c660088d3c862f00447ba430780223d6a180c0111f050bfe0088f8485f700447c042f980223dfa17bc0111f0d0bce0088dde85e300447b442ed80223822175c011207d0ba6008906485c7004482c42db8022419a169c01120d90b260088fae8573004478542a7802241aa14dc0111a750a360088e2e850b004471a427b802237ba139c0111c2d099e0089016848f))))) (q (q (q (ReplayFast.packedGroup 6 0x60008223003d00060008d21002a0004092805b068208c4221804d005602bc18b807906fe453c1cc8264815f0754574929d07960d0c43e8d1110e24f8c133407980b60004007840a803f0b8c00ac079044601e4000805b0162003c00a804d015e12a495f8083003e0e72057c05b000201e4007801526ba4ecc03f80af025a4a9499082f0815f02dc4f14015a6ba026c00a839f091a193cab480af0946330a03cc0011a4201e2066c4fd03bd01e6126805b00f2003c0a44079801e000402d809b01620054246848b24760f741ea839f017e232c146886f2c2e0bcc13281b3035e09a40864015a476093a000c0150002088c171400180b6354c00a8001019a01e425994c1084e034c85d84f3041d034e02d80150002354c0668079096652ec069908b0e2a42fa069c05b002a00046a980cd00f25304259842701a62e5c7d640d3a112138451490b6819b0d4470a84b3084e52ec71587151c59000602d80150162000403c94c1019a01b4116926309e64172066c0d500b600540008079096600ac058809901a635f46bf8fd1019a414402990bb028610a421890bf0bfa10ba029d3bd10ea445c439886b10de43ec43b88c3124a058c015804d05621ec40fa84c10986498c0ce8053026e17140f381e507be01c43ad88b681a7016c06a80151aa6000403c94c1096600ac17780b109e62e5c0f980cd1f86059c069809f041e21d40a191172aaa3f5a069c05b172e00547e181670b2a1a6c24d804d1aa61afc1cd887710de21cc43a892521f621ac88b92c3059e1a1c0fa87b12aaa04dc353955f1fae17f406940cd8966033206ac001002a016c03c94c120b501e60588335068208c40cf84f32ae2498c0a5887d02c205541a1887107960c5c8cd817d1a31000602d8d53002a0d446f68e290966067ca608e2702c6180c0008ba12aba227c48481ef03da55bc1b8875301f900566a9805b002a12cc111807901aa53042138123006605a40c5909b084621cc43591a88317048c5cb8fb482d3426425482608247387471c8df51c7e106421140d58162016c00a84b301aa109c9ef40d58246005402d8223298201e425980331aa6141c06a891702d238fc6f18df3028610a40cb822f1c8217f44508a9924f613b4828416980b6354c00a82232982048c06a816919da3cfa0b4c479081d035606a8df08247005402d84b30246109c0a4c0b127bd033606693c08247026400a805b04460bbc0fb8079096600cc6a98123029237d46f98143085210c42ca8df70bfa16c42d78021069e37aa0a4c09905de07dc2598033286221bcaae8e3f028610a42188e410bfa164c2d885af00420d3c82841238132530417781f71c7238dc6f88143086238f42d885af015a0d3c7104079802a016c03c812302d253045cc804d0a3a4b4c2684123802a12cc6a98079297653046f384b300b6382ca18886f2aba12dc70d40d38a2e034c37a40d59c6e2d2c6f0407980b6354c03c92011bcd034e3fb81fd260e12aa03cc05b2402016c23c8d5300f250c443783cf1c19033626484c7019e126c0ba94f7029221040e6407980b600546a980b10d7e132c705401580b6354c058800f002a0e7c03c84a301060e14584827f03520e7203cc00f073e02c425480830826007e1fb8384802b016c6a980b1001e01e400a84a301060f34022801f0422154c29b8613016e0b1414087fd2a6e073c2c580cd087603ca00fc0b10106007c13d8f3f08fe0c9200fd56925d60554178401580f2354c02d809b001e00cc24d869b024613a40e492b924ba247c33a801d0026006c00f804b140e034c00a810d10e609e443587450a7a50e419d8245022644e407a818b034e01cc12994e507f20dbc50b875f01a9034e95c803305de06dc06981f718621d1443a853d222e09141b782fb1f9209ca17dd20105e509163c282448393048c03c8d530162016c0e882fb143e0c5400a886f025a0724254827a862b02c40e882fb143e00cc17780d3186221bc13981c9aaba12a41ad41239aa602c403c886103a20bec6678a1e80f3016c6a980b1001e01e409184a301060842091c00f00b6026c0588d5300f213a424d869b024616b42a9910724ba247c5ac86ed0026019c2fd81c9062a0efc38a81f6862b4ae4067930b06ce4c1c63641238162016c6a98079001e4c8c177812304e712e413d412381a650c443788732aba23748b8835a81a748041464079819e003c019853702ee3304644839101a6128c041810d008a331c09180f50796451c1d0836d064e0584220807881a705dc2d3934b1912468c29b849b0d36034c0e69307058a23341c0831484c34b6c81683f71c7108460969569064a058c975418b84e6062c1cf41a78fc609842398a8d0422069a08ec94b023a1d32217c5930041108ea188ae6881f0f3c96c43f784fe06a21e7c8c121f61d8c35384b0879b23ecab482468737416c7d693bd1c0d0a3e2aa8256845b026c2e984232bd1005601994bd0029083e7e990bb216e052c71541f399d6113c6be814b1af105261cd842f0291062e38a8284830b060c29b8614810f12cc2c8405b80b63484043412d88d20dca043c05b010e04b209cc00f072904b691d800f072a1274176408785c6003c02d8125035600fc0bf919d030a2e541e587e3010e0e5424f82e9041e0c1a043c00f007e46740c2812502fe2e543f183cb226e) (ReplayFast.packedGroup 6 0x204a6080cd0d521afc01984f501220d1422980a30172268443c946911964f8c6ec914717f637ea066c033013303d47058b4b11723762040c4ad1c0d000600f80fd20c2007c0009073003e0a9c00f9077003e22e405880bf1ec62d2c7db400181fa020400f8d5100560134000832d07c60cbc27985d113420f0417f84a9298653fc0fc816717f60f2a000c01f02023d8c040801f01fa04040818099000200ac0848119024a18cc066940d02ce048c03f93e3297a4042091d03520a65434b08909e823f05ac8f14119809a13cc01585d11f6d0426040801f01fa0404081809900020134279802b0ba23edc5fd80cd23365034109816710ca40ea066c16b0199000602684f3005617442ca800121823dec0928109203e01145fd92432146145c0b38a20821305ac33780cd90de43ec51a819523c5026607e801f20c20204026810309e600ac2e881010132587c79f4099828612cc040804d020613cc01585d1003e02c404c80cf021201149238119024a18cc0b59385288a033419981bc823316547fa860100423f2c6638ce7021b06942bb84fc82130134279802b0ba2587c95f8fa6820703f4040801f009a42f40818101003e3e44067810902c6059c7f6823d20a104260228081003e03f485e804d281a12cc439886b0212438425492e9210a1924138827f29e64c5484e41098102007c07e84cf2179040607e8081003e00ac0268ae902ba42f45e68081003e00ac0268ae901fa42f40808103a57e40ca080c02b009a2ba464b887311ba21ac43790f9013604047f6863322e255ec8704101826a16d40ed94e9018a047c089934c81fb020400f802b009a03f40808ae9095a0cb2080c01f095a011c99e832a81fb02c408080fd095a14ec0239363023a0caa080c4ad05fd03f6026802b095a4d8c1968119078103d69dd80f510dd03ce26b80f2800300047ea40fb924a4a1207ac8c121f613d43018595033e08dc375938c81e7497448f8d3127c903b69ef905e81ab13f4b0740d3803e418205bc04d144e4422057c01f054d028e20e801f1c75020600f8e1080f30f2c1ca82b10355019e13a83c280bf0e4450e405584ee00b443588a9044e44ea029c05101f5012e279819f09ee55c200fc001003e350400783950002007c02a82db00f2014c1e581d50095014e0008053003d01560a381be8097012c18340538a7612bc023848f024a457c0c08bb1027e07ec00e94d12a91012e00f93630001007e000801f09aa0b24029804b0102003c00f800100aa0c041c2819702aa154c66a8369045e22848af8c43098e4ebc1c640558162007c029805501021c5404d82d30c3a2d343fa80a3001e00040a382ed0642040408440558102014c025801f00020bc466a837300aa457ca1d904880a7012c007801f00a60e142a98b590e320e32029c01f0096014c38a82d30aa62d62029c55316b21c3c824404b8002007c26a82c90102000400f84d5001e02c4025806700a60e5404d85b5032613541f989570796003c15887b113f628443f182cd0206131c264805e80cf000400f84d5001e0e5400f80810096000426a80a300ce06540cb85530d5e1c3c17b406780a600041488067015e18740bd87f508c22cf442487cd0f82080412b855521cd02be02a800109aa0b4a033c1630002135414883d105e64ef4931915722be21d425f80670992445cae3825705ed017e47c80ec80ab165c0b1860f0f56571c93d8909000643e4a7440538002135466a82e88097000400f84d5001e0e54000801f09aa017c1e580810096058c2da809b0562543c43b88751186228c0578001003e1354029878116b20e8a029c0810096000400f84d500be0f2c158950f10ee24943d880a30522011c02980550d4e57d42314053850a0ee402940af87b6112c54c405f803e0004148805f06a60d7c119405f80be0002025c001003e1354007804b06d2154c5ac849081474d7400f40818002007c26a80798002355c0d5405f819e14ec02385ad01320a44040817529ee10ac9948e5901ea070c16b930707c20fa412e830880ab0a3c5ac404b99aa000200fc001095a0b2416d801f001e0004058819f0096017c0e880a300aa055491682f880ab13cc4fb807900a9028e0a882ec80f3003c0c783cb072a13cc0ea926305e5017e29d80470162033c08e805f02a60fbc0b180f507960a341b483372ae20c34101405f819e067c279853b00aa05442ca8603073e04dc1e58175198e39641148113055e117a02ad2630519012e00f809b00024884025805500be1144165405580024884007805506d1017e000922100aa0be44a0886f286a4f8c6aa83730516080a025c001243e131c29d898f097604a400f8047001e02c40678b43031203cc1e5815306fa452c02592fd10fa21c405182b10729016e0aa926280ab000425d8bb500bd007e0008d57003e003c36f80b107660d841e183c507920dac279819f0b2a180c02d83a903a2114403c83b7009a55c428288931102202448a80552af901e61d9836b00b611441d4806b0c0616540cf84f3000211ec4a08d772592096448481ef11221704ab78371299e1d4c00280fd29d9016e00783c30766000429d80cf00b60edc026957110fa21fc8d5886b299a0f2c0ba8cc71cb207fc089827d1bfd016e00783c300022d0c1e594cd2356096200fd22d0001005602691150411)) (q (ReplayFast.packedGroup 6 0x1ce015804d10d221f412d406f80e21364a9f8071014e016c040800109ea01bc0398151033e498c0b080891172413a044c081000213d40378073033e498c0a9815100e2029c02d80b11172036402692bf1ffd01ce03880a700b6020402680b100e605d406c92bf1f3501ce03780a700b601c404088b900e621d488b8fab1f622e0c0a18fb880e713640158107013d01be7d98071014e016c040804d016201bc0ba80d900e501be053808120a2058403784a9264901be04080a7009a01bc15b8073a57e4002037c2710102000427a80a720a20584a06886f21f6271c1678875114621cc4359263032a01c402d84d900560134185843700de4ba403994c30c92044c36a86d71a8e40041f38aa1019e50e2037c4d900de07c42fe94be80b701c402d8081000213d4044961f1ebe013404d8f3f152e09ac969926310fa0a740a98e5b11b6149c31284cd01450226036805b1eaa016c7af82bb00e2020401580cb29562e1c4ec84a3059e0222065c05b01023cfc0a880711132016c7ae40a780b63d64040802b000213d405380a110de43ec8db819500e222e4040811f0195029e0368071010200ac00084f50dbe02c4053809f24c621bc87d89c7019a1d2c03888b90102000436f80b11ee234cc69a81410195033682e903d033e57c47d640a7819a029a06cc0cf008a0cdc5fd8ce7198e25dc08640cd80da01c445c80cd2be240f2066c0810197417482d81511f59029e7b8806d072e01c445c8b11014e059c82d40a780e222e4036808100021b7c0589051207642840a081511f8501b602d807101020004928887d10e201b405380cb095a22e48cd950d20b6054425a812517ba033c5f38ffa819712b47ac40a78002029c04040b7895203e2053d25127a221fa036c0810002494443e887100b601c40369051014e3d7c45c950d20de40045fd8422814f01c4256905c80db0a9444b946902ce12b47bc88b92169016e040802b000201b4053905100b6494487e8c7680b701b4053905102b6016c0388081000213d4256908b281a21bc87d843f138d029e000808100e201b402d80a7290221f4438802b1342032c06680d924222f7405b40d98102520443e8871005601c4036805b014e26840658135013602c42568a45112e29ec0aa81d6819b40ec07a80cd095a4022066d2112079032e01580cb18ee4102065c4ad2141029ea40887d10e2109446d804d08f252548cd940d2706056c353903b20a612d4319829d0147136436b86491592128c27d405b80da01c4040804d0002028ca40859b10fa220c43888db00b611e48cd940d021e4e0c14e815b0d4e414c26c86d70c9212a4564405b8102028ca40887d10e200ac4d081a300e212b40368135000213d405880a7019602fc066805b1f85033625681d520bd032e06c90a1081242da053c0810146520444089150056268403884ad0002530406540a380e212b400080a30c66029c37d957b2175029e0388633010202c4abd93de81470204000806d014621bc87d80e71f65028e053905080db028c040800100da21bc87d80e7290201c4af88fb281470204000806d10de43eca409251208501b603880cd09ae189405180810056000436f84ad0a6e041409795f108421f6ca8480b1026a0744040804d000203f47e88fd700da3f4c3f586a9133a4e0a07ec1490101033605180810056325c03880cd292a57c47d840cd80e212b4040802b192e416a065c4b32956050c7e7879d2171028e00080810056325c05180fd10fa236c0658071095a416c09280812336033414e943717ce145c0128c01090903f69289481212d033604085f72335032e05180810056325c03884ad0196525482d40cb9f9e2b9c7de40a3a98201c603880cd1a1a03f416d80b10196068c03880a303a20a1a065c07104120b6c04080fd290221f443881a3019a01c4065800081eb0aac0ad889681970bbc1cb84f524c63e848cd815302aa0f2c14e80cb0a66137407a87db118e175c1d088c48197013407a92bf01960cd207ec0a3060d0336051830701020b6c038802b2902268443e820310e219bc1b4918d05b6020401589a100e2080c02692bf068501c616d80a3010201c4015830713420ba2038c0a3060e14dc16d80a3010200ac02680010162520443e887f10e221ac06680fd07963444a1b818f02260744038833d04e22f2422c40fda88e0e52066c53722b603341e5815b281a0b8a066c4e3031e2f1c3ed88c881470b6c040800109ea02c405180cd0a6e105408e8a35008a21f443880fd179603d207ec3cb24c624c40b0821881eb116c1ca40cd82e2169c6608c3327fa4d2c1f588d681470ba4040815101460f2c164808102a2059c015809f10ea445c5c180cd07760ee49b1833906de53fa066c08102a2000427a816724c60654015809f10de43ec9288875222e2e0c07a816b09ea498c0ca80cc81eb0c9482481250299028e0408151000213d4051826d0002033c05886df02de0494161941f100a1b7c17382d30802046a051c0010dbe02040a880a3032a03d416987eb0c0203f45fd93630412530c17140fd8c72347c3ff8ab281eb0b240b780cd824a493a051c0810146054416440a38002020427a8a351102245404c82d30dbe033c68f93630586201c137840a81331654a0a408185da38340408033000202646f380a32c3e383a051ce0d0002) (q (ReplayFast.packedGroup 6 0x2c00f8001002a3b3c00d83c6802b002c00f907713ae000e036800b000641bc25380688017002c3838015095a01cc005804d006a466406940158082007c001801522560caa020c073001600d40269199001600d4380804a802b01c4005c00300020054020800b06d648b40f4400b802a0104005404b803e00041e384ad1d6d010600a80730bb600d400f8003000202c40198ec9017e134c73e40338df600d200ad565000600541b9803305f20174039800300660be40208343006a134c18d40418a76213c92c4033800600cc6ab8342806700d400f800306561aa40208072802b01cc0268035003e14dc1ff801500de0dd402582f0802b007c153853707fe01cc01f919d04d621fc4358191079613940c68c6b006a1aa401982e3027a128c00a4033807e467429b83ff00e6013401a8479026200ca039c08100060ba4895807281035594039c003000201cc6a98dc280e701cc25684f30bb600d400f8001012202c445c96191b7e37146da84790d5202fc2cd8db7098a244c3ce920f1b8d01c638080348047505c011406fa3ce0dfa02ec00300ba0ba2025c6a908f900d601a9565009500d601a806d2c4a012a036c00300023a5a025c04b00e501a600182e88097000c89582e8801304cc10b865b0cee266c128400380125594001403580023a6a004c0810df60022019d3831e7d00363189516801300040048e9a801700042568e92801313bc001c0730012000c6548394801301c4037800300661ec40068009015e1aa4038800309ea02440bf8125172a0b6c2ca800b0dfa0902006c003000230ac034400980e2404c001c07100de000c05784f501220eb4004816504960e1c354800d043200d45778334806b1ec420685b700150036004815324da01c2004c0090591002e23c88870069002600587b1075a2d040578009060d002e00183948013022400484f5001a0222001c03f00e20bbc1cb80af09ea02c435f84e701560af4a178773079607840a982ed009a0b2418c830700da165c0cb80e72622074416d8d7711262a6443e80c50016000c30194df05a646ac45381ef0a8a0ec41da83af00962d242e3822b0f92145c32493dc80970c1c16485970d7e02bc27a809101ce220c104806d22b60b6c171804b0dc202e2038c08300e2028e3ef839480e301c403680a305b501c6051807100660b6a038c0af05d61aa416884f5059201c4183408381060baa051d323015e0bac05182d124a2357497082f324762a5a051c2eb015e02ac1e5821d0bb60b4400f80b110fa224418381a30eee031416480ab007e05fc0929131259a0b9c45e8a188113165c35484f50892043c002889529d1020e38080ae80e301c4004800d801a4c42036c39500e602ac041820900da0b2405780b107964d74176808905d6100414f4089a6ba0bb4041820900e64a4458482e2810744c40394071832e2cd40ab406d800201c40d58033810601c4175861f00e2007c036830700e200cc037d101079500ce30f8033268100d615695e480670eb430f806f09ea00cc04181f700e216d4048846508d600d428b8125202605fc11a8ca901e20fec9b382c7072a195c104403588d6057c2cb847901461154232935d0112128c240802f006a404c11440a391b2237c44291170d5217143d78ca90719022624d960080df01c4057406d836a05b403789ed00da10b42f1408380e2007c04480330952020a044d23b00e20bb2041c02f009a1a240bf919916120f5c97381f88103007c0008e9c80e3187ca8b4033806613540198071015e1c041214071803e0a9c0388073800206aa038c707072a4a44175406f88d6078a019c03300023a4a036c16d28520892034ce930067540417140018066354c00089ef00d2354c000803300da1b7c05a82e880d3354c176806d09ea354c000804d005601bc03482c902c64bdc0ca83070b5a3384a7b80e080d301bc6a98069000101be0158c9710de43e4612806d09ea01340ae92f7032e21c4019829b00e6128c98984a905c501a69d98306806701c403780331aa600040588081070a01a466a834c80d3364404184a300d10206040803280e300cc03880819aa655fc00040719aa60bb403680711aa6000401986a900560b8c30985370b4213748f091ad267619240a9818f0f52027c1e580fb10ed01c66a980010066184c03840698c2614dc1bc85a10aa6247c8b282c50b1201a4219930680e311e4026806d0d5213d46a980010aa650fc958406f8e0e01b2019c06d0e0e00cc03790448067354c0388033016212b482d93df1c1501c6174803380e201bc6a9800101620e7c2568e2b010602040ca8089276637d40b18032811302040ca80b11aa60e7c2568e2b01063024019c4a30066354c000806d09ea23ac48f40818162354c1cf84ad1c56020c25180010c360352038c06f072a02c49ef84ad20be01be37d806d9aa602bc1118000803712cc48f801b01e5016e9a980988033107c175400180321bec0004019803201b48228071095a006404080b101d9006603884ad00da01bc8218071014e01bc02d88b900da4104044805b00da0204026801920762fec95f8ff68033165423c8081000213d40b3940d003221ba044c06d1f52016c03888b9011201b4318904901460204026800109ea02c40a892d3033e02b4931903b02a603642fb40a380da410a044d57b00e1) (ReplayFast.packedGroup 6 0x3042a2855703b244cc0ca87890356004c174801305b600540098d190f6600b401580a110ea445c43788c1059216540b186032ade17a43d48d2881170184009813881130054030803d05de0e5c0564081802a0bbc1cb81b108d618d4a93902504162a0488f4061a42e005202ec6fb065501369d38014803f004c1ca401d85de0e5c01e80cd00c20074899804d003e0d9c880812b02e6540c0678ac70f12131c9b0896912523622026c015056a327c02e40438086005201ec9d10029007e00a87b305b2115c89e401d82160052009c013241e18c48f4801c8027005425980812a2e004c000810b145606f42af856b003d004e2598503002a004c08580cd25120f62009c6330102013401e9565298e004c27787e3095a0334044808b100a52442c1848681170054040806100020334085808b011a27440dd408d802a037c33d867f0aea10eca44408b802a013401e9565298e020400984ef0fc612b404480cd100a042c0458b6f0ad228aa045c0150f660a5c1c58383090d022600a87b3005a42e49008eca807b12cca1980150b6a007427782210336042c33d87310e7a1f749f991210966545c51585690ad6157c0308001010227441b3804d003e356c5cd401f8662032a00ec0150026000403084ef0102042c318801f003a025200fc72d0e6e409401e897c802700540e3801f2006186c29780c10f420b740098d4a809b530427790710b6a022c04d80930026025c00ec0150c62140426484c70002018427780810216474416e944b003a0d9c89980bf061e06840444013802a00cc318800100c2000c0e3900310b639c4297804d018205141f88013017e023204bc015012618c4000806109de02040858d4f012b0bd41b34093802a022c2da84ef0102042c3d9802d012a024c0b193bd10ea228c04b85fd0c3603344028221145624bc33d8569032a1cc439e81ef0fba10dc243907c819b066c00a4097802a025404984ef010200c400a87b3005a066c40280970546438c85d860f09520d1a04bd07d0c1e2acc3f5907a812b005400084ef0102042c0d88633125a353c5344031838e00c2049c4ef1f69022e27795651d3500c606082dd00610226188830f03760b32030c01500c2070405e405b8f5e13c402d91b2810724bc00a4081802a0b640e280c0803f007c00a407fa4a6048474d40719f6a2cb4736404180ca0052019c097002b005403880410e1e00ca039cd5300590056277801480e3003400a406fa58249e201ac4df057e198c94792130db500b60168e0f006a022a036c86f10ea43e44518ac480d301c41704035806a066c0168e0f0df6384202ec1bb062501360e3852f1286087a016c4ef05d9006e00d800313de0b242da85530012012c01680068097054c7388450805b16d400481ab22da0b8c9ae82ed015e08248b682e32962128c974864900ca154c250866b0e760bf200dc9ef0029000e001961f0035000e03494b5005a4e3c026801b247601cca80805d095201a401694b50102000c9c7804d276601b4025815d041a0202034d3b300d252d403740698e2652d49c7808300d212a40494069a96a4e3c001801b2a0201740ae80690a2e0494b14406981065404ac6805c805b006c6a0801b005a1884a5a923b00d2033402e4069811201fc703402d803652d4016801b1a8252d400d862127be01a2001d4b50006061400d4093a476022200dd4b50029006600c801a80e311744a44031a00610b4297401f89b6071c801817900620302000c0010c3614041cb84d909b60ddc00084d500e2007c02e4071a4d600063a187350126025425693c1080e199c03884bd080e1c4c17783570696000465a80d280e3311404a835706960bbc14c87350e8612b404993c1080e199c068809500e21c4c6c04071895255a496d8cab1a45007e00f80712ad60002069c293082d03461aa835706960d64ab28f50812b024c1488d2b03ee066c0384093aa2e12b41aa873f100e024c04a86311ab102563198ce307ea189431886330bfa0d5c1aa834b06b20c7c177844708ea1c2c6c18da50b2a02549da8c65005e034464980e3239a008466c8113019635d2068c4db14b6049a04acda51b0617f439f8575090e1ea42e480d10e82324a049c4ad0c6235f46d58dad0e1607da016d50100b900263ef802d19520fb4284929f05c60c1c00482c101b1002606a87df019a32a401683070b2e024c00782a7253e0b8c1f6803f269211e4273809501c2002416d819909e2180c8e28775114100260a3800f063214240358b632572536400480d30e890386284830707da0366002820881ab00fc9a482ea81a70cec882866b04a902ae03d82d2815354b41d5842b018500b601684e7278100b605583ca800f01941244005805a1954254827d24ea1fbc5f188e111b2001c00288ab21f202a2066d5650029032e0ba80f080970aa402540bf8f12119a05ccd250e4902d6174872505b502c60b0816506d502bea45940c815b0b748e880c11b4e01840e28750814f13949ec409180f60ce2000c001195902260008dd281070004794408180023c72039c0011b9901c60008ca680df000476d406d80023b72034c0011e1101760008e44809b000478b404b80023c12020c0011e2500d60008dca80670004787401f800230d200dc1d308da0f0a00ac0010571002e37d832c80073c34000c0330006)))) (q (q (ReplayFast.packedGroup 6 0x2374a6482e2808701fc049804300fa060c03880b7812601ec04d407f80fe010e01e8093016e05dc9cb8042816f003c0ed80b7000d01fe049800f00fe1c1c1e0407f801248b429b82e3012600f40c18629024a30cc9fe8b470c5e0e4c18f843b0ed2128c904858b00f6124c1d3813325b60902004d12b012632a4164800905d101c629b862e8017002c03f4015801601c2003c00b000e0052019c033043502ee110801480d301a400a40a98152005200cc00b003102e6019846e816f08e400a40b58016506c00a40b3a20a0052058c00b080902b60058b38814f002c07f40a5801625ca051c00b0c99026e00590488133326c00a40978066573204ac00b2b1e0052049c00b2645023e0058cdf0029023601992468117535c00a408981860052042c00b06e502060058d6680fb002c192407980160b92037c00b2079019e00582ea80cb002c14c405980b20052031c00b052901860058246804f00cc013405d8182005202dc0bd002901368918014809706c400a404980163a3a023ca2b0029007e00a806304be448a00dc00b1a59004e86e804d1da9002e00d8d21002a066c005801500360bbc1cb84111546045c7b5400b802a0f2c00d82ef072e104423280030f6600b4009802b0136002c8a1801105d20b6c023886f12121af40529555041201e400f82d2808f0054153801b00060b6c278892f032a0bbc1cb841108ca019448d88c101320b4c31a8a6a80470cfc1b1859b05f1007e00a82b700360bbc1cb863508d640949d5812505060a24a62401b803e0b24066801f054e006c00a800b0475006e00f86fb072a007c01e82ef072e006c171804700460b6a023c013001652541834023803e002c183801510ea445c009801f05c6023c23c886f0b3223042788057007a0bbc1cb801b0f6600b401581550332011ca5986ad018e032414d804905a6008c05a82e90a36180c05d8084809313c43f58609250d008e17783970c561924011404782aa01ba00dc0150026088c17194b1220a128c0db8395002a52c425180470036195410440358caa086200dc015002603343d9802d0056120c47188790036027c0198153006a240418d4047802a0334a58866b0946004c04d800b056e4a34023864925d2061c1f94047856e486a01ac0150066004c04d800b02a6012c0aa890105f100c6254802c8047005400987b32a5200b2010d3f30029004e00980210c66545c00940218026007e005801d802a08e451540138026033499a839480270bbc06a81aa8017004c01a81ab002a008401a8013003e0f2c00e87b3005a00ac005800f00460b8c03e8161013e21d44518031032a071c900838d196e0e3a018c01521e6002a011c3490029002e1778397007a00c400580430045002e00a80310026008404181b105c600f40e381950f6600b40158035003e0f2c17783970086002c03e81611b6232da021c4e307a500c60188083002a004c00f83cb006a06c40218195054e011c02d82e8808f005400981c705b500c6009801d05a5008600a93a7245a463400a801f003a1f8c00983cb006a010c3d9802d006201241e18387071a0da401084450f5e164c5088a8d239a06b41bd8113019e011c9bd4031802a007400985fd0062036a024c0150026007437d80490c72071c06082dd054d0126009801d003e0f2c24f89d480870fbc05883b2806b010c01a82b500261f7c00f83cb003a017403087e30091018600a801f129d017600980a2806b05cc01a4049893e11dc24b8ab8806b0054009923d22521f7c00f801d014e1f8c1e5926d1ce211dc1ca863901b6127c24b8c14803f440400981ab002a066c01a805d0b4e004c024801f05c50126019933d23c24ffc024866880bb005416f8035806a538c00a403580c2004c00e80670c72036c04080350f5201741b2832b1bca0d8a02ec013059200543d9802d277a058c43a9117242a171a01ac0150026019c01e806105661ecc016802b05de0e5c02e836306ba002c9de803510e60b8c46e8175016d0176009801d00ce022c044836500f60172045c01d00260c8c38183c08113005403087b3005a48540264081802a0074a978c050181019e00a801300cd018600a801300c2019e18c811080c3004c03380610045019e009808b231a0b8a030c70f0e060f5a011c01d0026008c19440218056059c31f80210719017602e8368809b00ac05c40238df60e32005c00b071d007600e8627004600743138013009a08fc171404d802a007403087cb0f7e01341778013072e02040dc806701ae1d148e3867524450206026801f802a1ecc00f802c80c30074313806080fb00543d9802d05de0ecc25c838680c314dcaee404d803a0bbc1cb84e300fa072c3648470803f480400f401d802a0224009801d0356004c030804d05c60204045c01500261ecc016808b011a4ef443988dd24ea0822046c0130591022e00982e8810300540308081009a007c15b82ef00260e5c01e87b3005a0b8c04580c1038207140dd830b03ba44cc1e5821507de03ac90d408b802a0adc1778013072e113400782d905aa022c33d91210e7a16741d2808d037644cc189408d802a0704679408b802a0b5416c806507b212842ab80948113071c059408180c2007400980150f6600b417192010355018600a8089003a004c04584af010201849c582dd007a0bbc1cb8f6d0d36) (ReplayFast.packedGroup 5 0x12b4053801b002e41c40008d4f004a002400a8223008e41d40038f61001e12a40cc8dd48013009c00c80a30016006c0008d4f0046002400c40178032005c9fd8014802f00ec00b8105001500ee1118018802f006405184ad014e009c00d803b20fa41d407180171ec100ee00c80a3004e006c00080810075006e00082a9003600ee0028024804f009c74d403796da2fa41c18038804f1c4c0244025804a00ec01a8027006e016a019c033015100ee012804c806f00dc467802c807301ac032402da4d200b201bd4f9005900d625e802c806304a4016402fa47600b2014c0390059009e01d802c804b0164016402380d2000a00ec0e50005005e45c800280235594001400f84fe0012003ccc70aca339a002c00700d6019c002847b008e12cc007842700c611dca8b856916dd001e03384ef0082019c04c8021000a11ec1cb800f2982011c05d84b303fa19d437794bb0a06026c3198569003a001c0148011142e005c012881f0949004604d80672c0600a43f18011029e0f9c093401180520ff4093400f80ce00262598094800f12a4002c06f095a019a001c093001206ac0018043000a021403e918d0a12058c17180af000e0182002c005000f01040228003001e020c04c80b5011e02cc913808c800b000c8c682e30086003c2848005013a080a002c06b04fe018c2118021000e100c04a887710e60b3c2b78567094622d41048055060627c451c81eb0069000e8c68009035648ec01682e300ae00bc021800f03b60104001815302d6060402683cb059e019c152809f10ee21cc45a886b004e00440588303087210f4018807500ee01440278115111222fc1f2800507790046021800f000606041e58041009a0b3c033802702d6054c1718023018a0042013c7070655008e025800f024a01149cd80410006013404580272872025c04694f30cd600dc03c84a10ada02ac3de8846802348ec016802f013e21cc4358877116a0a9402b800f0e0e0f8c17f827f09521f9c410895500a60c0a001c06724760b8c0188043001e012c055863524760b8c00180b100c6004415282a10796080c3e885b8802348ec016802f014221dc43988ab10d603dc38381f88007010c092804b015618d491d802d00120b8c0178003008a23440779243079603140118011054a027c43790f9060e04ec0ca805c809748ec00780090a2e01fc0258091016e01ec1d3836f00e24b6ca27866b04820a740c380a480ff03a406e804100e219ac01340718082106a025c5170095017691d802d04fe00ac0508877116a081c21b8303059e0172025c635024a0814a0f80430012012c008923b005a06ac015809f10e6)) (q (ReplayFast.packedGroup 4 0x3c020800b004e43747f9842302c621dc43a88b51146088c0049079032a4da2006c0230006001c00690c28023004400f80190046000c0008013017612cc76a86311d8e00547668603001e2db413180368027001c2548eb4800f12b40014001800600640118017086e006c00680ad003a00b40178045066e010401e8047044615440039079006200ac00090dd002612547cb86030a2e01b2000c0190002136401987d7004900ce19b8033143900c60118019001a088c83c8017015a00bc02380070a8a154419b802d003a3b2c76a8e690c06136415f80311226179c76b86b3017210d2018c01702b216543018437235622442e1831d0f52017a017c017001a02b400e802f00463a7a017c023095a418c011802f02c6401c057801a805f008c00c809b003612b485c809d205d00b6011800d0e26026a014c02320c5005e01180170006002c2569063004f003400140178592008c00b95168013022416780090605009696880b88047000c00d87190009006e01a801a803f088c001401b806200a40164019a982000a00bc6311f71002e01784a90c66006c005838907160064ab28153002e563428b8086803700bc00784a9096628da00cc00b071247d200bc1db002b3484736400b803e00e2004c09300120a7401f90f68013009c00c80a30016) (q (ReplayFast.packedGroup 1 0xc1400040078012001c001c00d2af6000a005c00b000500060008a82800f001c01440118966000a006c6310005002600c8003004600040088005001a) (ReplayFast.packedGroup 0 0x1cc0028713000e002c0048003001e12a40108011146e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34373 : (runProg 6 (evenMask 217) (s34373,get4 s34373 0) p34373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h56 h72 h74 h85 h99 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s34373 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3259,(R (R Z7496 u21 21) u85 85),(R u1 Z3 1)⟩,⟨Z822,(R (R Z4757 u8 8) u72 72),Z822,Z822⟩,⟨Z1545,Z5776,Z1545,Z1545⟩,⟨Z2438,Z6803,Z2438,Z2438⟩⟩,⟨⟨Z187,Z3386,Z7633,Z187⟩,⟨(R u52 Z1009 52),(R (R Z4848 u8 8) u72 72),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R Z1734 u38 38),Z6071,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2650 52),(R (R Z6946 u21 21) u85 85),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u91 Z541 91),Z3718,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u56 Z1219 56),Z5125,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),Z6341,(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2863 56),Z7090,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u74 Z709 74),Z4142,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1424 91),Z5389,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2267 108),Z6558,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7372,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3277,Z7530,(R u65 Z28 65)⟩,⟨Z896,(R (R Z4776 u8 8) u72 72),Z896,Z896⟩,⟨(R u91 Z1580 91),Z5868,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2470,Z6833,Z2470,Z2470⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3470,Z7691,(R (R Z270 u8 8) u38 38)⟩,⟨Z1107,(R (R Z4869 u8 8) u72 72),Z1107,Z1107⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R Z6118 u21 21) u85 85),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u56 (R u52 Z2666 52) 56),Z6972,(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩⟩,⟨⟨(R u74 Z602 74),Z3803,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5165,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6389,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2916 57),Z7126,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z738,Z4258,Z738,Z738⟩,⟨Z1489,Z5462,Z1489,Z1489⟩,⟨(R u101 Z2304 101),Z6662,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3144 121),Z7405,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3309,(R (R Z7572 u21 21) u85 85),(R u65 Z67 65)⟩,⟨Z924,(R (R Z4797 u8 8) u72 72),Z924,Z924⟩,⟨Z1620,Z5974,Z1620,Z1620⟩,⟨(R u121 Z2525 121),Z6877,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3574,Z7766,(R (R Z350 u72 72) u103 103)⟩,⟨Z1140,(R (R Z4902 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u37 Z1880 37),Z6249,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2768 56),Z7014,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z647,Z3874,Z647,Z647⟩,⟨(R u27 Z1363 27),Z5205,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u74 Z2162 74),(R (R Z6426 u21 21) u85 85),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2942 121),Z7296,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z761,Z4542,Z761,Z761⟩,⟨Z1510,Z5506,Z1510,Z1510⟩,⟨(R Z2351 u38 38),Z6723,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3188,Z7431,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3340,(R (R Z7595 u21 21) u85 85),(R u65 Z125 65)⟩,⟨(R u91 Z970 91),(R (R Z4826 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1647,Z6018,Z1647,Z1647⟩,⟨Z2585,Z6926,Z2585,Z2585⟩⟩,⟨⟨(R u74 Z497 74),Z3639,Z7846,(R u74 Z497 74)⟩,⟨Z1194,Z5083,Z1194,Z1194⟩,⟨(R u101 Z1938 101),(R (R Z6297 u21 21) u85 85),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 Z2808 56),Z7058,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z685,(R (R Z3998 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1390 91),Z5338,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2251 108),Z6469,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2975 121),(R (R Z7329 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z781,Z4666,Z781,Z781⟩,⟨Z1527,Z5693,Z1527,Z1527⟩,⟨Z2392,Z6773,Z2392,Z2392⟩,⟨Z3207,Z7467,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3264,Z7502,(R u1 Z11 1)⟩,⟨(R Z827 u72 72),(R (R Z4761 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1550,Z5796,Z1550,Z1550⟩,⟨Z2445,(R (R Z6810 u21 21) u85 85),Z2445,Z2445⟩⟩,⟨⟨Z191,Z3432,Z7646,Z191⟩,⟨Z1026,(R (R Z4853 u8 8) u72 72),Z1026,Z1026⟩,⟨(R Z1759 u97 97),Z6082,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u56 (R u52 Z2654 52) 56),Z6953,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3742,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1248 u72 72),Z5135,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2093 121),(R (R Z6350 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2867 56),(R (R Z7097 u21 21) u85 85),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z713,Z4178,Z713,Z713⟩,⟨(R u91 Z1428 91),Z5409,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2271 108),Z6605,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3097 108),Z7383,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z3281 56),Z7544,Z35⟩,⟨Z907,(R (R Z4782 u8 8) u72 72),Z907,Z907⟩,⟨(R u91 Z1590 91),Z5894,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2474 108),Z6843,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R Z295 u72 72),Z3491,Z7724,(R Z295 u72 72)⟩,⟨Z1111,(R (R Z4880 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u52 Z1834 52),Z6146,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u37 Z2703 37),Z6979,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z3833,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1329,Z5175,Z1329,Z1329⟩,⟨(R u108 Z2145 108),(R (R Z6401 u21 21) u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2925 57),Z7134,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z747,Z4410,Z747,Z747⟩,⟨(R Z1498 u85 85),Z5470,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2313 101),Z6672,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3158,(R (R Z7411 u21 21) u85 85),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3314 u120 120),(R (R Z7577 u21 21) u85 85),(R u65 Z71 65)⟩,⟨Z928,(R (R Z4801 u8 8) u72 72),Z928,Z928⟩,⟨Z1627,Z5981,Z1627,Z1627⟩,⟨Z2541,Z6891,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z424 1),Z3593,Z7805,(R u1 Z424 1)⟩,⟨(R Z1144 u85 85),Z5066,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1892 101),Z6262,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2786,Z7025,Z2786,Z2786⟩⟩,⟨⟨Z665,Z3880,Z665,Z665⟩,⟨(R u27 Z1377 27),Z5220,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2193 u44 44),(R (R Z6437 u21 21) u85 85),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2947 57),Z7304,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z766,Z4578,Z766,Z766⟩,⟨Z1514,Z5584,Z1514,Z1514⟩,⟨Z2367,Z6732,Z2367,Z2367⟩,⟨Z3195,Z7441,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3352,(R (R Z7609 u21 21) u85 85),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u91 Z979 91),(R (R Z4832 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1651,Z6030,Z1651,Z1651⟩,⟨(R Z2589 u116 116),Z6931,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u74 Z503 74),Z3668,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R Z1198 u85 85),Z5089,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1957,Z6305,Z1957,Z1957⟩,⟨(R u56 Z2815 56),Z7068,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4014 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1395 27),Z5361,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2255 108),Z6490,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2979 121),Z7335,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z790,Z4698,Z790,Z790⟩,⟨Z1531,Z5710,Z1531,Z1531⟩,⟨Z2405,Z6781,Z2405,Z2405⟩,⟨Z3211,Z7478,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3268,Z7510,(R u1 Z18 1)⟩,⟨(R u1 Z833 1),(R (R Z4766 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1554 27),Z5815,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2455,(R (R Z6816 u21 21) u85 85),Z2455,Z2455⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3443,Z7662,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1036,(R (R Z4859 u8 8) u72 72),Z1036,Z1036⟩,⟨(R Z1763 u97 97),Z6092,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u56 (R u52 Z2658 52) 56),(R (R Z6960 u21 21) u85 85),(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩⟩,⟨⟨Z560,Z3750,Z560,Z560⟩,⟨(R (R Z1252 u72 72) u120 120),Z5150,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u121 Z2106 121),Z6357,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 (R u52 Z2871 52) 56),(R (R Z7105 u21 21) u85 85),(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨Z717,Z4214,Z717,Z717⟩,⟨Z1447,Z5416,Z1447,Z1447⟩,⟨(R u108 Z2275 108),Z6618,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3112 57),Z7390,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3291,Z7558,(R u1 Z41 1)⟩,⟨Z911,(R (R Z4786 u8 8) u72 72),Z911,Z911⟩,⟨(R u91 Z1597 91),Z5934,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2478 108),Z6858,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z300,Z3542,Z7746,Z300⟩,⟨Z1115,(R (R Z4887 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u99 Z1848 99),Z6162,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2722 u21 21),Z6995,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u108 Z610 108),Z3858,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u74 Z1345 74),Z5180,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u74 Z2152 74),(R (R Z6406 u21 21) u85 85),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2932 121),Z7164,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z752,Z4462,Z752,Z752⟩,⟨Z1502,Z5478,Z1502,Z1502⟩,⟨(R u101 Z2322 101),Z6710,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3178,(R (R Z7417 u21 21) u85 85),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3319,(R (R Z7583 u21 21) u85 85),(R u1 Z91 1)⟩,⟨Z932,(R (R Z4805 u8 8) u72 72),Z932,Z932⟩,⟨Z1635,Z5990,Z1635,Z1635⟩,⟨(R u52 Z2554 52),Z6900,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3613,Z7810,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1158,Z5073,Z1158,Z1158⟩,⟨(R u101 Z1903 101),Z6270,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2799,Z7030,Z2799,Z2799⟩⟩,⟨⟨Z670,Z3885,Z670,Z670⟩,⟨(R u91 Z1381 91),Z5283,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 (R u99 Z2198 99) 108),(R (R Z6441 u21 21) u85 85),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,⟨(R u57 Z2951 57),Z7317,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z772,Z4610,Z772,Z772⟩,⟨Z1518,Z5595,Z1518,Z1518⟩,⟨Z2377,Z6738,Z2377,Z2377⟩,⟨Z3199,Z7448,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3373,(R (R Z7620 u21 21) u85 85),(R Z162 u8 8)⟩,⟨Z989,(R (R Z4837 u8 8) u72 72),Z989,Z989⟩,⟨Z1655,Z6048,Z1655,Z1655⟩,⟨(R Z2593 u116 116),Z6935,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u74 Z508 74),Z3691,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1202,Z5099,Z1202,Z1202⟩,⟨(R u37 Z1972 37),Z6320,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7072,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z701,(R (R Z4042 u8 8) u72 72),Z701,Z701⟩,⟨(R u27 Z1400 27),Z5377,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2259 108),Z6522,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2998,Z7350,Z2998,Z2998⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4735 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1536,Z5737,Z1536,Z1536⟩,⟨Z2427,Z6787,Z2427,Z2427⟩,⟨Z3237,Z7486,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z3273 56),Z7525,(R u65 Z22 65)⟩,⟨(R u65 Z872 65),(R (R Z4770 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1566 27),Z5854,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2465,Z6823,Z2465,Z2465⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3460,Z7675,(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1040 u116 116),(R (R Z4863 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u99 Z1811 99),Z6106,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u52 Z2662 52),(R (R Z6966 u21 21) u85 85),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u74 Z592 74),Z3757,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5155,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2122,Z6377,Z2122,Z2122⟩,⟨(R u56 (R u52 Z2877 52) 56),Z7112,(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨Z728,Z4246,Z728,Z728⟩,⟨Z1470,Z5441,Z1470,Z1470⟩,⟨(R u37 Z2290 37),Z6626,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3137 121),Z7397,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3300,Z7566,(R u74 (R u65 Z63 65) 74)⟩,⟨Z918,(R (R Z4792 u8 8) u72 72),Z918,Z918⟩,⟨Z1608,Z5965,Z1608,Z1608⟩,⟨Z2485,Z6871,Z2485,Z2485⟩⟩,⟨⟨(R Z324 u8 8),Z3564,Z7758,(R Z324 u8 8)⟩,⟨Z1135,(R (R Z4892 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u108 Z1855 108),Z6238,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u101 Z2738 101),Z7000,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z639,Z3863,Z639,Z639⟩,⟨(R u74 Z1352 74),Z5190,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2157 108),(R (R Z6418 u21 21) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2936 121),Z7171,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z757,Z4518,Z757,Z757⟩,⟨Z1506,Z5493,Z1506,Z1506⟩,⟨Z2341,(R (R Z6718 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3182,(R (R Z7422 u21 21) u85 85),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3327,(R (R Z7589 u21 21) u85 85),(R u65 Z115 65)⟩,⟨Z936,(R (R Z4811 u8 8) u72 72),Z936,Z936⟩,⟨Z1642,Z6005,Z1642,Z1642⟩,⟨Z2573,Z6920,Z2573,Z2573⟩⟩,⟨⟨(R u74 Z488 74),Z3632,Z7834,(R u74 Z488 74)⟩,⟨Z1182,Z5079,Z1182,Z1182⟩,⟨(R u101 Z1934 101),Z6286,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2803 u120 120),Z7054,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z675,(R (R Z3982 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1385 91),Z5318,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u99 Z2207 99),(R (R Z6446 u21 21) u85 85),(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u57 Z2955 57),(R (R Z7322 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z776,Z4642,Z776,Z776⟩,⟨Z1522,Z5661,Z1522,Z1522⟩,⟨Z2381,(R (R Z6766 u21 21) u85 85),Z2381,Z2381⟩,⟨Z3203,Z7462,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3380,(R (R Z7626 u21 21) u85 85),(R Z167 u8 8)⟩,⟨(R u52 Z1002 52),(R (R Z4843 u8 8) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6062,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u99 Z2639 99),Z6941,(R u99 Z2639 99),(R u99 Z2639 99)⟩⟩,⟨⟨(R u27 Z515 27),Z3708,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u56 Z1210 56),Z5113,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6337,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R Z2858 u103 103),(R (R Z7082 u21 21) u85 85),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z705,Z4110,Z705,Z705⟩,⟨(R u27 Z1404 27),Z5383,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2263 108),Z6546,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7357,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z813,(R (R Z4752 u8 8) u72 72),Z813,Z813⟩,⟨Z1540,Z5755,Z1540,Z1540⟩,⟨(R Z2433 u103 103),(R (R Z6793 u21 21) u85 85),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3251,(R (R Z7490 u21 21) u85 85),Z3251,Z3251⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3260,(R (R Z7498 u21 21) u85 85),(R u1 Z5 1)⟩,⟨(R Z824 u72 72),(R (R Z4758 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1546,Z5777,Z1546,Z1546⟩,⟨Z2439,(R (R Z6806 u21 21) u85 85),Z2439,Z2439⟩⟩,⟨⟨(R Z188 u72 72),Z3390,Z7637,(R Z188 u72 72)⟩,⟨Z1016,(R (R Z4849 u8 8) u72 72),Z1016,Z1016⟩,⟨(R Z1735 u38 38),Z6072,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2651 52),Z6947,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u91 Z544 91),Z3719,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1222 u8 8),Z5127,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z6344,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R u56 (R u52 Z2864 52) 56),Z7094,(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨(R u74 Z710 74),Z4146,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1425 91),Z5401,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2268 108),Z6562,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R Z3075 u44 44),Z7374,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u56 Z3278 56),Z7540,(R u65 Z29 65)⟩,⟨Z898,(R (R Z4777 u8 8) u72 72),Z898,Z898⟩,⟨(R u91 Z1584 91),Z5872,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2471,Z6836,Z2471,Z2471⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3472,Z7695,(R (R Z271 u8 8) u38 38)⟩,⟨Z1108,(R (R Z4870 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1818,Z6124,Z1818,Z1818⟩,⟨(R u52 Z2667 52),Z6974,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u74 Z603 74),Z3813,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5169,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2141 u10 10) u44 44),Z6390,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u57 Z2917 57),Z7129,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z739,Z4270,Z739,Z739⟩,⟨(R Z1494 u85 85),Z5465,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2307 101),Z6664,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3149 121),Z7406,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3311 u120 120),(R (R Z7573 u21 21) u85 85),(R u65 Z68 65)⟩,⟨Z925,(R (R Z4798 u8 8) u72 72),Z925,Z925⟩,⟨Z1621,(R (R Z5977 u21 21) u85 85),Z1621,Z1621⟩,⟨(R u121 Z2529 121),Z6883,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z352 u103 103),Z3575,Z7767,(R Z352 u103 103)⟩,⟨Z1141,(R (R Z4903 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u37 Z1885 37),Z6250,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2771,Z7015,Z2771,Z2771⟩⟩,⟨⟨Z648,Z3875,Z648,Z648⟩,⟨(R u27 Z1367 27),Z5213,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u74 Z2163 74),(R (R Z6429 u21 21) u85 85),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2943 121),Z7297,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z763,Z4546,Z763,Z763⟩,⟨Z1511,Z5507,Z1511,Z1511⟩,⟨(R Z2353 u38 38),Z6725,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3192,Z7434,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3341,(R (R Z7596 u21 21) u85 85),(R u65 Z126 65)⟩,⟨(R u91 Z971 91),(R (R Z4827 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1648,Z6020,Z1648,Z1648⟩,⟨Z2586,Z6927,Z2586,Z2586⟩⟩,⟨⟨(R u74 Z498 74),Z3641,Z7847,(R u74 Z498 74)⟩,⟨(R Z1195 u85 85),Z5085,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1939 101),(R (R Z6298 u21 21) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2810 56),Z7062,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z686,(R (R Z4002 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1391 91),Z5353,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2252 108),Z6472,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2976 121),(R (R Z7330 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z783,Z4670,Z783,Z783⟩,⟨Z1528,Z5696,Z1528,Z1528⟩,⟨Z2401,Z6774,Z2401,Z2401⟩,⟨Z3208,Z7474,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3265,Z7504,(R u1 Z15 1)⟩,⟨(R Z828 u72 72),(R (R Z4762 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1551,Z5805,Z1551,Z1551⟩,⟨Z2449,(R (R Z6812 u21 21) u85 85),Z2449,Z2449⟩⟩,⟨⟨(R Z192 u72 72),Z3433,Z7647,(R Z192 u72 72)⟩,⟨Z1027,(R (R Z4856 u8 8) u72 72),Z1027,Z1027⟩,⟨(R Z1760 u97 97),Z6089,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u52 Z2655 52),Z6956,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u91 Z555 91),Z3743,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1249 u120 120),Z5136,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u121 Z2096 121),Z6353,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2868 56),(R (R Z7099 u21 21) u85 85),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u74 Z714 74),Z4182,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1429 91),Z5410,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2272 108),Z6608,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3100 u116 116),Z7385,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u56 Z3282 56),Z7545,(R u1 Z36 1)⟩,⟨Z908,(R (R Z4783 u8 8) u72 72),Z908,Z908⟩,⟨(R u91 Z1591 91),Z5899,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2475,Z6845,Z2475,Z2475⟩⟩,⟨⟨(R Z296 u72 72),Z3495,Z7742,(R Z296 u72 72)⟩,⟨Z1112,(R (R Z4882 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u52 Z1837 52),Z6150,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u37 Z2708 37),Z6982,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z3835,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R Z1330 u10 10),Z5176,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R (R Z6402 u21 21) u85 85),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 Z2929 57),Z7136,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z749,Z4426,Z749,Z749⟩,⟨(R Z1499 u85 85),Z5471,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2316 101),Z6682,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3172,(R (R Z7412 u21 21) u85 85),Z3172,Z3172⟩⟩⟩,⟨⟨⟨Z88,(R Z3315 u120 120),(R (R Z7578 u21 21) u85 85),Z88⟩,⟨Z929,(R (R Z4802 u8 8) u72 72),Z929,Z929⟩,⟨Z1628,Z5982,Z1628,Z1628⟩,⟨(R u52 Z2544 52),Z6896,(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨(R Z429 u10 10),Z3596,Z7806,(R Z429 u10 10)⟩,⟨(R Z1145 u85 85),Z5067,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1893 101),Z6263,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2796,Z7026,Z2796,Z2796⟩⟩,⟨⟨Z666,Z3881,Z666,Z666⟩,⟨(R u91 Z1378 91),Z5221,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2194 u35 35) u44 44),(R (R Z6438 u21 21) u85 85),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨(R u57 Z2948 57),(R (R Z7307 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z768,Z4582,Z768,Z768⟩,⟨Z1515,Z5586,Z1515,Z1515⟩,⟨Z2371,(R (R Z6735 u21 21) u85 85),Z2371,Z2371⟩,⟨Z3196,Z7442,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z141,Z3353,(R (R Z7610 u21 21) u85 85),Z141⟩,⟨(R u91 Z980 91),(R (R Z4833 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1652,Z6038,Z1652,Z1652⟩,⟨(R Z2590 u116 116),Z6932,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R u74 Z504 74),Z3670,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1199,Z5090,Z1199,Z1199⟩,⟨(R u37 Z1960 37),Z6310,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2821,(R (R Z7069 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R u74 Z698 74),(R (R Z4022 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1396 27),Z5363,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2256 108),Z6494,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2980 121),Z7337,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z796,Z4722,Z796,Z796⟩,⟨Z1533,Z5714,Z1533,Z1533⟩,⟨Z2406,Z6782,Z2406,Z2406⟩,⟨Z3219,Z7480,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u56 Z3269 56),Z7512,(R u65 Z19 65)⟩,⟨(R u1 Z840 1),(R (R Z4767 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1559 27),Z5816,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2462 108),(R (R Z6817 u21 21) u85 85),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3446,Z7664,(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1037 u116 116),(R (R Z4860 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u99 Z1799 99),Z6094,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u56 (R u52 Z2659 52) 56),(R (R Z6961 u21 21) u85 85),(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩⟩,⟨⟨Z565,Z3752,Z565,Z565⟩,⟨(R (R Z1253 u72 72) u120 120),Z5151,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u121 Z2109 121),Z6369,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 (R u52 Z2872 52) 56),(R (R Z7106 u21 21) u85 85),(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨Z721,Z4222,Z721,Z721⟩,⟨Z1457,Z5417,Z1457,Z1457⟩,⟨Z2276,Z6620,Z2276,Z2276⟩,⟨(R u57 Z3118 57),Z7391,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3293,Z7559,(R u1 Z42 1)⟩,⟨Z913,(R (R Z4787 u8 8) u72 72),Z913,Z913⟩,⟨(R u91 Z1598 91),Z5954,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2479 108),Z6860,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R Z321 u8 8),Z3545,Z7747,(R Z321 u8 8)⟩,⟨Z1132,(R (R Z4888 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u108 (R u99 Z1849 99) 108),Z6168,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨(R u101 Z2729 101),Z6996,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u108 Z611 108),Z3859,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u74 Z1347 74),Z5181,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2154 108),(R (R Z6410 u21 21) u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2933 121),Z7165,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z753,Z4502,Z753,Z753⟩,⟨Z1503,Z5480,Z1503,Z1503⟩,⟨Z2325,Z6712,Z2325,Z2325⟩,⟨Z3179,(R (R Z7418 u21 21) u85 85),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3321,(R (R Z7585 u21 21) u85 85),(R u1 Z99 1)⟩,⟨Z933,(R (R Z4806 u8 8) u72 72),Z933,Z933⟩,⟨Z1636,Z5997,Z1636,Z1636⟩,⟨(R u52 Z2555 52),Z6917,(R u52 Z2555 52),(R u52 Z2555 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3615,Z7815,(R u65 Z443 65)⟩,⟨(R Z1170 u21 21),Z5074,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u103 103),Z6273,(R (R u101 (R Z1904 u97 97) 101) u103 103),(R (R u101 (R Z1904 u97 97) 101) u103 103)⟩,⟨(R Z2800 u120 120),Z7034,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z671,Z3886,Z671,Z671⟩,⟨(R u91 Z1382 91),Z5301,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 (R u99 Z2201 99) 108),(R (R Z6442 u21 21) u85 85),(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,⟨(R u57 Z2952 57),Z7318,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z773,Z4614,Z773,Z773⟩,⟨Z1519,Z5596,Z1519,Z1519⟩,⟨Z2378,Z6745,Z2378,Z2378⟩,⟨Z3200,Z7450,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3375,(R (R Z7621 u21 21) u85 85),(R Z163 u8 8)⟩,⟨Z992,(R (R Z4838 u8 8) u72 72),Z992,Z992⟩,⟨Z1656,(R (R Z6050 u21 21) u85 85),Z1656,Z1656⟩,⟨(R Z2620 u35 35),Z6936,(R Z2620 u35 35),(R Z2620 u35 35)⟩⟩,⟨⟨(R u74 Z509 74),Z3692,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1203,Z5100,Z1203,Z1203⟩,⟨(R u37 Z1973 37),Z6325,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7077,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4046 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1401 27),Z5379,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2260 108),Z6523,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7351,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z806,(R (R Z4736 u8 8) u72 72),Z806,Z806⟩,⟨Z1537,Z5750,Z1537,Z1537⟩,⟨(R Z2429 u103 103),Z6788,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3239,Z7487,Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3274,Z7526,(R u65 Z24 65)⟩,⟨(R Z878 u85 85),(R (R Z4771 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1570 27),Z5855,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2466 108),Z6824,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z247,Z3463,Z7679,Z247⟩,⟨(R Z1041 u116 116),(R (R Z4865 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z6114,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R u52 Z2663 52),(R (R Z6968 u21 21) u85 85),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u74 Z593 74),Z3763,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5159,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2134,Z6380,Z2134,Z2134⟩,⟨(R u56 (R u52 Z2878 52) 56),Z7113,(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨Z729,Z4250,Z729,Z729⟩,⟨Z1476,Z5443,Z1476,Z1476⟩,⟨(R u37 Z2291 37),Z6627,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3138 121),(R (R Z7398 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3302,(R (R Z7567 u21 21) u85 85),(R u65 Z64 65)⟩,⟨Z920,(R (R Z4793 u8 8) u72 72),Z920,Z920⟩,⟨Z1616,Z5966,Z1616,Z1616⟩,⟨(R u121 Z2516 121),Z6872,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z343,Z3569,Z7760,Z343⟩,⟨Z1136,(R (R Z4895 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u108 Z1859 108),(R (R Z6241 u21 21) u85 85),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 Z2740 101),Z7010,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z640,Z3866,Z640,Z640⟩,⟨(R u74 Z1353 74),Z5191,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R (R Z6419 u21 21) u85 85),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 Z2938 121),Z7172,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z758,Z4522,Z758,Z758⟩,⟨Z1507,Z5494,Z1507,Z1507⟩,⟨Z2342,Z6719,Z2342,Z2342⟩,⟨Z3184,Z7426,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3331,(R (R Z7591 u21 21) u85 85),(R u65 Z116 65)⟩,⟨(R u27 Z941 27),(R (R Z4812 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1643,Z6006,Z1643,Z1643⟩,⟨Z2574,Z6921,Z2574,Z2574⟩⟩,⟨⟨(R u74 Z491 74),Z3633,Z7836,(R u74 Z491 74)⟩,⟨Z1183,Z5080,Z1183,Z1183⟩,⟨(R u101 Z1935 101),Z6288,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2804,(R (R Z7055 u21 21) u85 85),Z2804,Z2804⟩⟩,⟨⟨Z679,(R (R Z3986 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1387 91),Z5319,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u99 Z2211 99),Z6450,(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u57 Z2956 57),(R (R Z7324 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z777,Z4646,Z777,Z777⟩,⟨Z1524,Z5665,Z1524,Z1524⟩,⟨Z2382,Z6767,Z2382,Z2382⟩,⟨Z3204,Z7463,Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z175,Z3382,(R (R Z7630 u21 21) u85 85),Z175⟩,⟨Z1003,(R (R Z4844 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1712,Z6064,Z1712,Z1712⟩,⟨(R Z2642 u116 116),Z6943,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3710,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1212,Z5115,Z1212,Z1212⟩,⟨(R (R Z2058 u103 103) u120 120),Z6338,(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,⟨(R u56 (R u52 Z2860 52) 56),Z7083,(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨Z706,Z4114,Z706,Z706⟩,⟨(R u91 Z1421 91),Z5385,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2264 108),Z6548,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7360,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z815,(R (R Z4753 u8 8) u72 72),Z815,Z815⟩,⟨Z1541,Z5759,Z1541,Z1541⟩,⟨(R Z2434 u103 103),Z6794,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3252,(R (R Z7491 u21 21) u85 85),Z3252,Z3252⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3262,(R (R Z7499 u21 21) u85 85),(R u1 Z9 1)⟩,⟨(R Z825 u72 72),(R (R Z4759 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1547,Z5780,Z1547,Z1547⟩,⟨Z2443,(R (R Z6807 u21 21) u85 85),Z2443,Z2443⟩⟩,⟨⟨(R Z189 u72 72),Z3401,Z7638,(R Z189 u72 72)⟩,⟨Z1018,(R (R Z4851 u8 8) u72 72),Z1018,Z1018⟩,⟨(R Z1737 u38 38),Z6078,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 (R u52 Z2652 52) 56),Z6949,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3722,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1232,Z5128,Z1232,Z1232⟩,⟨(R u57 Z2067 57),Z6345,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 (R u52 Z2865 52) 56),(R (R Z7095 u21 21) u85 85),(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨Z711,Z4150,Z711,Z711⟩,⟨(R u91 Z1426 91),Z5403,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2269 108),Z6566,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3090 108),Z7375,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 Z3279 56),Z7541,(R u65 Z31 65)⟩,⟨Z904,(R (R Z4778 u8 8) u72 72),Z904,Z904⟩,⟨(R u91 Z1585 91),Z5874,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2472 108),Z6840,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z272 u38 38),Z3475,Z7720,(R Z272 u38 38)⟩,⟨Z1109,(R (R Z4874 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u52 Z1830 52),Z6126,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2671 52),Z6976,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z3816,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5171,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2143 u10 10) u44 44),Z6394,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u57 Z2918 57),Z7131,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z742,Z4310,Z742,Z742⟩,⟨(R Z1495 u85 85),Z5466,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2310 101),Z6666,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3150 121),Z7408,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z3312 u120 120),(R (R Z7575 u21 21) u85 85),(R u74 (R u65 Z69 65) 74)⟩,⟨Z926,(R (R Z4799 u8 8) u72 72),Z926,Z926⟩,⟨Z1622,(R (R Z5978 u21 21) u85 85),Z1622,Z1622⟩,⟨(R u121 Z2532 121),(R (R Z6888 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z406,Z3589,Z7768,Z406⟩,⟨(R Z1142 u85 85),Z5057,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6254,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2778 u38 38),Z7022,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z650,Z3876,Z650,Z650⟩,⟨(R u27 Z1368 27),Z5214,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2170,(R (R Z6430 u21 21) u85 85),Z2170,Z2170⟩,⟨(R u121 Z2945 121),Z7299,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z764,Z4550,Z764,Z764⟩,⟨Z1512,Z5508,Z1512,Z1512⟩,⟨(R Z2354 u38 38),Z6729,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3193,Z7438,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3343,(R (R Z7606 u21 21) u85 85),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u91 Z973 91),(R (R Z4828 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1649,Z6022,Z1649,Z1649⟩,⟨Z2587,Z6929,Z2587,Z2587⟩⟩,⟨⟨(R u74 Z499 74),Z3661,Z7848,(R u74 Z499 74)⟩,⟨(R Z1196 u85 85),Z5086,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1940 101),(R (R Z6300 u21 21) u85 85),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2811 56),Z7063,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z687,(R (R Z4006 u8 8) u72 72),Z687,Z687⟩,⟨(R u91 Z1392 91),Z5354,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2253 108),Z6473,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2977 121),(R (R Z7331 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z784,Z4686,Z784,Z784⟩,⟨Z1529,Z5700,Z1529,Z1529⟩,⟨Z2403,Z6776,Z2403,Z2403⟩,⟨Z3209,Z7476,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u56 Z3266 56),Z7506,(R u1 Z16 1)⟩,⟨(R Z829 u72 72),(R (R Z4763 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1552,Z5808,Z1552,Z1552⟩,⟨Z2450,(R (R Z6813 u21 21) u85 85),Z2450,Z2450⟩⟩,⟨⟨(R Z193 u72 72),Z3437,Z7649,(R Z193 u72 72)⟩,⟨Z1029,(R (R Z4857 u8 8) u72 72),Z1029,Z1029⟩,⟨(R Z1761 u97 97),Z6090,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u52 Z2656 52),Z6957,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u91 Z557 91),Z3746,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5146,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u121 Z2100 121),Z6354,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 Z2869 56),(R (R Z7101 u21 21) u85 85),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u74 Z715 74),Z4186,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1430 91),Z5411,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2273 108),Z6609,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3105,Z7387,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3283,Z7554,(R u1 Z38 1)⟩,⟨Z909,(R (R Z4784 u8 8) u72 72),Z909,Z909⟩,⟨(R u91 Z1592 91),(R (R Z5902 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2476,Z6847,Z2476,Z2476⟩⟩,⟨⟨(R Z297 u72 72),Z3538,Z7743,(R Z297 u72 72)⟩,⟨Z1113,(R (R Z4883 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u99 Z1845 99),Z6158,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u37 Z2712 37),Z6986,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z608,Z3840,Z608,Z608⟩,⟨(R Z1331 u10 10),Z5177,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2148,(R (R Z6404 u21 21) u85 85),Z2148,Z2148⟩,⟨(R u121 Z2930 121),Z7158,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z750,Z4442,Z750,Z750⟩,⟨Z1500,Z5472,Z1500,Z1500⟩,⟨(R u101 Z2317 101),Z6686,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3173,(R (R Z7413 u21 21) u85 85),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3316 u120 120),(R (R Z7580 u21 21) u85 85),(R u1 Z89 1)⟩,⟨Z930,(R (R Z4803 u8 8) u72 72),Z930,Z930⟩,⟨Z1629,Z5985,Z1629,Z1629⟩,⟨Z2548,Z6898,Z2548,Z2548⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3602,Z7807,(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1146 u85 85),Z5070,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1901 101),Z6264,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2797,Z7028,Z2797,Z2797⟩⟩,⟨⟨Z668,Z3882,Z668,Z668⟩,⟨(R u91 Z1379 91),Z5233,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2195 u35 35) u44 44),(R (R Z6439 u21 21) u85 85),(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,⟨(R u57 Z2949 57),Z7308,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z770,Z4586,Z770,Z770⟩,⟨Z1516,Z5587,Z1516,Z1516⟩,⟨Z2374,Z6736,Z2374,Z2374⟩,⟨Z3197,Z7445,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z151,Z3359,(R (R Z7611 u21 21) u85 85),Z151⟩,⟨(R u91 Z982 91),(R (R Z4835 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1653,Z6044,Z1653,Z1653⟩,⟨(R Z2591 u116 116),(R (R Z6933 u21 21) u85 85),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u74 Z506 74),Z3689,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1200 u85 85),Z5091,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1961 37),Z6317,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2843,Z7070,Z2843,Z2843⟩⟩,⟨⟨Z699,(R (R Z4026 u8 8) u72 72),Z699,Z699⟩,⟨(R u27 Z1397 27),Z5375,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2257 108),Z6496,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2981 121),Z7338,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4726,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1534,Z5732,Z1534,Z1534⟩,⟨Z2411,Z6783,Z2411,Z2411⟩,⟨Z3233,Z7481,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3270,Z7519,(R u65 Z20 65)⟩,⟨(R u65 Z859 65),(R (R Z4768 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1564 27),Z5841,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2463,Z6819,Z2463,Z2463⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3449,Z7665,(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1038 u116 116),(R (R Z4861 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u99 Z1800 99),Z6096,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u56 (R u52 Z2660 52) 56),(R (R Z6963 u21 21) u85 85),(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3754,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1254,Z5152,Z1254,Z1254⟩,⟨(R Z2112 u97 97),Z6371,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u56 Z2874 56),Z7107,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z724,Z4226,Z724,Z724⟩,⟨Z1463,Z5431,Z1463,Z1463⟩,⟨(R u37 Z2278 37),Z6623,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3132 121),Z7395,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3294,Z7564,(R u1 Z45 1)⟩,⟨Z914,(R (R Z4788 u8 8) u72 72),Z914,Z914⟩,⟨Z1603,Z5958,Z1603,Z1603⟩,⟨(R u108 Z2480 108),Z6862,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R Z322 u8 8),Z3550,Z7754,(R Z322 u8 8)⟩,⟨Z1133,(R (R Z4889 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u99 Z1851 99),Z6233,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u101 Z2732 101),Z6998,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z618,Z3860,Z618,Z618⟩,⟨(R u74 Z1349 74),Z5184,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2155 108),(R (R Z6412 u21 21) u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2934 121),Z7166,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z754,Z4506,Z754,Z754⟩,⟨Z1504,Z5481,Z1504,Z1504⟩,⟨Z2329,Z6715,Z2329,Z2329⟩,⟨Z3180,(R (R Z7420 u21 21) u85 85),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3322,(R (R Z7586 u21 21) u85 85),(R u1 Z100 1)⟩,⟨Z934,(R (R Z4807 u8 8) u72 72),Z934,Z934⟩,⟨Z1640,Z5998,Z1640,Z1640⟩,⟨(R u52 Z2557 52),Z6918,(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3619,Z7816,(R u65 Z447 65)⟩,⟨Z1180,Z5076,Z1180,Z1180⟩,⟨(R u101 Z1932 101),Z6274,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2801 u120 120),Z7035,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z673,(R (R Z3974 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1383 91),Z5305,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2203 108),(R (R Z6444 u21 21) u85 85),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2953 57),(R (R Z7320 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z774,Z4622,Z774,Z774⟩,⟨Z1520,Z5606,Z1520,Z1520⟩,⟨Z2379,Z6747,Z2379,Z2379⟩,⟨Z3201,Z7451,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3376,(R (R Z7624 u21 21) u85 85),(R Z164 u8 8)⟩,⟨(R u52 Z999 52),(R (R Z4839 u8 8) u72 72),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1657,(R (R Z6052 u21 21) u85 85),Z1657,Z1657⟩,⟨(R u99 Z2632 99),Z6938,(R u99 Z2632 99),(R u99 Z2632 99)⟩⟩,⟨⟨(R u74 Z510 74),Z3696,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u56 Z1205 56),Z5105,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u37 Z1974 37),Z6328,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7079,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u74 Z703 74),Z4078,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1402 27),Z5380,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2261 108),Z6526,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7354,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z807,(R (R Z4740 u8 8) u72 72),Z807,Z807⟩,⟨Z1538,Z5751,Z1538,Z1538⟩,⟨(R Z2430 u103 103),Z6790,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3245,Z7488,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u56 Z3275 56),Z7528,(R u65 Z25 65)⟩,⟨Z883,(R (R Z4772 u8 8) u72 72),Z883,Z883⟩,⟨(R u27 Z1571 27),Z5856,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2467 108),Z6826,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z264,Z3465,Z7680,Z264⟩,⟨Z1095,(R (R Z4866 u8 8) u72 72),Z1095,Z1095⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z6116,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R u56 (R u52 Z2664 52) 56),(R (R Z6969 u21 21) u85 85),(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3784,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5162,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2138 u44 44),Z6381,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u56 Z2879 56),Z7115,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z732,Z4251,Z732,Z732⟩,⟨Z1477,Z5445,Z1477,Z1477⟩,⟨(R u37 Z2294 37),Z6628,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3142 121),Z7399,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3303,(R (R Z7568 u21 21) u85 85),(R u65 Z65 65)⟩,⟨Z921,(R (R Z4794 u8 8) u72 72),Z921,Z921⟩,⟨Z1617,Z5969,Z1617,Z1617⟩,⟨(R u121 Z2519 121),Z6873,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3570,Z7761,(R (R Z348 u72 72) u103 103)⟩,⟨Z1137,(R (R Z4896 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u108 Z1862 108),(R (R Z6242 u21 21) u85 85),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2748 u85 85),Z7011,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z642,Z3868,Z642,Z642⟩,⟨Z1355,Z5192,Z1355,Z1355⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R Z6420 u21 21) u85 85),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2939 121),Z7293,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z759,Z4526,Z759,Z759⟩,⟨Z1508,Z5496,Z1508,Z1508⟩,⟨Z2345,Z6720,Z2345,Z2345⟩,⟨Z3186,Z7428,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3337,(R (R Z7592 u21 21) u85 85),(R u65 Z117 65)⟩,⟨(R u91 Z964 91),(R (R Z4815 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1644,Z6009,Z1644,Z1644⟩,⟨Z2577,Z6922,Z2577,Z2577⟩⟩,⟨⟨(R u74 Z492 74),Z3635,Z7841,(R u74 Z492 74)⟩,⟨Z1184,Z5081,Z1184,Z1184⟩,⟨(R u101 Z1936 101),Z6289,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2805 u120 120),Z7056,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z680,(R (R Z3990 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1388 91),Z5325,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u99 Z2214 99),Z6461,(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u121 Z2973 121),(R (R Z7326 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z778,Z4650,Z778,Z778⟩,⟨Z1525,Z5677,Z1525,Z1525⟩,⟨Z2388,Z6769,Z2388,Z2388⟩,⟨Z3205,Z7465,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z181,Z3384,(R (R Z7631 u21 21) u85 85),Z181⟩,⟨(R u52 Z1005 52),(R (R Z4846 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1726,Z6069,Z1726,Z1726⟩,⟨(R u56 (R u52 Z2648 52) 56),Z6944,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3713,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u56 Z1214 56),Z5116,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R (R Z2059 u72 72) u103 103),Z6339,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u56 Z2861 56),Z7084,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z707,Z4126,Z707,Z707⟩,⟨(R u91 Z1422 91),Z5387,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2265 108),Z6550,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7361,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z816,(R (R Z4755 u8 8) u72 72),Z816,Z816⟩,⟨Z1542,Z5772,Z1542,Z1542⟩,⟨Z2435,Z6798,Z2435,Z2435⟩,⟨Z3257,(R (R Z7493 u21 21) u85 85),Z3257,Z3257⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3263,(R (R Z7500 u21 21) u85 85),(R u1 Z10 1)⟩,⟨Z826,(R (R Z4760 u8 8) u72 72),Z826,Z826⟩,⟨Z1548,Z5786,Z1548,Z1548⟩,⟨Z2444,(R (R Z6808 u21 21) u85 85),Z2444,Z2444⟩⟩,⟨⟨(R Z190 u72 72),Z3403,Z7644,(R Z190 u72 72)⟩,⟨Z1021,(R (R Z4852 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1752,Z6080,Z1752,Z1752⟩,⟨(R u56 (R u52 Z2653 52) 56),Z6951,(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3724,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1238,Z5133,Z1238,Z1238⟩,⟨(R u57 Z2074 57),(R (R Z6349 u21 21) u85 85),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u56 (R u52 Z2866 52) 56),(R (R Z7096 u21 21) u85 85),(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨Z712,Z4154,Z712,Z712⟩,⟨(R u91 Z1427 91),Z5405,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2270 108),Z6568,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u108 Z3094 108),Z7376,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3280,Z7543,(R (R u65 Z34 65) u97 97)⟩,⟨Z906,(R (R Z4781 u8 8) u72 72),Z906,Z906⟩,⟨(R u91 Z1586 91),Z5890,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2473 108),Z6842,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R Z294 u72 72),Z3489,Z7721,(R Z294 u72 72)⟩,⟨Z1110,(R (R Z4876 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1831,Z6130,Z1831,Z1831⟩,⟨Z2700,Z6977,Z2700,Z2700⟩⟩,⟨⟨(R u74 Z605 74),Z3823,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1307,Z5172,Z1307,Z1307⟩,⟨(R u108 Z2144 108),Z6397,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2924 57),Z7132,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z744,Z4314,Z744,Z744⟩,⟨Z1496,Z5467,Z1496,Z1496⟩,⟨(R u101 Z2311 101),Z6670,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3155,Z7409,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3313,(R (R Z7576 u21 21) u85 85),(R u74 (R u65 Z70 65) 74)⟩,⟨Z927,(R (R Z4800 u8 8) u72 72),Z927,Z927⟩,⟨Z1626,(R (R Z5980 u21 21) u85 85),Z1626,Z1626⟩,⟨(R Z2537 u97 97),Z6890,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R u1 Z417 1),Z3591,Z7803,(R u1 Z417 1)⟩,⟨(R Z1143 u85 85),Z5065,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1891 101),Z6261,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2784,Z7024,Z2784,Z2784⟩⟩,⟨⟨Z656,Z3879,Z656,Z656⟩,⟨(R u27 Z1369 27),Z5215,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R (R Z2191 u35 35) u44 44),(R (R Z6432 u21 21) u85 85),(R (R Z2191 u35 35) u44 44),(R (R Z2191 u35 35) u44 44)⟩,⟨Z2946,Z7301,Z2946,Z2946⟩⟩,⟨⟨Z765,Z4562,Z765,Z765⟩,⟨Z1513,Z5556,Z1513,Z1513⟩,⟨(R Z2355 u38 38),Z6730,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3194,Z7439,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3351,(R (R Z7607 u21 21) u85 85),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u91 Z977 91),(R (R Z4831 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1650,Z6028,Z1650,Z1650⟩,⟨(R Z2588 u116 116),Z6930,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R u74 Z501 74),Z3663,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1197 u85 85),Z5087,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1941 101),Z6301,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2813 56),Z7065,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z691,(R (R Z4010 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1393 91),Z5360,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2254 108),Z6484,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2978 121),Z7332,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z787,Z4690,Z787,Z787⟩,⟨Z1530,Z5705,Z1530,Z1530⟩,⟨Z2404,(R (R Z6780 u21 21) u85 85),Z2404,Z2404⟩,⟨Z3210,Z7477,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3267,Z7507,(R u1 Z17 1)⟩,⟨Z830,(R (R Z4765 u8 8) u72 72),Z830,Z830⟩,⟨Z1553,Z5814,Z1553,Z1553⟩,⟨Z2451,(R (R Z6815 u21 21) u85 85),Z2451,Z2451⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3441,Z7661,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1032,(R (R Z4858 u8 8) u72 72),Z1032,Z1032⟩,⟨(R Z1762 u97 97),Z6091,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u52 Z2657 52),(R (R Z6959 u21 21) u85 85),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u91 Z558 91),Z3749,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5148,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u121 Z2102 121),Z6356,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 (R u52 Z2870 52) 56),(R (R Z7104 u21 21) u85 85),(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨(R u74 Z716 74),Z4210,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1446,Z5415,Z1446,Z1446⟩,⟨(R u108 Z2274 108),Z6610,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3106 57),Z7389,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z3284 56),Z7556,(R u1 Z39 1)⟩,⟨Z910,(R (R Z4785 u8 8) u72 72),Z910,Z910⟩,⟨(R u91 Z1596 91),Z5922,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2477,Z6857,Z2477,Z2477⟩⟩,⟨⟨Z298,Z3539,Z7745,Z298⟩,⟨Z1114,(R (R Z4886 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6160,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R u37 Z2714 37),Z6993,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u108 Z609 108),Z3854,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1344,Z5178,Z1344,Z1344⟩,⟨(R u74 Z2150 74),(R (R Z6405 u21 21) u85 85),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2931 121),Z7161,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z751,Z4458,Z751,Z751⟩,⟨Z1501,Z5473,Z1501,Z1501⟩,⟨(R u101 Z2320 101),Z6703,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3174,(R (R Z7415 u21 21) u85 85),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3317,(R (R Z7582 u21 21) u85 85),(R u1 Z90 1)⟩,⟨Z931,(R (R Z4804 u8 8) u72 72),Z931,Z931⟩,⟨Z1634,Z5986,Z1634,Z1634⟩,⟨(R u52 Z2553 52),Z6899,(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3603,Z7809,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1148,Z5072,Z1148,Z1148⟩,⟨(R u101 Z1902 101),Z6269,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2798,Z7029,Z2798,Z2798⟩⟩,⟨⟨Z669,Z3883,Z669,Z669⟩,⟨(R u91 Z1380 91),Z5282,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2197 108),(R (R Z6440 u21 21) u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2950 57),Z7310,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z771,Z4594,Z771,Z771⟩,⟨Z1517,Z5592,Z1517,Z1517⟩,⟨Z2376,Z6737,Z2376,Z2376⟩,⟨Z3198,Z7447,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z161,Z3372,(R (R Z7618 u21 21) u85 85),Z161⟩,⟨Z985,(R (R Z4836 u8 8) u72 72),Z985,Z985⟩,⟨Z1654,Z6046,Z1654,Z1654⟩,⟨Z2592,Z6934,Z2592,Z2592⟩⟩,⟨⟨(R u74 Z507 74),Z3690,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1201,Z5092,Z1201,Z1201⟩,⟨(R u37 Z1962 37),Z6318,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2850,Z7071,Z2850,Z2850⟩⟩,⟨⟨Z700,(R (R Z4038 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1398 27),Z5376,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2258 108),Z6509,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2982 121),Z7347,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4730,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1535,Z5735,Z1535,Z1535⟩,⟨Z2418,Z6785,Z2418,Z2418⟩,⟨Z3234,Z7482,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z3272 56),Z7523,(R u65 Z21 65)⟩,⟨(R u65 Z866 65),(R (R Z4769 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),Z5851,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2464,Z6821,Z2464,Z2464⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3456,Z7673,(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1039 u116 116),(R (R Z4862 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u99 Z1801 99),Z6098,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u52 Z2661 52),(R (R Z6965 u21 21) u85 85),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3756,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5154,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2117,Z6372,Z2117,Z2117⟩,⟨(R u56 (R u52 Z2876 52) 56),Z7108,(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨Z726,Z4242,Z726,Z726⟩,⟨(R Z1469 u21 21),Z5432,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2285 37),Z6625,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3136 121),Z7396,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3297,Z7565,(R u65 Z62 65)⟩,⟨Z916,(R (R Z4789 u8 8) u72 72),Z916,Z916⟩,⟨Z1606,Z5960,Z1606,Z1606⟩,⟨Z2481,Z6869,Z2481,Z2481⟩⟩,⟨⟨(R Z323 u8 8),Z3563,Z7756,(R Z323 u8 8)⟩,⟨Z1134,(R (R Z4891 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u108 (R u99 Z1853 99) 108),Z6237,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R u101 Z2734 101),Z6999,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z621,Z3861,Z621,Z621⟩,⟨(R u74 Z1350 74),Z5185,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R (R Z6417 u21 21) u85 85),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 Z2935 121),Z7170,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z755,Z4514,Z755,Z755⟩,⟨Z1505,Z5487,Z1505,Z1505⟩,⟨Z2336,Z6716,Z2336,Z2336⟩,⟨Z3181,(R (R Z7421 u21 21) u85 85),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3326,(R (R Z7587 u21 21) u85 85),(R Z113 u35 35)⟩,⟨Z935,(R (R Z4810 u8 8) u72 72),Z935,Z935⟩,⟨Z1641,Z6000,Z1641,Z1641⟩,⟨Z2560,(R (R Z6919 u21 21) u85 85),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z450 65),Z3620,Z7817,(R u65 Z450 65)⟩,⟨Z1181,Z5078,Z1181,Z1181⟩,⟨(R u101 Z1933 101),Z6282,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2802 u120 120),Z7036,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z674,(R (R Z3978 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1384 91),Z5312,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 (R u99 Z2205 99) 108),(R (R Z6445 u21 21) u85 85),(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,⟨(R u57 Z2954 57),(R (R Z7321 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z775,Z4638,Z775,Z775⟩,⟨Z1521,Z5610,Z1521,Z1521⟩,⟨Z2380,Z6764,Z2380,Z2380⟩,⟨Z3202,Z7452,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3378,(R (R Z7625 u21 21) u85 85),(R Z166 u8 8)⟩,⟨Z1001,(R (R Z4842 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1658,Z6054,Z1658,Z1658⟩,⟨(R u99 Z2636 99),Z6940,(R u99 Z2636 99),(R u99 Z2636 99)⟩⟩,⟨⟨(R u74 Z511 74),Z3707,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u56 Z1208 56),Z5112,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2011,Z6329,Z2011,Z2011⟩,⟨(R (R Z2857 u103 103) u120 120),Z7080,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u74 Z704 74),Z4094,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1403 27),Z5381,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2262 108),Z6538,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7356,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z809,(R (R Z4751 u8 8) u72 72),Z809,Z809⟩,⟨Z1539,Z5752,Z1539,Z1539⟩,⟨(R Z2432 u103 103),Z6792,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3246,(R (R Z7489 u21 21) u85 85),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3276,Z7529,(R u65 Z26 65)⟩,⟨Z887,(R (R Z4774 u8 8) u72 72),Z887,Z887⟩,⟨(R u27 Z1572 27),Z5866,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2468 108),Z6829,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3469,Z7685,(R (R Z269 u8 8) u38 38)⟩,⟨Z1106,(R (R Z4867 u8 8) u72 72),Z1106,Z1106⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R Z6117 u21 21) u85 85),(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R u56 (R u52 Z2665 52) 56),(R (R Z6970 u21 21) u85 85),(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨Z596,Z3799,Z596,Z596⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5163,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2139 u10 10) u44 44),Z6382,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u57 Z2915 57),Z7122,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z733,Z4254,Z733,Z733⟩,⟨Z1483,Z5452,Z1483,Z1483⟩,⟨(R u37 Z2296 37),Z6654,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3143 121),Z7403,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3306,(R (R Z7570 u21 21) u85 85),(R u74 (R u65 Z66 65) 74)⟩,⟨Z922,(R (R Z4796 u8 8) u72 72),Z922,Z922⟩,⟨Z1618,Z5973,Z1618,Z1618⟩,⟨(R u121 Z2523 121),Z6875,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3572,Z7762,(R (R Z349 u72 72) u103 103)⟩,⟨Z1139,(R (R Z4901 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u37 Z1879 37),Z6245,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2753,Z7013,Z2753,Z2753⟩⟩,⟨⟨Z643,Z3873,Z643,Z643⟩,⟨(R u27 Z1362 27),Z5198,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u74 Z2161 74),(R (R Z6425 u21 21) u85 85),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2941 121),(R (R Z7294 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z760,Z4530,Z760,Z760⟩,⟨Z1509,Z5500,Z1509,Z1509⟩,⟨Z2348,Z6721,Z2348,Z2348⟩,⟨Z3187,Z7429,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3339,(R (R Z7594 u21 21) u85 85),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u91 Z967 91),(R (R Z4825 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1646,Z6010,Z1646,Z1646⟩,⟨Z2584,Z6924,Z2584,Z2584⟩⟩,⟨⟨(R u74 Z495 74),Z3637,Z7842,(R u74 Z495 74)⟩,⟨Z1193,Z5082,Z1193,Z1193⟩,⟨(R u101 Z1937 101),Z6293,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2806,Z7057,Z2806,Z2806⟩⟩,⟨⟨Z681,(R (R Z3994 u8 8) u72 72),Z681,Z681⟩,⟨(R u91 Z1389 91),Z5331,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2250 108),Z6464,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2974 121),(R (R Z7327 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z780,Z4662,Z780,Z780⟩,⟨Z1526,Z5678,Z1526,Z1526⟩,⟨Z2389,Z6771,Z2389,Z2389⟩,⟨Z3206,Z7466,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z183,Z3385,(R (R Z7632 u21 21) u85 85),Z183⟩,⟨(R u52 Z1008 52),(R (R Z4847 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1733 u38 38),Z6070,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2649 52),Z6945,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u27 Z531 27),Z3716,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u56 Z1216 56),Z5124,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z6340,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2862 56),Z7085,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u74 Z708 74),Z4130,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1423 91),Z5388,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2266 108),Z6551,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7371,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z819,(R (R Z4756 u8 8) u72 72),Z819,Z819⟩,⟨Z1544,Z5774,Z1544,Z1544⟩,⟨Z2437,Z6800,Z2437,Z2437⟩,⟨Z3258,(R (R Z7495 u21 21) u85 85),Z3258,Z3258⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34373 ok34373)
