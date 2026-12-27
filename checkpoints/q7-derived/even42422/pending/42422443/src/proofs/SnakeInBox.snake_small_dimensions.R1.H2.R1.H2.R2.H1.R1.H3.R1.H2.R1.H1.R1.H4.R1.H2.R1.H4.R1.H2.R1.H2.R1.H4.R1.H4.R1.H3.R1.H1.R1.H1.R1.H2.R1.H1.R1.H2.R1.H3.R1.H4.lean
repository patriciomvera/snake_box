import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s22670 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 8412526040113757855876) (lf 9127223304) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 96718788228421268288241696) (lf 7231916398394055458848) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1153054011731837104)) (node (node (lf 9740205152082650513412) (lf 1135014320024813612) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304812884133) (lf 1071960072789655603) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302181903) (lf 8707746011679214305340) (lf 5302181903) (lf 5302181903)) (lf 16846250171)) (node (node (lf 5838675991) (lf 125354929586206) (lf 5838675991) (lf 5838675991)) (node (lf 1532083) (lf 6936714436824497684488) (lf 1532083) (lf 1532083)) (lf 136353670561944) (lf 141304224751809)) (node (node (lf 52229017165847) (lf 9150449846254446313516) (lf 52229017165847) (lf 52229017165847)) (node (lf 35738222026797) (lf 8707754992490189996044) (lf 35738222026797) (lf 35738222026797)) (lf 9076870067985174806694) (lf 3309885))) (node (node (node (lf 1335443) (lf 13087801408) (lf 1335443) (lf 1335443)) (node (lf 10920724715757726105608) (lf 1153057303689166860) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 9445602264933595480224) (lf 8707755003485306273824) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1859795)) (node (node (lf 94568470126724) (lf 954870336271843392) (lf 94568470126724) (lf 94568470126724)) (node (lf 7449468943) (lf 1112519964743286878) (lf 7449468943) (lf 7449468943)) (node (lf 16107815112) (lf 130855037943876) (lf 16107815112) (lf 16107815112)) (lf 16980549869)) (node (node (lf 31337759285257) (lf 11677728814) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002857885867424759956) (lf 7305793433487435923464) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 69825498701855) (lf 3260681)) (node (node (lf 8191210140627843072142) (lf 9297969756748374245422) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95509714816837451367415836) (lf 7231916388498450808846) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 13429788193594314407980) (lf 3244363))) (node (node (node (lf 10000343173) (lf 107212585041944) (lf 10000343173) (lf 10000343173)) (node (lf 1342130966160048162) (lf 846764694902824992) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 954873085387358340) (lf 8707709969688055742500) (lf 954873085387358340) (lf 954873085387358340)) (lf 16712114357)) (node (node (lf 1204243) (lf 1144030866671910996) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 6936606350433440595976) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916741) (lf 140753327095916) (lf 14295916741) (lf 14295916741)) (lf 9445881518900173848766)) (node (node (lf 12550660253) (lf 1143997876692320280) (lf 12550660253) (lf 12550660253)) (node (lf 1368215) (lf 9445804897225986129928) (lf 1368215) (lf 1368215)) (lf 6778806307) (lf 3178773)) (node (node (lf 864779649745649816) (lf 9298023803242437673012) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100905906333) (lf 8781370836397368541204) (lf 139100905906333) (lf 139100905906333)) (lf 62129856929839) (lf 3514795))) (node (node (node (lf 4765048839) (lf 878300894658461736) (lf 4765048839) (lf 4765048839)) (node (lf 26941055082509) (lf 16577232932) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512009) (lf 8191237171017337569328) (lf 13490512009) (lf 13490512009)) (lf 1693423836756623476)) (node (node (lf 83418980732527781374738436) (lf 1135033563021803622) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607919) (lf 7231790284410349322248) (lf 132504104607919) (lf 132504104607919)) (lf 14967038151) (lf 70926889525345)) (node (node (lf 12684861589) (lf 9297942731852075089960) (lf 12684861589) (lf 12684861589)) (node (lf 12416622745) (lf 90169349013516) (lf 12416622745) (lf 12416622745)) (lf 134706081079461) (lf 3244331)) (node (node (lf 55528894308389) (lf 806221308240166920) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114341567) (lf 7305793440084505690132) (lf 17114341567) (lf 17114341567)) (lf 9372026984762366017742) (lf 3309935)))) (node (node (node (node (lf 286727) (lf 3383707) (lf 286727) (lf 286727)) (node (lf 11342766243) (lf 1062947927477813256) (lf 11342766243) (lf 11342766243)) (node (lf 106115691323553) (lf 8707655924293503942688) (lf 106115691323553) (lf 106115691323553)) (lf 811059)) (node (node (lf 110512261243017) (lf 1080971124630487086) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877965025444) (lf 13153894451) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1695943) (lf 122058407919676) (lf 1695943) (lf 1695943)) (lf 68727732019261)) (node (node (lf 10268893319) (lf 125355600674856) (lf 10268893319) (lf 10268893319)) (node (lf 33538661720085) (lf 90169080578056) (lf 33538661720085) (lf 33538661720085)) (lf 16980287645) (lf 1157564759124410560)) (node (node (lf 10805829783) (lf 1144008871808598060) (lf 10805829783) (lf 10805829783)) (node (lf 68723570860085) (lf 9445732841830971326476) (lf 68723570860085) (lf 68723570860085)) (lf 893035) (lf 3522881))) (node (node (node (lf 1089541) (lf 1597536) (lf 1089541) (lf 1089541)) (node (lf 97318121824393) (lf 9530433550) (lf 97318121824393) (lf 97318121824393)) (node (lf 581699) (lf 129753110380576) (lf 581699) (lf 581699)) (lf 8389599349)) (node (node (lf 94568470126724) (lf 1080971125838446656) (lf 94568470126724) (lf 94568470126724)) (node (lf 105015240155279) (lf 16577822828) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107603027) (lf 122059079008326) (lf 6107603027) (lf 6107603027)) (lf 9445872513900345131196)) (node (node (lf 88520954929289) (lf 12885688384) (lf 88520954929289) (lf 88520954929289)) (node (lf 93696104730989123072213014) (lf 8781532959386884407304) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 69825364418591) (lf 3244301)) (node (node (lf 35736342732825) (lf 864786792409727022) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399665325) (lf 103363622961166) (lf 103916399665325) (lf 103916399665325)) (lf 139104127639781) (lf 3490133))) (node (node (node (lf 11074117765) (lf 1144021517937393688) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 10737836064) (lf 1417261) (lf 1417261)) (node (lf 98530627489893313900199942) (lf 108862657576996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16443547861)) (node (node (lf 1220755) (lf 1144031966183538774) (lf 1220755) (lf 1220755)) (node (lf 62125695672361) (lf 76974940848136) (lf 62125695672361) (lf 62125695672361)) (lf 2007253) (lf 70927023841393)) (node (node (lf 12483526802) (lf 7084333436405832597532) (lf 12483526802) (lf 12483526802)) (node (lf 4362543157) (lf 81373255860236) (lf 4362543157) (lf 4362543157)) (lf 15504007331) (lf 3375385)) (node (node (lf 105563922071704) (lf 1135012667535917120) (lf 105563922071704) (lf 105563922071704)) (node (lf 4362592315) (lf 90169885884436) (lf 4362592315) (lf 4362592315)) (lf 110620845065368920025317422) (lf 3359079))) (node (node (node (lf 13355786375) (lf 1080971124227833896) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416781) (lf 1112497971423395888) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646729) (lf 8191246178216592326704) (lf 1646729) (lf 1646729)) (lf 17249018101)) (node (node (lf 99516339626131) (lf 1135043458626453624) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607913) (lf 8707529810309797806088) (lf 132504104607913) (lf 132504104607913)) (lf 16711868629) (lf 70926621089857)) (node (node (lf 1548445) (lf 8412499018511429255212) (lf 1548445) (lf 1548445)) (node (lf 16711688377) (lf 8191147079233580695564) (lf 16711688377) (lf 16711688377)) (lf 1099008066820260004) (lf 3211569)) (node (node (lf 88255274378863047984037892) (lf 806232303356608520) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 108861583835156) (lf 12819226783) (lf 12819226783)) (lf 1974385) (lf 3391859)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087473688) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503515811) (lf 1112485874379390988) (lf 15503515811) (lf 15503515811)) (node (lf 106115557171361) (lf 8707709967489032486944) (lf 106115557171361) (lf 106115557171361)) (lf 2056437)) (node (node (lf 7379454317793297612932) (lf 107214464090164) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8707709976289488437388) (lf 1153029268759904324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972615) (lf 8191246189211708604484) (lf 14966972615) (lf 14966972615)) (lf 17249050875)) (node (node (lf 10671546503) (lf 11543511084) (lf 10671546503) (lf 10671546503)) (node (lf 103916265447589) (lf 7305703361494888349704) (lf 103916265447589) (lf 103916265447589)) (lf 2064540) (lf 3252619)) (node (node (lf 88521357582479) (lf 9150666019036560490540) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738221977629) (lf 6051198666989325418510) (lf 35738221977629) (lf 35738221977629)) (lf 15906726115) (lf 3293509))) (node (node (node (lf 4630585349) (lf 16644595832) (lf 4630585349) (lf 4630585349)) (node (lf 101716705222793) (lf 1112485874916261908) (lf 101716705222793) (lf 101716705222793)) (node (lf 1859779) (lf 7231916400593078714404) (lf 1859779) (lf 1859779)) (lf 8389566549)) (node (node (lf 1216014783430647814) (lf 109964249792584) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 131404458745999) (lf 17180917811) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 140750776959046) (lf 14295916691) (lf 14295916691)) (lf 115457138711704186634747966)) (node (node (lf 101715094446217) (lf 139650862661696) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515671) (lf 8707754990291166740488) (lf 1515671) (lf 1515671)) (lf 122609909481630) (lf 3162383)) (node (node (lf 10625756950164884652056) (lf 9150611976940543574062) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021021) (lf 122055320911886) (lf 139100906021021) (lf 139100906021021)) (lf 139104396091565) (lf 3473751))) (node (node (node (lf 13221798021) (lf 878300893987373086) (lf 13221798021) (lf 13221798021)) (node (lf 7315267629) (lf 1062947929088426016) (lf 7315267629) (lf 7315267629)) (node (lf 7896134315035445444742) (lf 129753378816036) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1040503)) (node (node (lf 1220629) (lf 136352529055840) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795126824) (lf 8190993954647226564616) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 14295802005) (lf 70927023808609)) (node (node (lf 33537319477269) (lf 6420241643651337650206) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362543145) (lf 7305631306099873546252) (lf 4362543145) (lf 4362543145)) (lf 64328745918533) (lf 3227941)) (node (node (lf 811043) (lf 9372026963314640552008) (lf 811043) (lf 811043)) (node (lf 4228341807) (lf 8191147083631627206676) (lf 4228341807) (lf 4228341807)) (lf 132507192090799) (lf 3178861))) (node (node (node (lf 13355901063) (lf 878297596391964716) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723149) (lf 11812134960) (lf 59927477723149) (lf 59927477723149)) (node (lf 1486246157188972610) (lf 122057602613296) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 8523849851)) (node (node (lf 6641530511650192507012) (lf 95667712540696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1080969475564880040) (lf 6493974564656153624584) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 16711852233) (lf 116061638510494949099438144)) (node (node (lf 10805813389) (lf 7084360466799689891884) (lf 10805813389) (lf 10805813389)) (node (lf 1531963) (lf 7305757406889440149516) (lf 1531963) (lf 1531963)) (lf 1099008066820014244) (lf 3473717)) (node (node (lf 99517413531813) (lf 882780298319126536) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356260897) (lf 8781650059574266019860) (lf 35738356260897) (lf 35738356260897)) (lf 70926084186161) (lf 3408249)))) (node (node (node (node (lf 1597573) (lf 13087637548) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 999897532962947084) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197630113) (lf 8707745996286051516448) (lf 141300197630113) (lf 141300197630113)) (lf 2023603)) (node (node (lf 147336437276676) (lf 1144021519816441908) (lf 147336437276676) (lf 147336437276676)) (node (lf 26941189316623) (lf 16577511494) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966972559) (lf 9445624786226239815748) (lf 14966972559) (lf 14966972559)) (lf 141304224719085)) (node (node (lf 18143619768341) (lf 139649520484396) (lf 18143619768341) (lf 18143619768341)) (node (lf 134702859460757) (lf 8781442887394336833544) (lf 134702859460757) (lf 134702859460757)) (lf 69825498701915) (lf 3383707)) (node (node (lf 12819095695) (lf 9372080991117006307372) (lf 12819095695) (lf 12819095695)) (node (lf 68723570810925) (lf 6936696425724523053070) (lf 68723570810925) (lf 68723570810925)) (lf 1126030764565946594) (lf 3227975))) (node (node (node (lf 2483200005) (lf 878297595049787416) (lf 2483200005) (lf 2483200005)) (node (lf 828759099802173576) (lf 9933086740) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 11953940559313576148996) (lf 8707655926492527198244) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7852433461)) (node (node (lf 113260302033030) (lf 116561319559252) (lf 113260302033030) (lf 113260302033030)) (node (lf 1071961176731410574) (lf 1153051258992459884) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 46734814781461) (lf 130856782774366) (lf 46734814781461) (lf 46734814781461)) (lf 140203773386943)) (node (node (lf 10805780617) (lf 17046683744) (lf 10805780617) (lf 10805780617)) (node (lf 1466519) (lf 129751499767816) (lf 1466519) (lf 1466519)) (lf 1585337444088922144) (lf 3293455)) (node (node (lf 88521357631641) (lf 9372026949020989390894) (lf 88521357631641) (lf 88521357631641)) (node (lf 139101174472877) (lf 6493974571253223391252) (lf 139101174472877) (lf 139101174472877)) (lf 1135039063399415980) (lf 3318163))) (node (node (node (lf 1543626759) (lf 1116999920575774750) (lf 1543626759) (lf 1543626759)) (node (lf 4094009357) (lf 891802890870874148) (lf 4094009357) (lf 4094009357)) (node (lf 40136939708425) (lf 7231970450385677025328) (lf 40136939708425) (lf 40136939708425)) (lf 2089207)) (node (node (lf 46731190542357) (lf 1117018065000661092) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783085) (lf 5903624711100845686792) (lf 106114751783085) (lf 106114751783085)) (lf 52232641372183) (lf 70927023611969)) (node (node (lf 10805813389) (lf 8412490009113151242280) (lf 10805813389) (lf 10805813389)) (node (lf 8120639529) (lf 6493992581253686394892) (lf 8120639529) (lf 8120639529)) (lf 13134604253569890156580) (lf 3424553)) (node (node (lf 24741763391523) (lf 1135043453861691488) (lf 24741763391523) (lf 24741763391523)) (node (lf 8523341855) (lf 7231970434992514236436) (lf 8523341855) (lf 8523341855)) (lf 140203907735727) (lf 3342701))) (node (node (node (lf 22541666164743) (lf 107213927219244) (lf 22541666164743) (lf 22541666164743)) (node (lf 103915728511117) (lf 12616958003) (lf 103915728511117) (lf 103915728511117)) (node (lf 15705161922) (lf 130853695766576) (lf 15705161922) (lf 15705161922)) (lf 16980599019)) (node (node (lf 7822230220957683957892) (lf 131951865233436) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 483379) (lf 87970057289736) (lf 483379) (lf 483379)) (lf 136353804878024) (lf 141304358969585)) (node (node (lf 12684861589) (lf 9297996777246626889772) (lf 12684861589) (lf 12684861589)) (node (lf 16845873339) (lf 107761535320076) (lf 16845873339) (lf 16845873339)) (lf 1108016365720846534) (lf 3506487)) (node (node (lf 8412526040113757855906) (lf 891787497708085256) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862567473) (lf 9445804903823055896596) (lf 70922862567473) (lf 70922862567473)) (lf 16175194289) (lf 3506553))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 3154452519) (lf 12013600776) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268019740704) (lf 7305703374689027883040) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 958515)) (node (node (lf 9740205152083657170950) (lf 1144021519279570988) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 130303739076749) (lf 1112519962461585468) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 8781532987974186729532) (lf 7449862223) (lf 7449862223)) (lf 1144052860663447738)) (node (node (lf 5838725143) (lf 94569274638376) (lf 5838725143) (lf 5838725143)) (node (lf 1466531) (lf 7231862342004387381256) (lf 1466531) (lf 1466531)) (lf 6376087635) (lf 141304224686273)) (node (node (lf 34636831121423) (lf 9298023798844391161900) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723839311931) (lf 9445624755439914237964) (lf 68723839311931) (lf 68723839311931)) (lf 1925227) (lf 3326269))) (node (node (node (lf 1597587) (lf 13423370312) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218145800) (lf 806241099852414990) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 9445602264933327044768) (lf 8781541979780278698016) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1859763)) (node (node (lf 10470137988) (lf 963877535526600768) (lf 10470137988) (lf 10470137988)) (node (lf 61026049777679) (lf 15838576691) (lf 61026049777679) (lf 61026049777679)) (node (lf 1966286) (lf 140750642741316) (lf 1966286) (lf 1966286)) (lf 139104664527037)) (node (node (lf 10330428900450345598996) (lf 136351119769646) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9002839869819446395028) (lf 8191237149027105013768) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 69825364451415) (lf 3326217)) (node (node (lf 1318945) (lf 7084387489496965791790) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899516968988) (lf 96766553096206) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 13429788191944845590572) (lf 3293515))) (node (node (node (lf 11074084997) (lf 1035935126880305176) (lf 11074084997) (lf 11074084997)) (node (lf 1342130966965370924) (lf 882793492458659872) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1026930679425286276) (lf 107763145932836) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16980549861)) (node (node (lf 1543675923) (lf 117660831187030) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622121) (lf 7231754255613330292744) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916693) (lf 140753461313646) (lf 14295916693) (lf 14295916693)) (lf 9408965512754617893054)) (node (node (lf 102265185861778) (lf 7895918118056491204636) (lf 102265185861778) (lf 102265185861778)) (node (lf 2023591) (lf 78074720927756) (lf 2023591) (lf 2023591)) (lf 15504023779) (lf 3195157)) (node (node (lf 88521290514584) (lf 9298023806540972556346) (lf 88521290514584) (lf 88521290514584)) (node (lf 7084401006900703232156) (lf 6493992585651732906004) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 69826572574823) (lf 3375461))) (node (node (node (lf 9597689991) (lf 878307491728326696) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416805) (lf 1062947929356861476) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646789) (lf 107763951239216) (lf 1646789) (lf 1646789)) (lf 13872528070710259515448)) (node (node (lf 83418980840616371656237074) (lf 1117024662070427760) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 106114751766697) (lf 7305577260705321746440) (lf 106114751766697) (lf 106114751766697)) (lf 14430036119) (lf 70926889525313)) (node (node (lf 1286293) (lf 9371729708147047514152) (lf 1286293) (lf 1286293)) (node (lf 16711622837) (lf 8707601870102859120652) (lf 16711622837) (lf 16711622837)) (lf 130307497435301) (lf 3309867)) (node (node (lf 55528894341157) (lf 1112466082901360648) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 107762072190996) (lf 12819325103) (lf 12819325103)) (lf 8855513644349823500462) (lf 3342703)))) (node (node (node (node (lf 548871) (lf 3408255) (lf 548871) (lf 548871)) (node (lf 11745435815) (lf 1153019920025387016) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744817) (lf 8781442900588476366880) (lf 141300197744817) (lf 141300197744817)) (lf 679987)) (node (node (lf 756688309476966532) (lf 1116999921649516590) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062946280693858444) (lf 13154803780) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1827023) (lf 129754989428796) (lf 1827023) (lf 1827023)) (lf 70926889492541)) (node (node (lf 14429659287) (lf 95669054717996) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025198314593337380) (lf 8781388844198808289288) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 2064596) (lf 1157563659344281792)) (node (node (lf 10805829775) (lf 8486529189186280128556) (lf 10805829775) (lf 10805829775)) (node (lf 68723570860077) (lf 129751768203276) (lf 68723570860077) (lf 68723570860077)) (lf 8255299691) (lf 3178821))) (node (node (node (lf 872488965) (lf 15302418532) (lf 872488965) (lf 872488965)) (node (lf 101716705222821) (lf 16577052686) (lf 101716705222821) (lf 101716705222821)) (node (lf 1614019) (lf 130852622024736) (lf 1614019) (lf 1614019)) (lf 8121131093)) (node (node (lf 1171471) (lf 1116999922857476160) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 15972810803) (lf 131404458762415) (lf 131404458762415)) (node (lf 5704933395) (lf 8781650087062056714310) (lf 5704933395) (lf 5704933395)) (lf 2089087)) (node (node (lf 10805780631) (lf 125357211287616) (lf 10805780631) (lf 10805780631)) (node (lf 1515699) (lf 9445615746041636225032) (lf 1515699) (lf 1515699)) (lf 105785658228184424664121374) (lf 3260685)) (node (node (lf 53330676293661) (lf 8412580084404233699374) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100906021045) (lf 107761669537806) (lf 139100906021045) (lf 139100906021045)) (lf 139104127639725) (lf 3359063))) (node (node (node (lf 13221601413) (lf 878296495806578716) (lf 13221601413) (lf 13221601413)) (node (lf 3288703013) (lf 12013797408) (lf 3288703013) (lf 3288703013)) (node (lf 98531217785703672605851654) (lf 8707755005684329529380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16443547829)) (node (node (lf 14161191059) (lf 125357412614240) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446953) (lf 8781280757807751200776) (lf 62126769446953) (lf 62126769446953)) (lf 1745045) (lf 70927023841377)) (node (node (lf 12483543186) (lf 963856088607408156) (lf 12483543186) (lf 12483543186)) (node (lf 3825639465) (lf 8781316788803793485836) (lf 3825639465) (lf 3825639465)) (lf 8634112179769926238370) (lf 3211553)) (node (node (lf 1335331) (lf 1144019866924875840) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 8781388850795878055956) (lf 4362592303) (lf 4362592303)) (lf 110621361578709332567638062) (lf 3408231))) (node (node (node (lf 10134610055) (lf 1116999921246863400) (lf 10134610055) (lf 10134610055)) (node (lf 33538124849165) (lf 1112511165563125808) (lf 33538124849165) (lf 33538124849165)) (node (lf 745551) (lf 108863462883376) (lf 745551) (lf 745551)) (lf 16712114361)) (node (node (lf 99516339658901) (lf 1144050657881211000) (lf 99516339658901) (lf 99516339658901)) (node (lf 864788446912544936) (lf 8781316786604770230280) (lf 864788446912544936) (lf 864788446912544936)) (lf 16711868617) (lf 70926620958785)) (node (node (lf 88521223348365) (lf 9150368781461153497132) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416524441) (lf 96766418878476) (lf 12416524441) (lf 12416524441)) (lf 1062975421309026468) (lf 3309873)) (node (node (lf 88255274414894044026257412) (lf 720650715156185096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 8707754996888236507156) (lf 17114325167) (lf 17114325167)) (lf 70926084202605) (lf 3506547)))) (node (node (node (node (lf 1106053) (lf 13087506460) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 846775145632071692) (lf 15503581351) (lf 15503581351)) (node (lf 106115557105825) (lf 8781496943784004911136) (lf 106115557105825) (lf 106115557105825)) (lf 2007267)) (node (node (lf 900812294652502150) (lf 1026927929504596020) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1433647) (lf 1153057307447263300) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 108864805060676) (lf 16040714439) (lf 16040714439)) (lf 16980599021)) (node (node (lf 14429708439) (lf 131952938975276) (lf 14429708439) (lf 14429708439)) (node (lf 103916265447573) (lf 8191147077034557440008) (lf 103916265447573) (lf 103916265447573)) (lf 16913170588) (lf 3318163)) (node (node (lf 105014166282383) (lf 9372026947921477763116) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311925) (lf 81373390077966) (lf 68723839311925) (lf 68723839311925)) (lf 16846266603) (lf 3342661))) (node (node (node (lf 1409392645) (lf 16913031292) (lf 1409392645) (lf 1409392645)) (node (lf 828759099802173604) (lf 846758097833058324) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1613893) (lf 7305703376888051138596) (lf 1613893) (lf 1613893)) (lf 8389566517)) (node (node (lf 1216014783430770703) (lf 1080973874818842696) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 855780697969049742) (lf 17181335680) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430134419) (lf 8781713137456840015942) (lf 14430134419) (lf 14430134419)) (lf 115457138711704186634616894)) (node (node (lf 10268876937) (lf 139651399532616) (lf 10268876937) (lf 10268876937)) (node (lf 2023609) (lf 8781541966586139164680) (lf 2023609) (lf 2023609)) (lf 139652943757470) (lf 3211535)) (node (node (lf 10625756967207516225564) (lf 9371972905825460846638) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557138589) (lf 129751902421006) (lf 106115557138589) (lf 106115557138589)) (lf 139104127590573) (lf 3490135))) (node (node (node (lf 1105927) (lf 878304192522305566) (lf 1105927) (lf 1105927)) (node (lf 4094009381) (lf 1112518861070893088) (lf 4094009381) (lf 4094009381)) (node (lf 8486430125394151096454) (lf 130852890460196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 974951)) (node (node (lf 15944596496403) (lf 138551552344160) (lf 15944596496403) (lf 15944596496403)) (node (lf 11216124835161333678124) (lf 78074452492296) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 16443416725) (lf 70927023808577)) (node (node (lf 33537319477261) (lf 864777996316704798) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362543129) (lf 8191075021639542636556) (lf 4362543129) (lf 4362543129)) (lf 59930162274341) (lf 3309861)) (node (node (lf 11208532131) (lf 1117024657037197408) (lf 11208532131) (lf 11208532131)) (node (lf 8523341883) (lf 96766955749396) (lf 8523341883) (lf 8523341883)) (lf 140203907735783) (lf 3195245))) (node (node (node (lf 13356032135) (lf 878300894926897196) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511141) (lf 16577331248) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695939) (lf 8707863098672456384560) (lf 1695939) (lf 1695939)) (lf 8389615675)) (node (node (lf 7822122132367603810436) (lf 125354526933016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1080969475564863656) (lf 6936696422425988169736) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 14295834777) (lf 141304359002361)) (node (node (lf 12684894365) (lf 9297969755648862617644) (lf 12684894365) (lf 12684894365)) (node (lf 8254890043) (lf 103363488743436) (lf 8254890043) (lf 8254890043)) (lf 1892455) (lf 3359031)) (node (node (lf 125905692598437) (lf 882803942382665736) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356162593) (lf 129752305074196) (lf 35738356162593) (lf 35738356162593)) (lf 16175194349) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 13087653934) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 12013633548) (lf 26940786647049) (lf 26940786647049)) (node (lf 7121298999747529801888) (lf 8781532972581023940640) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2056419)) (node (node (lf 147337511018500) (lf 107214866743354) (lf 147337511018500) (lf 147337511018500)) (node (lf 61026184060943) (lf 1153057307581481030) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040714383) (lf 122058944790596) (lf 16040714383) (lf 16040714383)) (lf 17249050869)) (node (node (lf 13745439023113) (lf 98967723868206) (lf 13745439023113) (lf 13745439023113)) (node (lf 134702322458773) (lf 7231970428395444469768) (lf 134702322458773) (lf 134702322458773)) (lf 53332690034719) (lf 3178761)) (node (node (lf 14966579343) (lf 6862999539014284247086) (lf 14966579343) (lf 14966579343)) (node (lf 68723570745373) (lf 87970459942926) (lf 68723570745373) (lf 68723570745373)) (lf 1941613) (lf 3342663))) (node (node (node (lf 4630683653) (lf 878304192119652376) (lf 4630683653) (lf 4630683653)) (node (lf 828759099802157192) (lf 16577101844) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 97926681115941660810297348) (lf 7231970443788607258660) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16980582645)) (node (node (lf 113261375774854) (lf 1080980471888609364) (lf 113261375774854) (lf 113261375774854)) (node (lf 8781505959783715618958) (lf 1153057310131617900) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327135043605) (lf 140752387571806) (lf 64327135043605) (lf 64327135043605)) (lf 9445881521099734106334)) (node (node (lf 12416458905) (lf 139654083887216) (lf 12416458905) (lf 12416458905)) (node (lf 1564839) (lf 130851011411976) (lf 1564839) (lf 1564839)) (lf 1585337444088922144) (lf 3326223)) (node (node (lf 106113677910173) (lf 9298276001523035996206) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472861) (lf 7231844334202947633172) (lf 139101174472861) (lf 139101174472861)) (lf 1135037413930598572) (lf 3375457))) (node (node (node (lf 2617368583) (lf 1144021518340046878) (lf 2617368583) (lf 2617368583)) (node (lf 7315365933) (lf 11006271524) (lf 7315365933) (lf 7315365933)) (node (lf 13490512069) (lf 103365904662576) (lf 13490512069) (lf 13490512069)) (lf 2023655)) (node (node (lf 46732801155093) (lf 1135032463510175844) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849709) (lf 6051198663690790535176) (lf 132503030849709) (lf 132503030849709)) (lf 12618104422856248672278) (lf 70926889590897)) (node (node (lf 12684894365) (lf 9371720700947792756776) (lf 12684894365) (lf 12684894365)) (node (lf 8120639513) (lf 6936714439023520940044) (lf 8120639513) (lf 8120639513)) (lf 130307497681061) (lf 3457321)) (node (node (lf 55528088969251) (lf 1144052852273938528) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575611) (lf 103364025614356) (lf 12953575611) (lf 12953575611)) (lf 131407411994799) (lf 3162479))) (node (node (node (lf 40134926082057) (lf 1026927928967725100) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812916909) (lf 12617932860) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695823) (lf 140749300564016) (lf 1695823) (lf 1695823)) (lf 16980598971)) (node (node (lf 7822230220957885309060) (lf 139648446742556) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 417827) (lf 8707583853505326350344) (lf 417827) (lf 417827)) (lf 117661972889752) (lf 141304358969537)) (node (node (lf 12684861581) (lf 864785692898099244) (lf 12684861581) (lf 12684861581)) (node (lf 1126004373065261234) (lf 8707745985290935238668) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1108016365720846502) (lf 3359035)) (node (node (lf 8412490009117514285188) (lf 891787500996575240) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862567457) (lf 7231862355198526914592) (lf 70922862567457) (lf 70922862567457)) (lf 17248952557) (lf 3539321))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 6912548903) (lf 9127780360) (lf 6912548903) (lf 6912548903)) (node (lf 106115691421873) (lf 8191147090228696973344) (lf 106115691421873) (lf 106115691421873)) (lf 1007699)) (node (node (lf 9740205152083657170948) (lf 878307492130979886) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130304812884109) (lf 891820483057057843) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989263) (lf 108864268189756) (lf 6375989263) (lf 6375989263)) (lf 2072701)) (node (node (lf 84023517438318590189256710) (lf 105564391079976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466515) (lf 7305649318299359805448) (lf 1466515) (lf 1466515)) (lf 8255168603) (lf 141303956250817)) (node (node (lf 52229017165839) (lf 9371810775139363586092) (lf 52229017165839) (lf 52229017165839)) (node (lf 33539064504365) (lf 122055186694156) (lf 33539064504365) (lf 33539064504365)) (lf 7449976939) (lf 3350935))) (node (node (node (lf 1597603) (lf 14228676692) (lf 1597603) (lf 1597603)) (node (lf 97318121824421) (lf 9529876494) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602263833815416992) (lf 9445624766435030515744) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9224480056518695862450)) (node (node (lf 11543879812) (lf 107215269396544) (lf 11543879812) (lf 11543879812)) (node (lf 97318524477583) (lf 15839158380) (lf 97318524477583) (lf 97318524477583)) (node (lf 1966280) (lf 8781713136357328388164) (lf 1966280) (lf 1966280)) (lf 16980549821)) (node (node (lf 84122774184073) (lf 105565196386356) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002857884217955877012) (lf 107761266884616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 52232909938719) (lf 3178765)) (node (node (lf 35736342749213) (lf 9150422825756193669166) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557187757) (lf 8707655914397899292686) (lf 106115557187757) (lf 106115557187757)) (lf 13429788193594314358828) (lf 3342667))) (node (node (node (lf 13221568645) (lf 1116999920173121560) (lf 13221568645) (lf 13221568645)) (node (lf 1342130966965354530) (lf 882793495881351200) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1026937276495052932) (lf 8781532974780047196196) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16980549845)) (node (node (lf 10109185075051545919507) (lf 1117010368419266646) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 62125695688745) (lf 7305541231908302716936) (lf 62125695688745) (lf 62125695688745)) (lf 14295916693) (lf 2105473)) (node (node (lf 10604478610) (lf 711654509474201628) (lf 10604478610) (lf 10604478610)) (node (lf 2023575) (lf 6493920523659648335884) (lf 2023575) (lf 2023575)) (lf 15772459235) (lf 3227925)) (node (node (lf 105563922088092) (lf 1080969471202164800) (lf 105563922088092) (lf 105563922088092)) (node (lf 9298023808194401697964) (lf 7231862348601457147924) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 69826572574767) (lf 3391845))) (node (node (node (lf 10134560903) (lf 107213658783784) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350157) (lf 846773490995847216) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490495625) (lf 8707746005082144538672) (lf 13490495625) (lf 13490495625)) (lf 1693419988264583224)) (node (node (lf 83418980840616371454885892) (lf 1135039060579942512) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132503030833321) (lf 8191020976244990836744) (lf 132503030833321) (lf 132503030833321)) (lf 9076798001593970114710) (lf 70926889394241)) (node (node (lf 12684861581) (lf 7084333445201925619756) (lf 12684861581) (lf 12684861581)) (node (lf 12953526441) (lf 7231916387398939181068) (lf 12953526441) (lf 12953526441)) (lf 134705543946405) (lf 3326251)) (node (node (lf 88253503491431971867082756) (lf 806222407751811080) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325087) (lf 8707745989688981749780) (lf 12819325087) (lf 12819325087)) (lf 9372026984762365821102) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 11342766215) (lf 1153057303420731400) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744801) (lf 7231970441589584003104) (lf 141300197744801) (lf 141300197744801)) (lf 111830139851395718072385586)) (node (node (lf 900803497552822404) (lf 1135014320159031342) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062952877965025420) (lf 13154312260) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1958095) (lf 130854501072956) (lf 1958095) (lf 1958095)) (lf 14020102025499227619388)) (node (node (lf 10671546515) (lf 105564659515436) (lf 10671546515) (lf 10671546515)) (node (lf 93091568025198314593337364) (lf 9445471630853560107016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1736860) (lf 3162371)) (node (node (lf 12819112095) (lf 9150611975841031946284) (lf 12819112095) (lf 12819112095)) (node (lf 68723570860061) (lf 130851279847436) (lf 68723570860061) (lf 68723570860061)) (lf 909419) (lf 3195205))) (node (node (node (lf 1409359877) (lf 15436636262) (lf 1409359877) (lf 1409359877)) (node (lf 97318121808009) (lf 1071955127135223822) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630403) (lf 140748226822176) (lf 1630403) (lf 1630403)) (lf 8121131061)) (node (node (lf 1215997190170861574) (lf 1135014321366990912) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 131403519221903) (lf 15973376110) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 129755660517446) (lf 6107619411) (lf 6107619411)) (lf 70927023726687)) (node (node (lf 10268893321) (lf 136352327729216) (lf 10268893321) (lf 10268893321)) (node (lf 1564857) (lf 8191246156226359771144) (lf 1564857) (lf 1564857)) (lf 140202699579551) (lf 3293453)) (node (node (lf 53330676293657) (lf 9298023799943902789678) (lf 53330676293657) (lf 53330676293657)) (node (lf 103916399599773) (lf 8781532962685419290638) (lf 103916399599773) (lf 103916399599773)) (lf 139104396091621) (lf 3408215))) (node (node (node (lf 11074183301) (lf 1144021518205829148) (lf 11074183301) (lf 11074183301)) (node (lf 4094042157) (lf 10738393120) (lf 4094042157) (lf 4094042157)) (node (lf 98531217821732469624815622) (lf 122056797306916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16443416757)) (node (node (lf 1237139) (lf 126456924258400) (lf 1237139) (lf 1237139)) (node (lf 11215908654132681343016) (lf 9445363544462503018504) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 16443416773) (lf 70927023841345)) (node (node (lf 1286173) (lf 9371909845535072895004) (lf 1286173) (lf 1286173)) (node (lf 3825639449) (lf 6493974566855176880140) (lf 3825639449) (lf 3825639449)) (lf 1876069) (lf 3277089)) (node (node (lf 303139) (lf 9371909869724328706120) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 9445471637450629873684) (lf 4362592287) (lf 4362592287)) (lf 132507192090855) (lf 3424615))) (node (node (node (lf 11208351879) (lf 1135014319756378152) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723173) (lf 11811577904) (lf 59927477723173) (lf 59927477723173)) (node (lf 876623) (lf 8707755012281399296048) (lf 876623) (lf 876623)) (lf 1153058410315284664)) (node (node (lf 117108525703317) (lf 1144052856904466556) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080961229026328744) (lf 9445399573259522048008) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 14430052505) (lf 70926084087873)) (node (node (lf 10805813397) (lf 9371729710346070769708) (lf 10805813397) (lf 10805813397)) (node (lf 16711622825) (lf 8707655913298387664908) (lf 16711622825) (lf 16711622825)) (lf 1099004218327990436) (lf 3375413)) (node (node (lf 88255274414894044227608580) (lf 1112477078017802248) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325151) (lf 8781541973183208931348) (lf 17114325151) (lf 17114325151)) (lf 62129856946225) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 13087522846) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 882803942651101196) (lf 1384489) (lf 1384489)) (node (lf 141300197728417) (lf 8191237162221244547104) (lf 141300197728417) (lf 141300197728417)) (lf 2007251)) (node (node (lf 900812294652502148) (lf 1116999922052169780) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3288719375) (lf 13288128563) (lf 3288719375) (lf 3288719375)) (node (lf 13893165199) (lf 8707755023276515573828) (lf 13893165199) (lf 13893165199)) (lf 139105067180221)) (node (node (lf 14429642887) (lf 136350985551916) (lf 14429642887) (lf 14429642887)) (node (lf 101716973625493) (lf 96766150443016) (lf 101716973625493) (lf 101716973625493)) (lf 1826911) (lf 3326211)) (node (node (lf 122606352326799) (lf 9298276000423524368428) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311917) (lf 6051252710184853962766) (lf 68723839311917) (lf 68723839311917)) (lf 16040943843) (lf 3162439))) (node (node (node (lf 2483134469) (lf 17047249022) (lf 2483134469) (lf 2483134469)) (node (lf 792726454291169416) (lf 9932529684) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 55531042054213) (lf 8191147092427720228900) (lf 55531042054213) (lf 55531042054213)) (lf 7852564565)) (node (node (lf 9961593105864873598982) (lf 1135017070347386952) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1071961176731410598) (lf 17180917879) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 963886882651390098) (lf 9445804931310846591046) (lf 963886882651390098) (lf 963886882651390098)) (lf 115457138711701987074490430)) (node (node (lf 12416393365) (lf 15301640288) (lf 12416393365) (lf 12416393365)) (node (lf 1564851) (lf 122054918258696) (lf 1564851) (lf 1564851)) (lf 139652943691934) (lf 3244303)) (node (node (lf 10625756967207516225560) (lf 9150620984139798331438) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139101174472885) (lf 130851414065166) (lf 139101174472885) (lf 139101174472885)) (lf 1135039063399416036) (lf 3359067))) (node (node (node (lf 1006706695) (lf 878307491057238046) (lf 1006706695) (lf 1006706695)) (node (lf 3020201997) (lf 1153009474127421472) (lf 3020201997) (lf 3020201997)) (node (lf 8486466157489704943750) (lf 140748495257636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 974935)) (node (node (lf 46730922074131) (lf 139651063988320) (lf 46730922074131) (lf 46730922074131)) (node (lf 11216124835161333661736) (lf 8707502788712033533960) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1761367) (lf 70927023743073)) (node (node (lf 33537050976269) (lf 1144001175227203614) (lf 33537050976269) (lf 33537050976269)) (node (lf 8120705081) (lf 87970325725196) (lf 8120705081) (lf 8120705081)) (lf 13134604257418382426180) (lf 3375401)) (node (node (lf 15235063971) (lf 1135039055815114848) (lf 15235063971) (lf 15235063971)) (node (lf 4228243487) (lf 8707655917696434176020) (lf 4228243487) (lf 4228243487)) (lf 132507192058031) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 878307491996762156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390243469) (lf 1071955129416925232) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925327) (lf 8781650074967428808752) (lf 1925327) (lf 1925327)) (lf 8523833403)) (node (node (lf 7822230220957885309074) (lf 139648178307096) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466419) (lf 7231844327605877866504) (lf 1466419) (lf 1466419)) (lf 16711852185) (lf 141304359002353)) (node (node (lf 103914386137229) (lf 9371756731943835041836) (lf 103914386137229) (lf 103914386137229)) (node (lf 8254906427) (lf 8781496932788888633356) (lf 8254906427) (lf 8254906427)) (lf 13208400242012121219110) (lf 3408183)) (node (node (lf 125906229469349) (lf 882780301741817864) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738222010401) (lf 130851816718356) (lf 35738222010401) (lf 35738222010401)) (lf 132507192107185) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 13087703092) (lf 1335431) (lf 1335431)) (node (lf 31339370061833) (lf 16577036300) (lf 31339370061833) (lf 31339370061833)) (node (lf 9445602264933595545776) (lf 9445615759235775758368) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2056403)) (node (node (lf 147337511141389) (lf 1116999922454822970) (lf 147337511141389) (lf 147337511141389)) (node (lf 3154436111) (lf 14899634270) (lf 3154436111) (lf 3154436111)) (node (lf 16107815112) (lf 8781650085962545086532) (lf 16107815112) (lf 16107815112)) (lf 17249050861)) (node (node (lf 18143619768329) (lf 102266258800686) (lf 18143619768329) (lf 18143619768329)) (node (lf 6936804533563976614036) (lf 103363220307976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 69825498701911) (lf 3211529)) (node (node (lf 122606218043535) (lf 7084360467899201519662) (lf 122606218043535) (lf 122606218043535)) (node (lf 95507501207548606221221916) (lf 8707583856803861233678) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 68726792429613) (lf 3162443))) (node (node (node (lf 4630814725) (lf 878307490654584856) (lf 4630814725) (lf 4630814725)) (node (lf 3959808045) (lf 1062947928283119636) (lf 3959808045) (lf 3959808045)) (node (lf 11953940565910645915652) (lf 7305757420083579682852) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16712114405)) (node (node (lf 113261375897743) (lf 1117009268907638868) (lf 113261375897743) (lf 113261375897743)) (node (lf 1071961176664227982) (lf 5460866824533992112136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1531287650685304852) (lf 9445804944504986124382) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 9445881521099734106302)) (node (node (lf 12416393353) (lf 139654620758136) (lf 12416393353) (lf 12416393353)) (node (lf 1564823) (lf 140746616209416) (lf 1564823) (lf 1564823)) (lf 193522637217824) (lf 3358995)) (node (node (lf 106113677910169) (lf 7084387492795500675124) (lf 106113677910169) (lf 106113677910169)) (node (lf 103915996946589) (lf 87970862596116) (lf 103915996946589) (lf 103915996946589)) (lf 1135039063399366828) (lf 3440993))) (node (node (node (lf 4764852231) (lf 878296496611885096) (lf 4764852231) (lf 4764852231)) (node (lf 7315234829) (lf 12013830180) (lf 7315234829) (lf 7315234829)) (node (lf 1646791) (lf 8707709976285125509168) (lf 1646791) (lf 1646791)) (lf 2023639)) (node (node (lf 46732801187861) (lf 1144039662764933220) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783081) (lf 6493920521460625080328) (lf 106114751783081) (lf 106114751783081)) (lf 14967038163) (lf 70926889590881)) (node (node (lf 1319069) (lf 6641611585233067819048) (lf 1319069) (lf 1319069)) (node (lf 12953526453) (lf 7305649320498383061004) (lf 12953526453) (lf 12953526453)) (lf 125909316706469) (lf 3162411)) (node (node (lf 29140078370853) (lf 135802302988339) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 8707709960891962720276) (lf 12953575599) (lf 12953575599)) (lf 140203773485231) (lf 3211631))) (node (node (node (lf 9740061028098481635332) (lf 1035935128222482476) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304007577741) (lf 12617441340) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 7305793462074738245692) (lf 6375989319) (lf 6375989319)) (lf 17114816747)) (node (node (lf 1677910035) (lf 95668115193886) (lf 1677910035) (lf 1677910035)) (node (lf 417811) (lf 8781370829800298774536) (lf 417811) (lf 417811)) (lf 136353804877976) (lf 141304358904001)) (node (node (lf 1302559) (lf 8412580083304722071596) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 8191246158425383026700) (lf 1548349) (lf 1548349)) (lf 1108012517094375590) (lf 3391803)) (node (node (lf 8412526037914533249156) (lf 999873890375589896) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35737953509409) (lf 90170691190816) (lf 35737953509409) (lf 35737953509409)) (lf 16175177905) (lf 3187075))))) (node (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 6912598055) (lf 16577003528) (lf 6912598055) (lf 6912598055)) (node (lf 106115691421857) (lf 96767761055776) (lf 106115691421857) (lf 106115691421857)) (lf 1007667)) (node (node (lf 110512261111941) (lf 107214061436974) (lf 110512261111941) (lf 110512261111941)) (node (lf 846773498580074636) (lf 891820486345408580) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731087) (lf 8781541995173441486908) (lf 7449731087) (lf 7449731087)) (lf 70926889607277)) (node (node (lf 10671562903) (lf 11275075624) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 8191093033839028895752) (lf 1482805) (lf 1482805)) (lf 1558312547588464722) (lf 1157564759124410608)) (node (node (lf 52231030448159) (lf 1135001672419639340) (lf 52231030448159) (lf 52231030448159)) (node (lf 33539064504349) (lf 8781650055176219508748) (lf 33539064504349) (lf 33539064504349)) (lf 8255283307) (lf 3440961))) (node (node (node (lf 873787397950718084) (lf 14362894422) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 92919941079177) (lf 12013649934) (lf 92919941079177) (lf 92919941079177)) (node (lf 565315) (lf 122056528871456) (lf 565315) (lf 565315)) (lf 2007157)) (node (node (lf 11544002701) (lf 1035935129564659776) (lf 11544002701) (lf 11544002701)) (node (lf 131403519221927) (lf 15838666860) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 9445804930211334963268) (lf 5839167571) (lf 5839167571)) (lf 16980484285)) (node (node (lf 10268893333) (lf 105565599039546) (lf 10268893333) (lf 10268893333)) (node (lf 516135) (lf 8707745983091911983112) (lf 516135) (lf 516135)) (lf 69825364451359) (lf 3195149)) (node (node (lf 53328528793625) (lf 9297996778346138517550) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472891) (lf 7231970431693979353102) (lf 139101174472891) (lf 139101174472891)) (lf 139104396091627) (lf 3391829))) (node (node (node (lf 10000375941) (lf 1135014318682636312) (lf 10000375941) (lf 10000375941)) (node (lf 1342130966965370914) (lf 891800691847618592) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 56630687899719) (lf 9445615761434799013924) (lf 56630687899719) (lf 56630687899719)) (lf 16980549813)) (node (node (lf 10134659219) (lf 1135024766928781398) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605737) (lf 8190984947447971807240) (lf 35737416605737) (lf 35737416605737)) (lf 1745093) (lf 70927023841401)) (node (node (lf 12483543196) (lf 9371657643955939688476) (lf 12483543196) (lf 12483543196)) (node (lf 9076653869361316282518) (lf 8191020978444014092300) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15772475619) (lf 3227927)) (node (node (lf 105563922088088) (lf 1116998268757999680) (lf 105563922088088) (lf 105563922088088)) (node (lf 9298023808193998979228) (lf 8191093040436098662420) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 69826438291503) (lf 3457381))) (node (node (node (lf 11208302727) (lf 1026927928699289640) (lf 11208302727) (lf 11208302727)) (node (lf 59927477755949) (lf 891809487940640816) (lf 59927477755949) (lf 59927477755949)) (node (lf 13490495625) (lf 8781532981377116962864) (lf 13490495625) (lf 13490495625)) (lf 1693423836756623416)) (node (node (lf 83418980840616371656237060) (lf 1144046259834699888) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 132504104607917) (lf 81372987424776) (lf 132504104607917) (lf 132504104607917)) (lf 14430150857) (lf 70926621089889)) (node (node (lf 1286285) (lf 7379481350381815316524) (lf 1286285) (lf 1286285)) (node (lf 12953526425) (lf 7305703363693911605260) (lf 12953526425) (lf 12953526425)) (lf 1099008066820260036) (lf 3178801)) (node (node (lf 88255274414894044227608610) (lf 720650710592782344) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325179) (lf 8781532965983954173972) (lf 17114325179) (lf 17114325179)) (lf 9372022478413690945710) (lf 3359091)))) (node (node (node (node (lf 548899) (lf 3309953) (lf 548899) (lf 548899)) (node (lf 15503532199) (lf 806234502648332300) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171377) (lf 103364830920736) (lf 106115557171377) (lf 106115557171377)) (lf 2023669)) (node (node (lf 900812293645844612) (lf 963877534721294388) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1062952877763625100) (lf 16577495108) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695887) (lf 140750105870396) (lf 1695887) (lf 1695887)) (lf 141304224768237)) (node (node (lf 14429642899) (lf 109962706092076) (lf 14429642899) (lf 14429642899)) (node (lf 93091568007182266614972436) (lf 7231916385199915925512) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 16913170588) (lf 3227907)) (node (node (lf 14966595743) (lf 9371972904725949218860) (lf 14966595743) (lf 14966595743)) (node (lf 35738221977645) (lf 140746884644876) (lf 35738221977645) (lf 35738221977645)) (lf 16040960235) (lf 3227973))) (node (node (node (lf 2483101701) (lf 16107724912) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 720657307662549012) (lf 101716168319113) (lf 101716168319113)) (node (lf 1728707) (lf 9445804910420125663264) (lf 1728707) (lf 1728707)) (lf 8389566565)) (node (node (lf 1216014782356905990) (lf 1144021520621748288) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 131403384938639) (lf 16577839214) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 130855172161606) (lf 14430150867) (lf 14430150867)) (lf 115457138711704186634747998)) (node (node (lf 10805780629) (lf 138551351017536) (lf 10805780629) (lf 10805780629)) (node (lf 1515687) (lf 108860778528776) (lf 1515687) (lf 1515687)) (lf 139652943757518) (lf 3326221)) (node (node (lf 10625612834976808796184) (lf 1080959575597514798) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100906021037) (lf 108861181181966) (lf 139100906021037) (lf 139100906021037)) (lf 132507057823917) (lf 3424599))) (node (node (node (lf 13221666949) (lf 878297595452440606) (lf 13221666949) (lf 13221666949)) (node (lf 3288702989) (lf 16577200160) (lf 3288702989) (lf 3288702989)) (node (lf 8486466157489772093634) (lf 8781650068370359042084) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 991351)) (node (node (lf 1728659) (lf 131954482479200) (lf 1728659) (lf 1728659)) (node (lf 91882494649641645491191848) (lf 7231763262812585050120) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 16443416725) (lf 70927023808625)) (node (node (lf 18143888187405) (lf 1144000075715575836) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120639541) (lf 7231844329804901122060) (lf 8120639541) (lf 8120639541)) (lf 59930162520133) (lf 3195173)) (node (node (lf 319523) (lf 1144024264971386952) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 7231916391796985692180) (lf 8523358271) (lf 8523358271)) (lf 140203907735787) (lf 3457383))) (node (node (node (lf 13355835527) (lf 1144021519011135528) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 12013928496) (lf 59926403915789) (lf 59926403915789)) (node (lf 876635) (lf 8781541988576371720240) (lf 876635) (lf 876635)) (lf 2056315)) (node (node (lf 117110136316053) (lf 92369177608216) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080969475564880044) (lf 6051252706886319079432) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 16711868569) (lf 116061638510497148122693696)) (node (node (lf 103914654638221) (lf 6862999537914772619308) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622809) (lf 7231970430594467725324) (lf 16711622809) (lf 16711622809)) (lf 9003074083391570215076) (lf 3391797)) (node (node (lf 99517413499043) (lf 846775145363636232) (lf 99517413499043) (lf 99517413499043)) (node (lf 1581121) (lf 122055723565076) (lf 1581121) (lf 1581121)) (lf 70926084202545) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 13087604776) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 891811141905858572) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115288670369) (lf 107762877497376) (lf 106115288670369) (lf 106115288670369)) (lf 2007219)) (node (node (lf 1155085) (lf 1135014320561684532) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 13289021510) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 8781541999571487998020) (lf 16040845519) (lf 16040845519)) (lf 16980598973)) (node (node (lf 1253401) (lf 138550008840236) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 8707655911099364409352) (lf 103915996881045) (lf 103915996881045)) (lf 53332690034775) (lf 3547567)) (node (node (lf 10671546511) (lf 9372062976718496792620) (lf 10671546511) (lf 10671546511)) (node (lf 68723839311901) (lf 6493974567954688507918) (lf 68723839311901) (lf 68723839311901)) (lf 16846282987) (lf 3211591))) (node (node (node (lf 4630618117) (lf 878288798956634136) (lf 4630618117) (lf 4630618117)) (node (lf 828755251310133384) (lf 12013699092) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 11953868501719538221060) (lf 96768029491236) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 7852564533)) (node (node (lf 95668115988614) (lf 1144024269602144328) (lf 95668115988614) (lf 95668115988614)) (node (lf 1071953480082833550) (lf 17181892736) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1744981) (lf 129757271130206) (lf 1744981) (lf 1744981)) (lf 141304358887647)) (node (node (lf 101715631349897) (lf 16643981408) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466535) (lf 8781650052977196253192) (lf 1466535) (lf 1466535)) (lf 70925010329633) (lf 3260687)) (node (node (lf 10625756967207516209176) (lf 9298194936729743179822) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557073053) (lf 140747018862606) (lf 106115557073053) (lf 106115557073053)) (lf 1080994218402152620) (lf 3277151))) (node (node (node (lf 4764803079) (lf 107212987695134) (lf 4764803079) (lf 4764803079)) (node (lf 7315234853) (lf 882803944261713956) (lf 7315234853) (lf 7315234853)) (node (lf 1646665) (lf 9445804912619148918820) (lf 1646665) (lf 1646665)) (lf 2040055)) (node (node (lf 29139004497941) (lf 1080989267981631588) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524526761) (lf 8781289765007005958152) (lf 97318524526761) (lf 97318524526761)) (lf 52232641470535) (lf 70927023743041)) (node (node (lf 10805813397) (lf 6420241649148895789096) (lf 10805813397) (lf 10805813397)) (node (lf 3825541145) (lf 9445453618654073847820) (lf 3825541145) (lf 3825541145)) (lf 13134604257418382426148) (lf 3408169)) (node (node (lf 1351717) (lf 1144046255204073568) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 8781442893991406600212) (lf 8523341871) (lf 8523341871)) (lf 140203907735759) (lf 3309933))) (node (node (node (lf 1122313) (lf 963877534184423468) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 999902477677985843) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925315) (lf 129754184122416) (lf 1925315) (lf 1925315)) (lf 17114833147)) (node (node (lf 7822230218758660702340) (lf 10469769244) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 434227) (lf 7305631303900850290696) (lf 434227) (lf 434227)) (lf 16711753881) (lf 141304359002305)) (node (node (lf 10537312397) (lf 7084387488397454164012) (lf 10537312397) (lf 10537312397)) (node (lf 11585104751533025091634) (lf 7305793435686459179020) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 13208400238163494748198) (lf 3473719)) (node (node (lf 6641602578041397330052) (lf 1112496869227397128) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738221944865) (lf 140747421515796) (lf 35738221944865) (lf 35738221944865)) (lf 17248952559) (lf 3473785)))) (node (node (node (node (lf 1597575) (lf 13087752250) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218145828) (lf 1062947927746248716) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 9445602264933595545760) (lf 108862389141536) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 2056371)) (node (node (lf 1206988891270258692) (lf 1144021520219095098) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 4228243471) (lf 16577708126) (lf 4228243471) (lf 4228243471)) (node (lf 1687752) (lf 129755526299716) (lf 1687752) (lf 1687752)) (lf 17249050813)) (node (node (lf 18143619751945) (lf 105564793733166) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002857885867424759972) (lf 8781496930589865377800) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 53332690001951) (lf 3227913)) (node (node (lf 122608365592719) (lf 9150395804158429397038) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714830349899919622172) (lf 90169483231246) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 13429734148749317144620) (lf 3195211))) (node (node (node (lf 9463472261) (lf 963877532842246168) (lf 9463472261) (lf 9463472261)) (node (lf 1342104577880981538) (lf 1153057304226037780) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1026937276696404162) (lf 103365099356196) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16712114389)) (node (node (lf 927837191354310790) (lf 1135023667417153620) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1450033) (lf 6051162634893771505672) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 130857722298476) (lf 1745107) (lf 1745107)) (lf 9445881521099733975230)) (node (node (lf 6789122479188201341064) (lf 139654889193596) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2023615) (lf 8781713103371979554824) (lf 2023615) (lf 2023615)) (lf 6913040483) (lf 3391763)) (node (node (lf 106113677893785) (lf 9297996781644673400884) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905971869) (lf 8707583860102396117012) (lf 139100905971869) (lf 139100905971869)) (lf 1957999) (lf 3490145))) (node (node (node (lf 4764917767) (lf 878297596123529256) (lf 4764917767) (lf 4764917767)) (node (lf 33538393350181) (lf 11006828580) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512009) (lf 7305793455477668479024) (lf 13490512009) (lf 13490512009)) (lf 2039929)) (node (node (lf 83417800140907063963435012) (lf 1117019164512288870) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030849705) (lf 6936642379230459625480) (lf 132503030849705) (lf 132503030849705)) (lf 14430134471) (lf 70926889590849)) (node (node (lf 10537312397) (lf 9150368779262130241576) (lf 10537312397) (lf 10537312397)) (node (lf 12416622761) (lf 8191093036038052151308) (lf 12416622761) (lf 12416622761)) (lf 134706081079493) (lf 3195179)) (node (node (lf 55528357437477) (lf 135802974158899) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575583) (lf 8781496937186935144468) (lf 12953575583) (lf 12953575583)) (lf 140203773255855) (lf 3285391))) (node (node (node (lf 9740205143286557491204) (lf 1116999921515298860) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915460010125) (lf 16577429564) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 107764756545596) (lf 7449731143) (lf 7449731143)) (lf 17114816699)) (node (node (lf 2080579607) (lf 10603986974) (lf 2080579607) (lf 2080579607)) (node (lf 1482931) (lf 9445453616455050592264) (lf 1482931) (lf 1482931)) (lf 136353804779672) (lf 141304224751857)) (node (node (lf 18144022421519) (lf 8855301941074556616748) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026805) (lf 108861046964236) (lf 35738222026805) (lf 35738222026805)) (lf 1108016365720617126) (lf 3195197)) (node (node (lf 8412526040113556504708) (lf 999873892053663752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862469153) (lf 8781388857392947822624) (lf 70922862469153) (lf 70922862469153)) (lf 17248952497) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p22670 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12446ac4e33854a0d1a3f0c7b90fc138c635685ca9b1b12646c64441808a10ac2638467088138be20b80649c5b01340fd4e2b80ba10a438e87330f2e01fc04080af0162112408083d5040633a2714c03704de154c3884e258e3a1ccc03f80af022e05f40e1406580ca3892713c40905560bc2712c067068d388e2c285ca99d3366403f835719d134b6696821e9c4334642cf4e1f82e2371204ac4b70129387603f87238f0a1c8a04ac4d5022e13ea049c0930026025270dc42b098e0144220420180ae36620fcc201002e07e2157c06d055e02ea70cc197068d385e01080f69c2b20343f986609c2710ac2204e118336377a707c71d0e4f1ffc3934e0d885e11e2705c5d70bb2007c66a4e09885601442214e0787fe323a702c8a5115e1b444554ded831602e26efcded028936fe0ac8dbe8ebb377c3ae4d0b9a160b4a701cdc90a2138061ef8e010341378e6f1813e9263059c286492d926224a4368892c9b9b02e405e801f1b993806198841a9bff132c2854dfd8c4a375c21884789bf71d340d74df987ee0b4a6fbc139038d1fd609d81c68f9b1fd43e647e98fd218326fac0c901f137ce00d814a9be300740fd4def829637b600d80b89bd71aa46f4c67b0291379e0a4831f8c8a0c7a6f2c01f08f11d0e25b8512810b1ffc3a14083810a00040414de3867a106a3a2c7ed0e8937863f987bc9bbf1ff43c547af8fea1eba6eec20b05690dee180837a9bb7059c2884dd988f2375e2cb85950c4937561fb81b29ba71a146e8c15d0a21373e08b80f28d731ae429a4dcd8ba211e26e5c0c90291372633d837a9b8f10c43124dc5807e028a6e1c167028d1dfe3ff877e9b83341c3e84dbf8146029c02482889b7b059c0514dbb885611946c44db9833602e26dbc457093d36d60cd8d269703099c1328b808e5f1e143974db3898e14323a6c7df0e9936c63b482d29b5f1d743fe87669b5b1f343fa880c9b5719143544da98172004c6d24da780c602e26d2c1710145368e015809a9b43197432c852e9b3f0cdc311857a9b3b05cc0e44d9b831e14c26ccc02b0101365e0cd85349b2b1adc29a4d939b1e026a6c8c3050606009a6c7ccd70b4119a633486248e171c2c2ec87088ed71ee43b54d8d832a14c26b3c0371acd362e00a80a89b13013c26884409b0f00cc0a780989b0b06440c983469b07081466247d78f721f5a35fc4750a61175e2eb85cf08f10ea632c86be863f0ebc33d86a883df0c041d48321063e01340f78d818192009a6bfc36d047103ae17f80eb06c20c826bec5f7094535ee03f87318e621ff438d47a58f4a11c238fc7ed0e3d350e25b850a900f350c40347d38ffe1f4a6bcc2a118f135de27f84fb0df235d631f866c9ae70f8437e842286ef0be41bb4d719012201a6b7c33d084535b66b2809a9ad71ccc3c6c7ff0f19359e6b380989ad3132c2864d67886e359639787850f25358e3cc87ed0e693586099808c9abf036c186477b90121dea333c64f0ccd3576107857c85670f7410582dd056534ce32b8d329ab711a424f4d5989c214c26abc4690471355625f86249aa70f7c2114d518cae0db46994d398c8634e26a7c33b065a08e26a6c36507c20ba420e466d8cae0db43364d4b8cae19b26a4c0ef0a191eae6a187aa99d3087c1948ce90ea90c3617b830c9a8f196433b86ba8f4f20143d34d4585fe0ed41ae86470641350e40487ee8eb71f943ad47878f0e1fce3fa87f29a8330dc61f826516c10c9617f83249a7f19dc3544d3d8eb61f943fb4d3b85fe0d741904d398b5a1aa23c4c76f0fe11d2e39387ff0e951c5e38b87888f631ec43e7c7e50f9d150e32b863d0a860cbc33647e78cae19041b1866c8e331c643f3860c8a87150c2be476f900a1dba3b9c7190ee60ca23acc7870fea1d623e4c8090f9134de091832919d21d2269ac2130baa15fa699c63b0cd934c618086590cfe1892697c2ff063d0c8e17f83229873095412b8b6c96b330e412e8b589a5b1f2440487549a5709742c485a09a5320243d542b98cee1af215bc2b706760ae218ec2ff063915c630d85688ad7196c10885490af510962b586130ae11086212832d0841349e06481449a4b012c05146498c92159a691c36b047105ae0b58d21808e028a68fc4e108a134761418d1b8092029268cc7d50f1f1fb43c74d178676107268ac04702ee028a689c04b0885114e21684529a23012c0524d0f84ea029211dc20f0afd08d611a832f047534361688d0b8e4e1ffc3b44d09817202ec047808d02260fa41b58ccc9a0f1ff43ae471181361ca4388878f08713416213855308711d8e2138553007a10e2389c7130ec5340e2c784789a0317f42514cff807a109c21c81eb19fb1e443a9c7b90ea533ee246848f05791d7e3ff875e99f30a6c0584cf78162336666c875e99eb123c2504cf3807a086c22c8057010133c62c6829704811e563fe879499df17b42cf4ced8b12167a675c3290eda33a6404877299cf08b40474ce58eba1ff43924ce380ba02c2670c48d0941337e058846d88da090266ec72519b71ff4398412982520d1a66cc7ff0e65335e3eb87b90e591d463f6875099ab123c05d4cd388ea127a668c6310d191efe3e087be999f129c26d4ccd8cb6083c1a34ccb893602fa664c2130b01042e272810b0a01331e29f855680e301c422a4cc58a7e15d2330c64f0cc1) (q (ReplayFast.packedGroup 6 0x16f42db86791cf53c2638787289e0f12640ca80b89e0b063c0e24f0399ba394a780c6b7092e14ba38ac7150e793bfe02b8e6f805639ba77ec69d0a1507a60e681e89df712642984ef98056167c77bccd701353bd6019809a9de7336c3b34ef1890a06140594493885a124a3aec03d0eba3412777c78d086d35ae018848108b2367c6b58438818f031c1a34eed80120202679c459006233ca67eccfd03d138de10a82ec833b067405c4cf399e6154c71b4eeb807a154c21e4ee98b121d1a6ecc05d090202ba6e7c031086e01fc25b8dce8927124c6ec4ee7853602ca772c58904a20902771c2951dc316241204edf82923a440a24d438d0a350a3f6c49500d2114c3f684509dbb01a421684610f8133e62438cf89db70d3c3274ed98542338a76bc34105693b562a384549d6f3adc0a24ed38a22143432286790c493b4628684b7086d19fe33f83e70d793b3e1f281489c8b0a847224ecd8e661f4c6774ecb82fa02ca764c5c90fc21ce2763c55319df1614677412d827a04b41a34ec58e4e361a719c0b91c6602ea761c36106413b06740809e9d7f008406081fd060e037a75ec19d033e0d1a719c3e91c653aee021806319cd3ae60b18dca9d6f066475ac47902921a041bd4eb18e3a1c9c2684e6f829e39bc745444d8896113423e84da9c33066470c47a981923ac4693460d8f521832759ce7d08f13ac60a481991d2934b61028d2d0f893abe25384db097a1e9c3d64ead81963a7209acccf0295049e09a8127068d3aae66c80b29d1310b47444ea99d4606c4753c74d0e6d3a96021808c9d4712140c280ae9d43032402084cb026603ca74fc3e506f53a7626e84b49d3702bc66e80989d331a8426985129d2f163c71f4e958f72144a749c51302923a461f287b89d1f015403f4e8d9d020262745c11f00fd337e14a81cd19bd3a262c78e349d0f39fc6714e8581e219340794e83832a12646d34dc989363722740cd65087139fe3998727013539f62c98e7b8b221892192c64b064939e612a85658b1a07342b24e2d8c4a164c23c4e098ac6382207dce2d064103d607d801501e939de34986249ceb16d4739c6a11c1b1a4c70686249ce30f8c3dc4e6f9c1e02626cac58f04ee3652736c26119e6383c6d14e6b8e4a336c72b4e6999ba338a733c4670119399634e85b490071cb4392871319b6200a731c0090161398601a81cd013e33946784e5f9cae1ccc393809c9cbb09f4688444580a2158c2224e5b99ba027a72cc3e70cfe1b0a72bc29519c539562368d7c9ca7121c1508d7c9ca311d42db473f8f9e1cfa727cd85017202f403582a9068d389e05c806b068d37362c78d958bea16da266c4871b9904de2c98591098213343124129808617d411682ed1c4e0bcc1538d95026e04a2726c449086e1e543c54275801202b2050c04904ea0282725c553039a168c6e082409c93336c0574e47831a1ff40a44e45816a33641204e4380360232720c1cd048138fe24b84789c7b01a4013477789c2113a007c295001e1ccc058400f8ebe162414a8777001e090271bce370871342614a8cf71a1138be22c84369c5304e40494e039c060902708c0650115380e3b287a49b9b015467c47cb8f461f2a2b2c2a1048115762ae85650c4913460158098809f013c26884449b930ab405d4d9f80aa02ba6cace2f0115360e1348da29afb01540584d1f892a01bc05f4d098b120a541214ce98a6a333e33f83e706f5331614d8ce2901f161414d85ca845308a411883469013125403780b88feb105c3fa480580aa1c9466d80b0900702c400482408fff00ac67447fd8602380a3f6c0631a111c4601b87108217197408547eb893637323f4c4271c511f962468d7c8fb7125c6be47c7892e365235cc4970d711f163298d828f83124468f46b38ca633122bbc6530aed15d63298574886f109c21b443b884e10ea21ec427087910e6213843889b7195426d46638caa333a327c64f0cc5199632786648ca3194435946b58ca21ad2357c6510d5d1ac632886b0889b10a4226444b8852112a185c2f706150c3e17b830e889310a422447b9860237223c2c4991c2100463c280108f071e143c147658f0a1d9239dc7850e751dde3ff87768e9f1ffc3a747b38f821eca3d4c7c10f511ed63f287c68f4720143f44715900a1c523d0c80510051e7e40287c48efb20143be45079012141a062c80901891e763dc880e8f031ee43c041058fda0412387c7ed0e1d1e663f687988e8f1ff43a3470d8ffa1c323bcc7fd0fb518363f5860c8a0f1ed428344718f4211c23bbc79f08e11dd63d184708e8f1e7423843298ef20ca239fc77706511cf63ba8328820b1d1c08240c58e7a031238ac73f0189004638a80108e1f1c3c008470d8e1a0042671c48119c5110e02284429abb196c6ae42b98cb20ae269ac65b1a69353637e8d4c8477196c11d4455885a1152227c42d089d01c621680708d77196435d46c38cb21b0a35ec6590d7912d621784b48d831964360432185fe0c822bec65b0af9332632d8cc88b03196c2c045798cb615e22bdc65b0af515fe32d857e88a310b4228454b8862152a21fc42b087d11162158444888710ac22144e58cba1392157c49b055d186630c8d9e9b1310ac6c44e3b891e369a71cc6ff1aa1344e2158d128fbf12dc28647b78fbe1eda71bc78d0e3938d624984789ab3) (ReplayFast.packedGroup 6 0x3a860b18ea0a07b041c0d0503b8916340281cc4b720453cce01b8f3319ca3e8a81bc3ff05a540d62f685c8a05b1cb43a9902c8b83170405850338542091a812c2652049192e32585669e130bf417d80371e123cb27fcc0431ff140c60c68409038940be09c8fb69f6301347d8502d85f60bdc01a81ea9e670be417d82951e6540ae7cf8f951e5940a62138d66a04f058c693444388ca110a812c2f905ee054c1fb839c9d8f098c763502382d2144a810c18f02b6051280fc5fd0941339e0218ce6a03b1224228501b892211e23a8c7510ec1406602a8e24a02f01547514dcf82c6373a400c71910021a3280ac4791b8f10bc6e34eb782ce123c0518e93802a006475b413b82ee0324749813aa027118c6894e37852638da808c5f919c1403e2a6843ea01b05746d94cfd99fa10e2805c21b049601540178cdf01013ce622c8f38a013012c2638e12a00f117427084faa00b118c6c45003890a02ba66fc71b19b61c743af8cde88db0a542368faaa003122c2514ec380c63722754c1851d511e261d78e708bbf40043c48eda828703240a145dd8bba177c23c464d8a3e3e32077c64d01de3b0a3bdc72d01351db63bd876ca00318b41854fff86ba191c6974ffd8ef60dda7fdc1731fdd3fe611681fa9fef19cc1bb4ff587d61b027f9c6cd1c9319c432844d19c921342755c4871d5615927e0c4871f811e1e31487869fe30154784809a9fdf1a7c28846758cea1942758c02b00aa3ac404049778bea25da7f6c54d1d1939563928cdb0e5a1c4c72a440386a2100c10f4feb86c619046974fe98bf2128a725c2570b1a0a847254fe78d4e16e27f2c25d013d397e1278e5e88e31e3c2384fe39052009a6f1c367037e378a7f0c45d094935860208d609fbf02cc7eecef305a53f6e0bd85109fb30b441a882d28153059c0544fd7839a33c27eac6a50c493f4e24585349f9f133414d8fce9fa33eac7e7cef305a13f363128dd7086238fa7e5c04904fe02922f3c4770bcd3f260cc80c91d693c8e2c68f229b5312646d44fc78e0607226d4c1951b510c761b0831c8eef12443bb4fc19f8202c27c3c4e11f0d3f1600a81489f8701640bf80ae9e1704cc0494c819e1601fa5bdcb7b04b232026fac04d09960c5c6fa4df1802637c27e0c7390fc2172a3f1c01d0ad6114a3b2c7650fc53efe244845f00d2114a7dec06319a93eee01f80a49f73336c7294fb7882636727dac713048906260b38dc4819b03340c481449f670d7c18e4fb1862e07da7d7c1611b693eb611381d303ed3eae14a80b09f5308b41794fa78ac2156c3124fa5840a14fc2bb4d9f8306367a7a6c4811e993e8e127809a9f430a140534f9189123e427cfc037086d3e7629f85870f961aca7a6c79519b6017479c80af09aa3d3278bcf170d653e6e2d385129f33122422e849e8897015c2254f9784d2026a7cac14d0fbd3e4e67586309f23117c24f47c1885a1f027c7c40f04560bca7c6c1030cc53e2e244848b09c93e260cd814a982305540a78c109f0f124429744f988ba3e1a085c10b09f1385e0268e1703fd3e1e27084f8897b129c25e4e35885a38d27c2c79f0fe13e0e0ef81e107453e06245849e9eff1e241874e9f82923a7c0a24f7d809a03dc01081fc9ef713547bcc4811e713dde0aa80989eeb09ac04f4f73891e02e27b8c171014d3dbe0bc80f49edb18ac3274b6387da1b024bccb9f1756154c5d9497784ee34b24b9c25d04b2322a4b8c96f12e209641298b6292e3096c4b7c96f130625cc1bf897892df25bc4bb838912e125be1c1839312dd3dae01b809a9af701546bd80b09ed31a7c2874ac580aa01745624e8d806e3a327b3c78f0871043e0878026821b04340134f6580aa02b23ddcd710f753d8e02e848101693d861348f5e9db718b476d4f5f806e35b421b4f5d8cb619642f04f5b80ba01545884f5980aa02027abc04d01e11c4621387109eab0b4c7798ce2818f013407a80f305fe031a7a9c48d0bee1272724c0551c921c927a8c45d18913d3e13485ed0b413d360be85309e973b946284f49807e02327a3c4e908a13d1602e844a9e873cdc6d14ee584ba026a13ac251052a0b4c3b487670ebe336c13a8ee49e830444083808c9e7f123c24f4f3d82f609e40534d8f9b1e027a79dc15d02893ce602e84489c77062c71d4e479c8e051279bc02b00aa35f40578d9900fe0f5407f82c104061ffa098c131062603c279ac14d1d413cce127823e9e6316241224f2f80ae1122796c03701313cae009801b02ce05240a280a90a220f94794c3af0f711d6610287589e4f1f9c0fb47598446100e3ac84028cf319e423c46b187ae1ac2792c013003a07fa158c2b1032602f20c0c181023206c2791c29704853c860b8850c8ccb18b43324d5f80de125405d46318c620d4c1c98d5e88031bd41f585d905710f361e684009e3f0efc0754f1d879a1e1e36f83550c9e1e1c2004d2d8b1e16e2682c67707511df639487270f1e341469684388eaf1df43ab4f1b87da1b0a687c0491a1d3c6623a86bf8d7e14bc1f686bc9e2f073c10382409e2307340e8c1d1039e3c42696c0570e3a1e5c03f808108960d5c6964f158eb61dc2767cecf1a4d3c4610f8f110aad3c4e0ae850c9e231e7c3ab4f0f808e05dc0544e8b805a3a2a786c4bf099239f209dc15f1a4d04ae09d812b068d3c2e724871a9cf7))) (q (ReplayFast.packedGroup 6 0x132c82b506788b208026e5cdcb00fd06d629b83ff0369419617f80f6a06f17c481b458b8b1614143a347bb8c8615ba328c6510f7614e2686cd0d1f2d418e0998e1698970984625506186ba0d1a82fc7271f45143e28784b71dd541760048ee0a0b7162430545338cba1964299505989e61432701c58d039a380a82bc16d01e5415637b82b8a0a703bc828c6070a15413e07783210c8e143a826c3dd0839412e32b84fea09310e42d1cd190b453f9e2f68fe6a08f17c481940e182a20382776c58508fe1d1a66fc0310ec6154c131821b0f26337c3918eec8f671ecc7c64f7d87c21b02756c07f0102045c10a8f7c8987130c7564e178996385a7e6c6910d363f32822c6630f623c5a821c4b71261410628584e90e0d40fe0ea854aa0731a14819c58904a21682816c3f71fcd409626e8f009fff1a6c28544a7894e183425e4ff38b0a16827f3c297049a0b4a6e5c0d50e19057e0af8dca8fef1f3c3fb4cc7998e1acc3e487c29be737cc3b14ddf9bbe1e423aec75d1c8137ce6f98790877b0ef40fe4ed7867a3b5a7cdc7910fae16927bbc55319bd177e2a98bfc89b30e4c2ef422f8ebe3b82113c2ff060607f208cc4f30a15041617f83030c2e188c2b381fc818708bc113834680bf030c02f811909b204123e5c54f0f953d160b081489bf3099c6fc4f3982a23752720c58904ae390270cce19204d393e2c2860a9c630f8c15a4a818b1a2a0270bc3171edd115624a845485ab17a416a4df38aa6377e13187d70b12377c6764def8932066c6f74ced84a233b26efc7130ea607a41628e408f071e0c3ec4dc1801a039209dc4cb1f9604ea6dcc0cf1bad33361318589199906ce1ff8537036535960bd850c999b33346654d0982ca0a22666cdc11c81332e2a982630b3d2a0614b85c894cb0fec0d94a5585fe0c0c0ff419d80d60672520c19b1be6332a05bc04d148207e479281ff044a08ac05b83031b09290617f83151c9e0d043f6c06d1c65115632d865d00de1152228c5bd1f3616ea0c9c09f1aca10da031c13900c502de1548193016d018e0318092846309ec718410d8d4e1442043c65b08a9018e6af82a910121254761806304620434043845308a218640898ccc821b08c46af82a9054a202424a842d1d86018c6c887ed1c42115432d856b021928ce13d8fe6945f11fc79749dd84b22c72387c3171c2e07e408b8215010516de0fc8f2505be02ea188c22b062108fe1828301029104a611f812885f31ee40a4423f806e109c17d82fd048a092404d87250e1a014c396871305f208fc66a43a1893236e2122c24502510bd60ae818b1bbd091624782451bda3fc417e82fb006e109c029870f0e522992122c2f905ee00dc7f88f77048a153417a80990e5a1ca43c0878f087a12dc53c826507420e76342850a85eb05346848a4102aa28bc0649027029206643fe42459eee3fc424782f905ee00dc2db85fb146602643968781048a0994812839d07f22952122c2f513ba09142dd869314ef1a8480a4a339e723fc42db85fb08423ddc2478a3314822954132815507f221d47a28a2e94673fc40a68f390b6e17ec21085f31eee123c0a9814f146609146478a811b6a16ec1ff847914ee351c35688ae9fe31a9c7e4c1690a213eb60648161009a0c5c07c42458b0609127bbcf3914d9299679c803714ca026a11fc293047d277e01b8fa2848b0be417d8037049e09147d145b79e720be417d80370b6e160c4ef8a65849e09645324f45a04e058c7e44f399cc204a2799c499032a02f278fc019004a07da78ec18b10110c4618881f89d5703240a54e2788ea16ea6c2cd851c4d3a267288d009cc3123c6804e318d4e16f2710c65d02260d1a684c15314f108a62418e30821b018c1148087021933f6234901e825304a45124ce5862e07e266fc03d19f92aae1288d08952b092c66f4a6785423aaa52cc6291e39291e1278e60901f17b440747c789023ce22efc34f0bbd1dee01d8f768263010409840c585fa03123bac0431f591d861e78ff28ceb12047a243d387a619d2332c34f0cc90ac624d82b08e87063c3e3460b9c4210e2304c3b51ffd181e3238f1e8c0718f4336450788ea16e2094c1291e6629b2094c12905f20bec13d86a70ef6160c2c78aab0a0e16f42a69033006e1d84389878f0e5a10f43a18f2c8a0f1dec2c78aab090e160c09486a70b3600dc213860b0c0e180c30482f905f617a415082470ec21c4c3af878f0e5a1ce43ba87dd01363cb405985cb04aa053429385130a0e12dc3e1855708791d0e0a687428ef704a4353827b006e0be417d85bb0b7215342fa8aab0542163412387610f1e40e421e41298252410c3bd8a4714f11dee7998a6681f703ec0fc4129825229e401b842705fa0bec7f88a00825300dc094824920861dec53c871314b22aac2c6903e94b3163c71a8a94825329e48218a590252291e5238e891555291e01b82f905f609642c689df81360916672824492ef01a422f8ce6825300dc17a82f905f60bdc4ef825901361cb43898781047e0a84555812912ee291c3428153074129668218a79006e0be417d902d14b20964744809b15561cb42c68fb4a05b00dc135902d013615343968dcd2081410e53c8037084e0bf417d805d0e1a1c9412c809a9fe309647f850418e2639e4555502d806e09ac816809aa07f0be417d82590489) (q (ReplayFast.packedGroup 6 0x2a5c654831b0b12130c35b8dd70bca0a4c05682431d0705f41b88eaa9b9f00dc04d87290f1e1c7c5d780571b9d264e01b809b0e521c7c3928cdb0e22153c2a88f5f1ca61e5401b8a251452264c5d749378fd200dc04d83cf0e521c7c7af84b70e2215340ea872d0f020afc7418ebb00aa1df47568c8519620c1c49b4ebb97522edc5d7815300ae07041838eac9d5f32bc3be8bb4879f018c15f8037149a29245cd83cf183d13e6244845d09f21272741c5bf006e026c394871f1ebe12dc388854d03aa1cb43eb8f031d5d13e612e860d1d0600dc04d87290e3e3d7c25b87110a9a07543928cdb0e5a1f5c2fc85ff1d5e01547518ead0fce13e47818cb89d5f2ed45d48d43176d3a0e01b809b0e521c7c026878f00c62e6c02a8dcf8192373a727c95903f9264e02b84a9145e040403f493782a60702306c03704ba026c39687d71ebe12dc3f48993173e123c25184038b1200dc2f484031a561a143459023187d12a63ca842708fe3bb45178937095212f42c5860c93271fa452d8a5f057e00dc8408c530efa12342fc8c491323117424e495985fe4182324c03719ca0c5c7d8854d004210e47ab8793022e1c8c74741d584e61c3a07cc04d062e33947d8802103aa192407c49378f2a3abc5174759806e41fa2bfc04d093202ec00e806d03fa0c5475e43cfa11a1df20e0c68b07f60e8a0cec107027d02de355892d0da61b6449b40638382018c7de899080c7067422b80b70382068c2cd8433054a0ab4154899100ee3a0c75d8063084a15fc8458e2904ba1b0425282bf05b60b7c170897d131e262c4ac8351079e1d624c8c1c1033a115c05b908b1e3a3e6a0ced09f0382123c0ce85338bfe128a0cec19d016e330a0cec5330382123c0ce497f86aa193a299c25d0382123c25181c10a66123c01b85850bd20b6c16f860b0a9a37c46f645338382123c01b8585016e128c201c5e90bfe38a43054311879e100a05bc1c1016e0b5e22b8f3e832b11a475d40b78382123c7f48f3304ba06540e0848f033a070424782d703822abc55682a5091e0aa46c2822b082e162401b82f30bd2182c2a680b706222fd484c8c8c832b097479981c1091e06540cec18b0179065601b8e4f0a9a070424786c505520654360819d05af0b6c251419d8bd637b43628df11e4a0b7c16e87e712fe264c3698990832b0aa4152848f1e0e06540098533033a08ac16b8a551b09414e22e84529e6707042478f331f5317a42514f3384ba00dc84e8ab520b5350e345909485d70fbc17547d58aa641220cec48f1e0e0654799819d002600740368df10552089c0fe834705b20d840e341c18382115c8088d430382115c82c87d521063e647cdcb3d1f2b116465847d58382350c12e90591c52115c25285e9198616143ea859e9c53154c62a4d59831e35626a1c1c108ae3e047cc8d43210612942fc85e904ba38a4342868b0a2205cc58e8459190938a67148b3b15a62cd42c290950fa21de477bc2a1045138a622c8f95195d350e0e0845704ba12942fc84a50bd200dc714814d02e6027c77b872d0e5216143eb878f156a10f46a185a49f2b368c66b90948fab00dc3ea87d90f1e1cbc21e8f95013d3d9600e81fd1be209cc829904e9def00dc04f872d0fae363c2cf868b0aa630fa714c5110d0a3bdc2d29095156b154c6294ab1890a1d1a0e9c7e703f9023600e80170119070684f81c104ba425c7b281d720b20afc01b81d31f36330c5588ab5211a2cf411684691c513e6e15f80371f523e6c2f485eb2142027c25184a5091211a4657877d16753e6e01b909d1f36323284ed09d1ff31a148394fa997ea2f6c345909c9f37162484c41d3976e2e4c5da909b175107060b984131eca09cc0e08fa90bf217a411682eb04ba00dc7e481c50d0a0fa415e81d31ff215347cd8438838300dc12e84131eca09cc85581c120b22cf484f8fc921522cea855c25d20b22edc84f8fc9176a42a6342909c8383368c392872919b61c7c0e050a7a1020262852ca0714060d1a84bcf65009a425a851c59b12e53d96844825d1eca1c42850cbf502aa32327b2c2bf006e154c52f8a5b1ebe026c25b87250e4e1e547cc8c49090238ac7bc8b0909aa04e423484fa838301547478d99022e08540e08f6505d5320602a8c80a13f12347f450898b3610cc4bc90889e6f1c743998f36a13b00dc2f585850b42363c3ea814d0f1e3b423bec0370ef90be600a82f8a13717ac2c290998d1605546c750978192415a84ac5eb1fe5424e0b6850c9c9f17ac727509182aa027a3bec4810ef9423e6d18e0f1d1d42368408da299cb09cc6725083845a38a283dc46921150bbe841824905e60bbc10a829320f5420624380550e4a1ca466d871f015e02c4840807e9def00dc77b507b80aa3ac46cc814d0e36071466d907aa10700dc6d180550e4a1ca466d871f00fe020408b82152105422e2ff84a4a0b310642ff84a502ba41640e4508984ba1c42843c487210b0a84401c8030135398e04d872d0e4a1c4c66d8e631dc1420e0e382f11ecb05f41498f64a10303fc1ea82a385461ffa83fc47d0ef941f6393878d205541ee0be80aca0f311cc25150778a1641d62648d54a0e700dc2858511096e05340c947a982c61ea2838c1630a2536d60b18db49ed305e47b4506f85263902836c15d028d41ae0e283db20d30e9c3dc5057825e) (ReplayFast.packedGroup 6 0x3ec47c782ed05e61dd401084051eae0af467d81250b1e3d7407440f981f2047209ec14d1fd904761248037084e0afc09e85fd048a04741498d671d1a026425b854d1b9a3eb40ca80371d62077c52f908118a50a4e219814d1bea06c61188a330b223a642b6411d849200dc2138ad3023a359c7468099096e1534394871f04aa1c3c5cf411d8362047209ec01d006e2ce45d9813d042a3d64758871d029a1e34768413d803a04f47588e8d03be15346728c50827b092400e814d0c9204f2121c255188103e600e8243003a05e4124843301f204f2121c22d027906c60a68df480c31e2c3c98cdb0e4601820cac255161104f612a8c50823b09545cf40c78d4e16ea030cf591c6e35f200ec0c7027a00742478ec300c200dc08e8153013e1cb439487d70f1e10e43b1819518a6350c2998e28823b04f400e8fbd052604743ae8195187d031e00e813d00c60654063413d806e01840d8801d023a090c4bb837306ee054c04f87290f1e10e42a6822d008611a46738093027a3d921bbc0371752321402e809b0e4a11a466d8f811d4632221b9c01d048608b40e542438362018400e811d0b3600dc219824302a6027c392872919b61e3c21c876312f211a47cc8f8118923134178c1851bb1090e3f48c3e8363018400e811d00c600dc6078b9b0362090c5de8155013e11a43969011094a1f5c61585ff1a8630b2121c063003a25dc60f8481045a2924526811d181e018401b84270b123cd404f872d0e4a1ca4389878119b61e543a3878f0cea3de421b84ad04860a4c1508c2b0bf20bc41f7834b087218d43e58f1686971a241b9839e8487090c7418f628363303c01b85df08721e4c397809f029a05545de8187a04e3ae40c0c3e50ff9018608e90a280bf060428d8517035e017c22483f507e201820c0c181036206dc292818707ea1124030c0610e790c1e33a8f791bb2338c10386b30f621932074c34701d20bc4153c3e10bc903a615380e885570c14832411d803a0aac0ca811c85570974388801d023a123c01b825d0aa6026c7af872d096e1f5c201822588d21282063cfbd018e2ff208ec11d04e60074116825d0e2215346f882248547053c04f411d84ba0df401b830705460aac3f4809b0e223d7c39687250b121c4c66d8795023a0c567cc8c488557166c01b843312f210e43c9872f013e053c1558b90860f007412e803721121fa404d87111ebe1cb439284b70b121f5c66d8403054a2ad4670845f189237640be82ad82c2349a155c4390f221c4c3a9875d0b1207340f4904919fe3cc4319834b061a19cc1e8876d06ed0a9601b90868547097403185df0e2108ae17f830303ed08962348ce6844705f46ec41cb88d23c2a0cfc4691f0103a61558346803b072c00e8037033e123c12e80e9163a054c2c4809f0e521e3c21b84b70a661ea459e8ae71f5242620eac14f02a62b7a074c59b003a03a40cf825d091e072c01b81d515ce053c04f872d0e521f5c3c78437096e128c2f4839d1a5507565018a0704e610cc0bc80f90456089470c41cb803a018c57c419f803a0974569803700c6007457c809b0e4a1e5466d872d0e261f5c7af871120e61a142c48d2b0bd204747f08b2e823b120402e86751ef23b647e18ea3208903a600e82bf006e09742c480e90aa61d8c0e6875d20921e443c98f7719fe1c4c397820306963cc404f822307a20e343398ffd0ea903a600e8b08818f1d8c3c8871320dd02b62a3847880e3409c75c8e9120e1007615f803704ba1c447af809b0a9a15442a7872d0e4a1ca43eb87130e3e1834056848f00e23e640748d9900fe08540638e6f023a28e451a8a3b17d212a45fa87590bf20ab41578dc917de02f41788013003a01ac0cf8e4e818f366401b807f06ae1fa403182bf084e29345248bbd0972372c0e7821f09461d542f485ff0e3234ac3438c2c80e302b4247860d006e097404d87290e3e1cb43c087131ebe12dc388854d00c60afc0ea81cb00e203a46cc8ead018e085417f8307062a0a8c3ac82a502a607041e785f9055a0abc6e480bd05e201ac1ef83471c42107c7808a9e879f14cc66142a5991a29fc64482ad0afe02f2151c307190a2a646578153038217e415682af1b9232c4178806b08162562074c00900a633541498ee0818f00dc04d872d0fae3d7c38885510a9e1c94394871f01a212dc2a681d500e2031c6a1848f0396054c3ca842700fe047478480e90952195451740e9891e14cc65840c794f229f41518c8480e3123c01b809b0e521c7c7af84b70e22153439687131abe0a4c82e8d5f05520a94216804d00de36446e4880908aa01fc7568117062a031c7198e2101d201c42b58026839700dc04d87290e3e3d7c25b87110a9a013406887250e5a1c4c2a7855100c60afc5258a4d149e29240e58c1f00ae3ab418a82a318561d6415682af184e3af405e42a3806e015c03f87950952040451741cb885a01bc6af82931dc2072c6c040ad806e097404d87290e3e1c9466d87e9057e02b41e78f9909f201548478e6f023a28e451a8be905461df227ccb931dfe2eba151c055090e367c15180b0879f018c15f8037149a29245cd83cf211a122461585f9132102b6306803704ba026c394871f0e4a336c39687131ebe12dc388854d0fd20afc068804d09f20f3c49b85ff13263abc2468dcf00aa1df47518ead1532)))) (q (q (ReplayFast.packedGroup 6 0x10bc21888211892108406281d51fb62d823ffc7eb18863e0422b81a3057e125c3ed84a318aa17a42f983ff18a21ffc5b08e0b0a5e139c2758d65084224b23ffc0371f2e09a439690730fae40e23f5c4631f0111fe134809b054600dc5e48d89188511ee23f847b093d11fe23f8b9f09023d4223fc47f08ba3cfa23fcc4908fe314c3ff847d189a066c3f547ff88f6128a3fec5f309451f3e2348b088a9300ac04f4211842215242be44d98dbe13621a6c30b1e2a0882187c34d01b60c3a084c107021202e23e5c0b712711ee62c8854a8f6713c47a3422f845e1cca3d4c48f0a651e0e05d83e901710be60b38da50a2240c417c477d891e128a3bac05520051256037849508a51db62b98a808e7b0cdc19582390e791d660028cf08eab0914008474984ee15b239ec30305fe012414181f68e2b05bc7d0470f849e048a35fc24f14dd1a26396871314ba39e455644ab82ba08fa004c337065612ac00482770471002618182ff0ac607f2003c009000d1a1e6d782d08c931f3c3b8460d852e0a5451644f9807e188c30b830305fe09fc27c45df87ee20822d5c2951999163e1fb88748aff3364720457b823e23ba2b5c295123d14ae18082ff124a249c1c4892e8a4b3bcc6fc44f98ace07fa025c42b0096364226fc1cd03d700e40f544a1807e128225ac301060a052a256c259024512ae18182ff0ac607fa15ec22d05790e8603783a089530cdc19a832b06724292250c303060a10b471e446f82ce08fa22fc169047d114606483791e8910662a3857a882f137c03c440b82fa0dfc0d7440582ca2f6a201ce1d0f2501e6067807887eb0d8482743f188ea137435f429d853a1ca21eac02b00fe383c77a43d183363bea04cc6a701310f3e34e850b1e1a16d20e0c151061209b434581c0874f116477f439d89960e360b1850c86ef36f40b38e92838307043c185a486e70d6410f43579cfa031a194c22b04ee0412151c03305450c5e01a8f7485e7110462142f196f209bc62142ef90e6078443d42ed8072054418480de83d70c240f541e984ae07a215ec04304550a961298b70853f11bc295429d8f1e10f2149c31d012509162348f3e84871a4c35085ab202908c612a8259187d085e32e84fc83b329445298346813300dc393878d013210e421b814d03b1080634f8fc883ab1a5c7ea41d1874e05220cac6a90c261662074c25d01d104860ea81d115b103ce12c8af28197131406580f2823b015474540e984b2090a069cc11177e054c5ee40c581fa1c943c5902a80f312fc25a4061890e3202008c195018a004403c8061003a00dc15f85fd01d2034c090809b1ebe2be439684b7029e1d4c3c08e8d1dfa153459e8231163a04741fd858f1b2a16d45848685061207347c181e481a70314008807901d201842fe80d315f2053c746854d04622772069c01d057e01540698e6f029a05540868c0e81d317f4094803715ce080404d8f5f211e1c943948cdb0f2a1c7c0748fe117d108061248201006e1a9c1188d2d0a9a2fd421c8fb90f15018600e82bf0bfa40ec84f84a308ea28cc10b80610492048408e406188f600dc728854d08723a3403081551639085e5738bef17ea0bbc204841708321b045fb86ad127624e437086e7127e34cc49e420184b22f6a0edc06908be40720ecc54d096e114203cc079032b061c008407995a603145c98011003a00dc21382bf0bfa128c23a848914662ebc5d4877b02aa1c943948e8d1ace1c7c03c4011818a00745d9801d00222ce45f9801d032a30a46c3872519b611a47cc8f81195a0bc465b4195a05e25cc09c812508d2024c172890e802300745f98aa715460afc02a812101a639bc0a681551852322c7db80110a1a13cc24f4121806e109c04d8f5f0e5206547b340798c6a015c1008dcb00fe0734090400783ca001c03c80de832b18d404d87290e3e065439241d183aa055457940d3806e109c069413d8b7a04f428841b185423b2a008c47b006e05340088ed0832b423c02a8f5906ae3c446e540d39d1a359c04c87290e3e1c9431a80551d623a3c6e581df0241004602a8037084e1e4c3c687231e6e3a3c7ac81d901a60042090c12103a1036606c8436830f17f4092c469094904760918b3a81fb122c7a640e9806e3d641ab805509021f1c2258dd919c61954080820507aa03a41948ea30f6503a61ab80551afa02bc101811c818b0314074803701361ca43c784390a9a17f475c902707ca08c41bd87b90b2616d2062c0e9003a031407e8469039612942fc82e505be32fc15089668247163415240fd803a2eca062c0e9003a00dc21382bf018a075c5518aa717662ce48478da300aa1c943948f5f0e3e1e3c7ac843906ae18d40e8870d1caa03f414e829f0ffd031607480d1003a00dc2138aa3154e2ecc6288b39211e368c02a81170e4a1ca47af8cdb0e3e1e3c25b8f5908720d5c10b81db0e1a12ac07e80c502463a8c0928cb70902401c65640c5895603143a441259b3e1c5208ec0ff07aa34da074c259049200dc074811d0bfa2ea40c38b1d024a3a3404c854d0e4a37347288cdb191a407c22f8ed91909061e53e8249048a00dc15f81251d1a3ac42a681df1b9a429c6464125829a061a08ec0e9003a322a07cc485190103a612480f90bfa047421980e91d1a15347288cfc81d309242fe8041029a06c411683170456) (q (ReplayFast.packedGroup 6 0x250e4a18945129614a44a749458a42147c4a64943928a250c28e894680db01b47b9420d8c220dea104c20d0411312602480a298873d3438d44678272119c04945d98bb20ad2620c59708f103e60c280f8987f33747514c39806e39fc7514c379ef213547804c1180623a046d14c0f830a25da5fec08906d60b7c11c42098412009a2e2c5c50d9e0f5c32788070d692f7633e86ba979316247da4bbf8bf63f825cfc3790d052e4610582ba83db126c681407d805e01f20f3c1ed000a079a5b0c58d1c8915c6308857096b717fc80047d5807a1f525acc48f1bca3352584c42d091211e255ac1e1009d2a9e2158eb294ef1a4c2d38a76855b3aac1568ce89547095c2b24a81891612724dfc4c90a1504b6049808f00ce04b24deccc11c52328a14ec20b05390e2e1cc838b1379038608f80e0871f30e45ac438187020e541c789be81d3322c074825716b529fe10d804e94fb31fc53cc553009d28b612c8a2c8013014400442f99e7a0be23fec48d0ff9203e243880e94c3092c7eb4a5f81923b3a187c639061d29762408e2a94b715447ce4a51802a3afa007c251001d29362318e1a94933f842e9852e8e971d2c7964a3988c2358251ac51f191110a62148eec945b09741278c5c88db0004002846c810300bc10d808093bb18842b449938b0a3d3a4c8c4750b6925de2438ee692cf119424f493f9bf61cda497c25d2109249e0228e66922709a4625490f802a390a47fcc9f18c617c465147899ac63de21dec3bd03f51e0e2ec83eb0d791dee00a801b011d1d563c182b488f70fa415d429d87d238820b5c2dd06ca4132056cf8b093d025601b829d013d013e04a8b61015a123c2448b9f1892013c5fe816b179211ec621803b1c3e3c8458484b708b23bbc4b3447b812a11fc5b0404f812a2d8423d809516c2013c62680ad091e2e7c2448c4900ba3a8c0b38dc516121cd438f8e8b08ae116448740ad812a2d840568c4308ff118c80440ad812a2d84056847b9a2a2f22056c09516c202b40c48b08815b02b422b809516c2298452e84591892114e2168167082e11e47958ed30a8e114a056c03b015a2ff404a8b61009e313423d81671b8a2c2408f847f173e0614640447f812a2d840b38eb70146029c00a8013029233543c48fc8862b118c24f40ad812a2d8404ccda502e23dc400a8f3b029214440c68f28812b025401b80330056310c5e48dbb161102564978b9f08f6298452e893f013211fc62187551612015404a80af02fa057479d906d0a22143400d8023019e191433d84b70c4a0c54394878f1f3e11646248489015a114a18ac92f173e11ec3aa8b0900aa0254057817d204e2f2423f8c430ef630fc7f88f4a812b11fc6218755161224bc5cf893f062a1cd43cc871f0e661e3422c87c71f3e02547474755813224fc4978b9f1f22127c2528c49091a0174629813901261d543998727124d1d5623d80af19f205f461b82e91bed11fe806809880e701cc20c4099927e2ff404c8c431b122f242208b09009e31344978b9f030a1dd4121cec50e65026604c804f189a24bc5cf8bfd030a24fc121847f16121dd422c873318921c9c7f085fd1226314223fc04f189a404462981250bfe3154179c5370d5a23fc5b189388487013c626892f173e2ff40c28c3720be11fa04cc04f189a24bc5cf8bfd030a11ec1218b090eea3204399811f1792401462180110131090e5fe82430eaa0bca121c04f189a24bc5cf818508f630dc2208c430132090a23fc47b04871ccc1214099986e24fc04b872708fe026c62882490132350249fc457125e2e7c231846918862c2402a893f17fa41f44b3c05508f60574712493f925e2e7c0278c4d1d4624ee83e8732925f24bc621893788c63cfa17ac48f05e9104620881c8925f24bc1ce8bc88bb7176c1098418925f0914584848f1e7e117462483a705ea2ff2493c15d0a1a132c5e484411886387c5b080370ef630fc8178ff1186e3e5c62844fd89ca13f2492c11f1d51244e0158ee4921f402462148ef85360b4a404c269052a398a3e7c42d2035091e66c8246809f013c3f58c4284f30ffc68541b18ed60b4a027c78504f22d8483e87330f9e2f240278c5308f636d481381b1173d1f3e7c084570f9e09e45b08033009e314c23d8a5b14be41f438e873310122e7c3ff8f42901309e45b0907d0f2e3e047a8827916c2013c6298a2f074e13546c68bfc8fff1c9466d84cd21011e1622b8f8084f3060413c81650f0909e60c0847b173e05940518dc5014e3e8400a8b0904f231440a48055186e0dc4555417582ea34823edc06d1c6202f20c0cdbd02ce00540a4818102891d0e2f68fde809f013c61b86a58bf2400234bcf010d6e13747e690408b9f115c8084243852a02ca027c5cf17fa0afc24b847b14c2297402781711b52387c7b88511173e2c243428243052a0154628828901621a7c3998c550fa6411a027c5cf17fa0afc24b8b61049e1a5c143881908f23a5c2c1859718a2013c3a18c54809f30fc362868b0be2245c6c98913006e00cc69c8c43009e2f2234bc5cf17fa0afc24b8a6114ba05cc288850d0d4e1a7c34b86a518a20a2c62a8dc70be2244c23c85d70b2a3b4c257852e8b9f0afc24b8f8108ae1fac62187ff173e1f6c2518c5507fe20242f98c510bd2125c2e7853502fa09d2404c7db0346298452e8e3f1c6a) (ReplayFast.packedGroup 6 0x17f416781d903f2095c50f41f9809617f40ec826f15490766167832b0c2e17fc6a583350c3e17e435e85fd0096092419b833906020bfc0fc8ab914c6287c15e805114120ba412c8c8b046e0f0c0ec8179027e089c51e41f983f2117c13f4227823e02dc47a41f9859e17f4025824906020bfc15d805105d20f1412e822680a3188c30b830305fe07dc0fc80510acd0aee16782bb00950b3e687804f08b6095c02542bb84ba283a11bc413046d089e12d8a128097089c025845a84ff187c30b85fd0bfe1aa211bc30105fe05cc1e1404b8b36012c11384a10c46187c11b82db09f108de025848f0942166c311861f0c2e08dc2b3842b0b3211e211bc2270bfe2acc113804b048a0cdc195848f05fe16dc11b83350c3e12842ff86bd04fe263c4ba8ab512b509fe025827f0d5a0c046f78a9c809709fc11384a10c46187c30b83350656012c2fe85ff0c321af46a582bb057a15a42218aa515660b3c4c5898f131a171c369896905c225f215dc2270bfa2a9415d827f0542289a15dc22705ca0b9c16d804b0942186419a861f0bfe1af42fe80770576075c02182730652119470986170c3e1aa41958d4b14f60d341a842bb8c46185c2b4844305760b3e4b3804e85770cac30b8d4b135626c44d986d3156508ae73c8cd91ca501d64028da28097012c13f82270942187c30b833506560c0417f85fd0bfe1af46a58075059e014426c8a1b05762794505822b05b60b9c13989ef0d521a2c15089ad13420dfc4d3422b84fe089c11582df05d20a844b2896d0da625aa15dc22700ea0b3c15d854d04fe13642c285e91df11366113845b8bfa2a92167c2270bfa2a9425082270c32012c19b833506560ce45458a27214a286c02a80630022292c22b845918722a5c3bb8a9c80eb0cdc19583350942012c19c8a27214a286c3448da28097089c3118617066e0ce4167804b00ea343c22d8d130bfa15a2167ca8b044e17f4167827f0bd200f419b833506560ce455290a50b0a154c30584591f322a5a167c2271a1e013a15dc05118aa0b9452a427f89422ab2113c4a1155a0cd4250827f091e0cdc1678335094209fc19b84d914de14ac19583370472089c553852b0bf60aec55942cf80260ad405d42bb866a187c250852b0bf61af453782cf009d089e15d82268aff1ab429b89548a5709fc19a84a1066e0ad430f862309f316645ac44d9856a3ef224ac45d0929119e0158963013509fe13f8a6e857716bc115427f84fe128430c427f89f212842f48337066a0cac19c8467057617ec5568a27214a2a9414d8487099a01547e887330e722a9c39387d30ed60b4c6d18a1b0afe01242a6822b0b4a2aac13f838314f50aee23384a1066e0cd415d85e90c2e0cac19c8aad144e42946a58ab30c1a01542c6892112461b447e044679f7e119c2508aad144e2a5c027846d94c21c4c39c8cc485170a2c485446789f20cdc19a84a105760cac021852b045616bc2368aad144e041453d829b08ca384c26c835108ce106a26cc30105fe246c1bf891c86a30c0417f899d13460e241c389ad0a1225221a6c30105fe25741a8834d1342269c4dd89b706fe18b4511434d86a20c0417f84d9136a26944cf8205070618cc1a644d986020bfc36f84d9191e0e0c4cd495d92ba257c26c8960944708141a6446d89f214ac021822b0b5e15342f4827f144e2a942368a1a89f312842f483370656085430c82391f7e13e2306c60d14ea0a8451144f994de2ab451384f9152d280e14d84871fa1258e70790668a57010c11344f980ba120414d8fd0859f12842f48337066a0a5c53082b512ae258c68385b10ece258436682ce894317cc55285f909f231442fb832b066e128411c86230c2e29bc54b852b1f962a9c2b4804f1212154c545845b1a2514ae30f86170a55259e2a98a8a89f317dc2508c5114de280c30f861709f23f2c29544f98c46185c2b4804f19e6404c54544a198a63234628848d0be617dc4b384f909422a5c552852d009d13e630b861f09f214ae35482bf06560cd420e8ab30a5629ea646c245144d31466288c5d891a356a628c5f70be617a46298c51154911b667687d10fb2336c683872f08da3e5a628c4a91436360c39687d70b1216846288ab298ab01441134c538bf229ba628c68b08be29ea553ca7f095115fe02482268a570fe4295452d852a15fc72b43a98a5a0fb408983a90c3a13922afc55f154d3136128825d16c9312e01b8d6d08792dbe3418dc696db0f8437d84228abb1a0c2ae474199b61d021c7c251071d1fb622c801c87eb305c0a78be286c3093c1c740eb81d60ecc1da851086870d0c3f6412d88ee16ea075c361025a03ac19d83f508351946338852107b219424edc52107b239224b9cde10a75179e23985e68ef71b443bd495998b60944645494d92e62e2c5b5826716e5252e6458947849a2db2075c0ef20a203aa497c0a305191dee330880707a503ae075877b07be051a3bdc361025a106c4a38958825b03ac75c812d06c20fd4234813e87eb03ac0de906c863b121c18dc585125d08b62948f8c825b04b44a5831c825b2534307831b01d60d8417f83f5037e04fc1168043025a1dec1ef814a929b0d84190894b81d63ae2383c6570cb21c1a4a3c60f025e0c821b9c25b16dd03ae1ed80ef01d63a52106c3730c5234f433040eb841a03aa4a2c6ad13b5))) (q (ReplayFast.packedGroup 6 0xc5a1a6c4731a02018c660423f886210bc0b985110d4e0d3411f8c7b020a018c55d81d4847f05cc288834d0d4e0114218842f085a08fc0ea8a9b141a2aec22c8f60847f05cc11f434d886210ac2178a9115260752198c42b19450c5e0118155029208fc00c85110cf614343228dc720ae28fa182c4991881087e1988d6e82db013c137826d16e5033e0aa8316809b3fc40268a1d02ba033c3498510819f033c74f404d82da2d0c02685a90b6616b45b98b55143a286c2ad85610d3a1a4c5c78fa707f60c14245848d170a0d345c681850a6e1ab44aa89cb00f2044c10f4305943a286c706416d809a16a450e8a1b0ab615842478e0c815f17ec251404d943a156c2b08a1b0ac601342a6850b015e122c1828b4302da2dfc2168b091c5a164c2588808860b0f441c7819b095e34c47168023029505b65bc8b49007601742408a1d1436142c25b84bf1cfa05b45b584031f5502be0268a1d0ac2286c288850b096e2d245aa856316f200ec2a68b85097e39f4584816d16fe2dac0578537171e17ec1828b431cae100e399878d08790c1601d824519ea2b2422b8057023e100c21d40af96e62dac1fb8b0916fe2d240a880af1686123c12284791592229408f8de3108102be23e805d030a02bc7538dd482db09dc2fe85b8809b05b45bf8305009a2d547508ac90ac62de42a688f5168600c421c8d6b0f16061407e8b8491eb287450d855b0ac2123c6ff85a91c1905b60b68fe0860b05b47508ac90ac62de422c8fe116fd05b626585ad0a15032e3018f26809b15842ad8a1d009a04bc265816d0195033e18280cf1f4d202683a8e9c900b319c14a8bac8fab323c1328c7a8f6b093c60846fb8ada09dc2b346f58bda09a4501829b00023432379cc3f1b0d179633b863b0de61aa22aec6290ab319c4346451387be06ec20d44fb86ca0ba46b944c5911a1b7c44543c58dea0ae21c7c4991b2d09061d98d3a84771c0422d42118c7e116a0c6c7f10cc904e62ac861108b5030e2f082130bc902b6108857d0862009a04ac4c509a637f2049c4cd0536121c764408d84d20a544048589000a00041208cd91f55019e14a8c6280cb15b4713404588d204e44878f3b08d21294025813901261ed471d80ad03b613ec37d84ff100a12dc31f86ff0e0a17ec84581c9029a2474022808d00ca08cc19d80671e92056c0a08291071e144c5b983c514fa0252032c0ad08d204e404986fb094a2014845891d00961ed40c680c2808b11a409c8093094a201484584ff0dfe35dc37d84fb0096334c48787b50856011422189270982082403282330faa1572046c4690272024c05686fb094a13fc402908b123a076c2fb823b0bf61c1437f84fb0c7e012c669808d0f6a242c64588f50a26152c3ea842503e607d44b78a2d123524761a0891d1e81242e23484a50272024c0568805121613fa47ac469094a04e404980ad100a422c2fd84ff0e0a1bfc27d863f1aee1bec0258cd30f6a322c28987d50d063552289c1c90126030c0328d2f1e920a440a08970815b144c23481130c2a02b2289c469094a23d428984e90dfe142a1e2c14d02ae0c844b783c5174e397c63e4923808a384a48ec0430465246e1248fbb128d242e3828d9c86c30d841c78b8a8a2711a408981390a2523d608984690272024c33685138a0212bc7c8818f09c90aae28982aa900b13ec6ba84fe8fab0f6c1f28df68f6b197482547ab80221e962fe845709491d8e14085bc8eb300dc7cb4749852e08a21abc28106ad10464e989d50dbe271216fc4b705bd002e66d85850e8e002c67c412b9b0a04ac208473d8a22143425f81d48e6302ac008444f8cba196c227430d86620cb40d040dd81ba0c3237dc36b06da13fa1e2c3c512de316a289c51313061b1c4c045138da61b344ca42ab9332261436f899681970aac0658e770a251a8e34a85b88d331a54140812c8d1f1a3c34c8dc68d2b1a543518dc68d7f191c1904689843600bc25a46878cf236aa328c25514cd18ce10385c70d65087e1ef81a08407080c161821e8c470f2c3c3461985b602ea306c4b7201d16de1348cef0fa21f6466d872f19f200047cb459984c6316a2b4c2630436128209bc1371cc9156637d86bc8a57122c23c44f988c6382226cc68714c112d602a8f590e6233e2250c5ed1f9d0f3612787591f45069e0d386cb0ca106961aa81a5079908b6315822d0f56193a22dc3691a950c2e3198393061503ee1b1864101f63faa1dac6f7076a107208ac64106c60c8a087c115021d0f0e1da870108390c3e31a830f06a315643da8770869b2f746a385b8867334446848d24865305ec7d04105820a08dc54543038e9216d216fc54d18950b3e22c8010857711642254237857629bc1678aa50096129422b8e61046d0b3e53782bb020a012c31186171a1e15b42518aa504fa394215dc46f05750af623a8b0881db03b409f42bb844e29bc19b833506560ce4852804b1436007422c8fe1152d09fe2c284870f49095e12d81cd0aa616243b187d519fe1e441c48bc88247095409142378022286a113c04b02490416025810483f30cd419c81a10969076618083051f11041623184a480a30cdc19582390209012e0ec8a6f0096092c02781d903f2014439e81d900961afc50d405183f207640258249066e0cac11c805083f3076402582490d7e3eec50d41d98096) (q (ReplayFast.packedGroup 6 0x212a03dc42b15162a3c1fa84510b02134c6e340678ffa019c0ef842b194201ec5d5829b103501ee00f816f00cf10ac5458a8f00f6077c033821506060f7417782b5065e1e5c211871516f2093c1988b2514fe0a0440c4331803211cc6d381bd1c210bbe18182b6859710c421685d5199101ee03d882083bf0c0c2158c6283bb0bbc0ee81df112501ee181842b00f6318a15cc4fb11da1b64469407b80fe0db403d80f78aaa024647486eb11a501ee15c842b00fe0fe463f8067058e0b0c1b687e701220fb4372807a812311dc218842b0b7216d4140856c80f71f9c048807b103902461b788871a9618443c1407b8fce019c10a842b0032007c07b84f1012222c4420807b164903de2158019004603dc5f1882501b6204215cc07f07f210ac63f806705960b1c1b6833105720cec3f383ed09f71b9436688d487db220444b85af05022ad446d436d860601fc2158a8f1516318c34a83f918fd0ae636982b911050cee47586cd11d10ae636f86d311da16c4473421387da0ae20b5c80505420a5c5d040cb819631641ff8c0c81970fe41fd8c0080cf01fc065806706760db41f7836906ca05ac109886c86db01fc18386fb10d2218c371886c867710ac5458a8f0dad05ae43483651151019e181842b18c62a2c547807f02d6019c34a85b118fe13ec1fc887480cf05ac033812d06760d7e30185b2867701fc0c6c5e71065019e0b580cb00ce166c03f85af06760db41af86190d3223a446d88970c5a14fc0c64699819605ac19d836d00fe179e2aa88ab0dba22922aac6df0dca23420c6c5550f3e063219dc07f10c621b4372886482d7032c1b288168197019c181842b18c62a2c547807f01961a5463f83f9067616c427d885d10ea21f42f3816b1a9a328443885c7110513ee2158a8b151e1a5463f8303049a318a19dc07f060610ac6318a8b151e1a5463f83f91a660cec45488ab0dce229219dc30300462022065c07f01961e3c2dd40cb902e17cc065416f88e602ea065c3030856318c5458a8f00fe006427d833b10be1f543da83f918fe05bc140869916f2032c12782aa90bf0c0c27d833b008a08d23eac30300461f54404c41d07be0f6c0a547d588562a2c5478477085e1a645cf8fa686770c0c2158c6315162a3c03f8477085e305c1ff87b50842108c19d83db04661a0c7d386988f6b01fc2bec8af115a1b2c45244fb885632841818c6300fe1ed42be8c1709f60ffc14b88848afb0c0c3da842b1942318c3ea857d052e22323eac0231a9a40847be47b587d637722bec42b003e11cc2be829b0f6915f603f88850dca221a109c6db10d5019e218842d1aba15f4109885f08560c0c00f847300ce1ed605d8baa8f2f0cbc68b46fb86da1e3a351c6590cee371a185c3490615179e0b58d4d0bcd19ae62f85f5849e2dda2efc6a310d916ce218842b004a0064793856d8c7a15b2181c5fd08ee16cc18185df08e61e5a2d9c42b15150c0e23b807f060616cc2dc86d70bbf10ac54740cb804a006406541f78c0607da2d9c43108561bec2d9863d060e19ac2ef85f519420a845d545f59112222c36d888c860701fc23b842b08e617d47ae830315161b5c2dd4797886239d2335c4770b720b64183430388e611dc2fa8f5d086210ac21687e70c2e1e3c197836d0cd615f46e387970bc219dc1814797886210ac2178f1f0ada39ea3c7c4771a66352c31e85b48c2f0cac30b8d4a8daf11dc21884731ce5186630c88e08d47218c36f886a8c33237c36f88a6888f231c2238c92860f0c1c47288e30dbe22a22efc01f08e60b6405d45bb8b76234446986db119d16ee2dd88e50dce23a22ddc6e10dba238a2c7c8b1116a1b84459434d91221b6444c433186621b5c37188ec8663239c36688e4860f0c1c45686db11550c1e37486e311d109ee37488d080ff10ac6518307171e1864025807f0bbe0d3463d842d1f360cc413d8477185a2cf455b8cc10b1e1a542dd854d0f6918661a6833104f601fc23b8c2d15662adc66086a30b1d0d3621685df1f360cc46608e6100210cc62ef842d0c320d341988f9b003918661838619171d1c461338c8e8c3331ec134827b1031177e2398d5a8b87093c01b82951d0d16a6240808c8b1f1f5463d827b00fe323c210858e84f709ec011816902920ebc2884581886210bc0ea902284f709ec2f490788ac3017461c44b1805635ea13dc27b18f612c4417842b05ca328c183856100222e3a2b0c019003e10b422b856084f701fc13d8c2c8ac3023c7cd44b1896220ba107c20f0b0113f641685c3106912c600f84730c310d361838b8e84f7323c03f82bf04f50c5e00c80a4860f00646de427b8842177a11fc019014a0edc05141e5801a07920c8c47704f61a8a03fc045167a0d3463d8331062e00dc239849f08ae08fc0128019085e007c011842d104a3f8c25885bf0ffa41f438e87330f2e32c402b906700fe085453f8cc1022e09a4388854d060e07f45db87e701723c1c0c884fc89630c5c1a6833108e6127c22b84b1085a11cc00c8023003e00947f1842f19aa02e478381911fea32ec27288350a3a209a1a6c331069a0c5a258cc7b19862edc49d84cc887b3374266443b99ba368a201ca790c1505be0b780a2847f08fc18bc0191b4a2e3a11fc4b70856328c11f8c8f062e01142168037069a1f5404f87290f1e3e6c7cf4317829a) (ReplayFast.packedGroup 6 0x1ec2178473085a03a419e833507c20f7c1ed80ff080e235444f885b0a6a1904272889911920e2451a40e981d207f41b4841d01ef05cc28840e985de01fc03d80fb025a10240fe813901f607f423b8473085a03a416c85e30a8616d40fe842d01f611dc23980e905b2178c2a1802505c6104c00c81d3051d03a607b80e8825b239c37088d481ef07f43f3817881d311dc07d85b9082607f403d80231fd603a466780f70376052a07bc41300f611dc07d85b903fa3fac0748ccf01ed03ee20981fd00f6009400c802303ee0b9c174812d03f60c5c07d81bf037604d4074c88311320e6407441bf81ee333c441884d073603a20dec1bd037e008c0a24091812220820fec07f031b20c436e80250032007c0118fe280f701ec419807f0d8e20c207fc477067e0f6c5b7407b80fe01ec07f86c90d96233a07fc8e50daa234a03dc16f03ee01ec07f88b480f707dc03f86cb119601ec0b7c4f10a1501ee03f86cb00f605bc10888b882df01fc3658067086a22c203dc6ab00f601fa048c091106503fe3f388db00ce009400c8435117e18fc33681fd02dd024603f86e5012203fc15c818d0f061844336820281ff024411e80fe84f722dc46e8435118108f603f86e500ce10c421682b9110e0ea41e588c30caa08f430187e70cda357446588910c7e233417b83491172081c21a88b109ee21040808f92847b01fc101818c81ff024403f86e5031a221c42b80ff0407080c46581f783ee0d7a101c54d10ca009400c87e703fa2ad444840ff879601fc3728067086210b430187e70cda357446588910c7e233417b83491172194c1038435116213dc420863101fe33aa0fbc5af052107ce1d68cce83c310d446541d591ae10d445d40918aaa01fa033c091029a019c288407b857215f2033c07b0cae10c421783b700f618ec048814d00ce008c6f5418d83aa239437688d280f7008c048814d029201ec03f818d076638120c6c07b00fe10c42178d31031a02440a686450a19045632c86770096371a07bc0230291024604881f7022a075c1b6881300f6019c03f8431085603dc2b386110c860c1c0f0889511d20cec1a4830b0f061dc4262875b0406177c0f9887f047a22740b48cce83c3019c215807f01ee10c42b3864306dd03de04881f7022a0db4409807f004a00640fe81ff03c203dc37486eb08560f0446782e507ce31fa0f0c091022a009400c81ff03fa07dc1b6881300ce01fc21581e10a120f0446883c505ca032c790828c83c310c421681150032024401281fd1aba07dc46f88d90a7e225431b81d706da23a41a8830a81230454409806700fe10ac0128019193e02440f0868b04f60ef463f427b886210ac32541e183ee019c409827b06d90246033842b00fe07dc409836d03c2327c08a81f503e2024436f88d90b3a21fa0fbc11500ce009400c81f703a60a46218842b061d07de03f829106da08541fa81f6852338e419841f7822a0c0c0eac6e50dc6233a0bcc025003207dc0ff4115902607541488feb02f20452148c1d506da204c033807f10621b7c13dc83303c301fc1df86471a7e0eca0eac36d102601ec033807f08560ad41a681d5060e327c13d88e9112a1674345887f02d230ec0f082910bbd09ee1b981d5869a0db403f81d5078a09ec46743c58dda1bac47141d580fe0db41a683b30cb20ad4218842f009607541e2429185ca0a440b880ca878b01fc1d980670856327c03f83c50bf229f41f3c3f918c50f1601183c504260f9c0a543b38766235436988d087671bac36c88ea869b0db4033807f076618ec1a683ed0bca19b443286d910dd0fd61b6807f1aa221a4376886487db195c218842f076f185c0ea434d876618ec40982b50a9a0db4033807f08560d3430f8a570d520f040ee434d8c76195c218842b085e07546e385e50cf60d340f08c3b06fe226c36c889e87670ad42a683b3066205ba1d9c3b300fe019c2158c9f0d160ad4409881d085607840b48c3a87670db403f86e50662219215ac36d00ce01fc1d9843108560ad43dd88cb0dd6236215ac431085e195c17888cb0dda1b6446b82b511b90ece415806705e220c41b9c07f06df0db436f883286db01ec41043318cda18fc2854091812201fa178c43108560bc2181c067086210ac181830f8c7a159a181c1d7004a00643f381fd086210ac216866d1aba18fc470830309ee13bc22388b48607236c29f88bf112e0c3c42342f18c7a15ba15ac04b03aa1792153c47708e60f74153407b80ce01fc2158023056a08fc1818c9f00f60bc41988067056a01ec209842b193e08fc1b942f1882610ac1db83bb189a21fc44086dd10f101ee033842b06de327c15a823f00f60edc1b983b7076610ac64f823f05d23c7c178881880f7019c1b782b5047e0db4173807a86db019c2158c9f056a08fc1b68373989a20621b7c82f056a0dcc1dd836f047e019c21588ff082601ee215807b193d0dce03f83030b750dbe1b782b486070ad4181836f876e0db60118331874a0522181c45b0c7a1f9c15a823f00ce10ac012801903fe20641788c9e856b10ac15a830300320b9c052806703be2062181c0670856327c1818c7f18c6099c146881886071084177c0191b490ad603f8067085620bc15a8c9f0bd6427c65042b580ce10ac47f882e83bf2dec12e837282df21b446d8ab5112d01ee5bc807b04ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1a540ff836110fa21cc438884b10f60d3c10380dd0c921aca044c335083501ee0448019003e022c07d810100f641e40448273004a006400f847300461b1440b88330232206c165882d01d61be438282911fc620d4410882b0c5e040c40687cd0f8a16fc0898397070603b440941138206202c3d08558820707ec089876081d741e403d8089102e20cc08c881b0d8a04040128019003e008c41883590c52193c3f887f90ff61e843df8717020620840758813072e069440a83e91fc61c2c38481ab0d1a14e433785150d8503b640f814101720ada075c089102e01ec08090791066046440d810310420b1c40c86c5106218a41ac864f0fe21e84139870b0e12069c0f988211062207c33983c919a21e1c0758ed7104a068c15a832f01d9069e1be8383199e207a081c6c5106220cc3148089102e0d6432787ef1ae241e413980250032007c01186fd106a3f8c0fd881501ee0f4c40f81031032069c1cd837d0732204c289835d1039069e31483590c9e1fc43d0855c8207006408141198d8a009400c801f00460b0c41086fd0e0a20d47f1883107ae0d64314864f0fde35c40fd8e49022703dc40a4103874a05044974101a0f217ec07d407ba0f202241398431085610b440b883300f617ec2fb8579105a0814080810303ae31ac6318b1508b2208c410807b0d8a083441886f909ee20d415a8310820710ac212882b18ee29e463141018112205c4168205106601ec362907904e610ac3828831041a31dc63181d70aa6109441540f78a2a14740898826811f00dc760408b8116046404740c38a422052056c4770032007c2398023085a030c05685e081d7007c239828e817710c4216820e812335742f14089a0f220cc239849f08d20244044807b0bf609cc03d86c5086210b46ae882d104220441b287050dfa08e40e38831106a082c1ad864f0ce2040440d4091811203dc239849f00f609cc0128019003e008c2348d4f01221be42758d7f0a5e0d0410580bb034220d44088fe3034e2052048c07b07de17ec0e38431085a3574139823503ae03ac40e81f503e20242075c07b0d8a0d24185876f0fe20b92044c0f708e6127c03d85fb04e60dac27b8089038e08d469181d7068204fc06880eb09e601ec36280250032007c0118fe3104a040c41883551ed9040e3f787f11a521e9c12d40eb80f61b144188103103a03ac4104103869e3dfc76d40f788e6127c03d85f70bf609cc07b836b09ee077404481c71a9e08d40eb84ed09e604bc0de870902060df441088310346090452c86230372213a081c1a308e6008c08181b90292366c72c424180f61b141aa864f0ff21efc1208623072e204a120c07b0d8a14f4443410388e614c472c86c30c220c8412081031146231414e888e8483215442788590482188a081c07b0d8a040c15c851f0a7609ec3de88bd11421fcc4bf42b9914a2344448829d8726296213dc07b0d8a198c3d687af0ede1ef429d88a506162242089c42f085a044c2724101900e0ae207bc27300f603dc1b2841502021bf4239849f0bf610b400c842f1b4a0a7413d828d129a21da14ec473031e14d213dc4e50682355a080c07b0bf603dc38281c7081a17dc1398ddd0201071e218842b0c4e18a4317856711b1040603d80f70dfa10c42168d5d03461c1408081c71092147442041c7838e01ec362829d0fde1fe46b887bf04f6233446a88870ce20ae213dc07b0d8a14f20e3c8eb0a3a2342080c473003e02ec03d80f70dfa1c141b281a30d8a10c42168d5d009609cc41881011086212413d8840820304040e3829d86b6193a0e3c7ef0ff235c469487bf09b614ec30288cd11aa0ae444340f7838e063c139807b0bee068c14e8709038e17ec218842b1cb23c6c308866f0ace0b6417182ef01ee18a431788d885df0d6c1a988aa81ef01ec36280f705cb193c41840f7834601ec362827300321fc43fc87a10f7e369407b853d0d1a0a34452839510f10b8e41e8845107620e41c1862285b3082c11e429d80f6012c23b8431085e195c37c829d0d0619a214ec1c70282072213dc62900f61b1470a867100f61b140fd8837057220e413d829d0b7e20fc28e86ae8573171c35842b5804a006400f802310423f8c0d68810851f1d5415b427b841611ea048c0910d8a20cc41688311056208440c862906aa167429f864f1f0a155a139c83300f617fc83c425b89e613b441288270c9a12f440a80d103390906429838910a1038601680e0847b0fac2ec40dd8c72037211dc42f0a5508461f083b484070d8c1e141fd872a0e2a09ac033026907ee36589da83c7122482941e1891e37b20eec20b17f9075631d823a83a7119449141bf87c2415203dc68500f5017e235805e837700ac52e419188ba114a0c6c02b0ffd001e000800682f3161452d416f8c3a0fc209cc4271e1104d6138909a825b096c1a540ff8906162a07dc83300f701fc03d818c81d30774433886103c6217203dc091042201fc07d816f0b1e03a4048836900f604b45b6865707c2107c03382bf046e064401280ff05e209cc3018fb102f218f4218842f004634c4120814881ff019c03f81d50dc2078445c40fb812203a403d80fb01fe05bc49940ff86d235cc1f0845b0c2203fa07dc09101d201ec07d845703ee0da403386110c7e09ec1f08d7301ff17e435e40fb88b60242074c09103fa) (q (ReplayFast.packedGroup 6 0x3df46a382b505010b1e14b82c685b317bc24186ad05360b1e2c682c714c10b2e13282ca82bf1634150815f01d50b2e6858f6a8593275c7be89c4858f1d942e542b9890e336c2e08ab0856b1b0435d832d0c22352a087c015021d0a9619b82a483f7156c0fd405f8f32017a159c655094d0a9e0258a76832312240c841798ca605e2152c34106850a762438b60852726244bd86cd130d043e259810f09c90a46018803b006e2af205bc92d016e1f2c375893c851f1b9c36a893c8503104414089d90dd22722140c6e30dc21b6c4e34193806e064a07ac4cf01e9021e32e808683fb0a044b781fd13820e144e1428187de0e044b7427b830a054c139425580d228e2119c23316ba096461e423384aa0a92072c30902aa03920f2c15d1c8d0446088823281cb079407242738a6e299212dc033212109062da82df0a1508fe7358fa281af062c06b4239897212ec3d1422d8066053c72d8ea2836306c47d5421785021082108c3ff1209083e5648a7f16d508361278b16825f04bc70b420b9cd2361a08cc1190e4908260a9814f17b5081e66e8fa284071a4428541ff8d4e1d8a03cc4dd00f1031e14080c683eb146c28b81f483f7164481f41f78b1a1d220fac7891bb107ce0b9873c80070c240aa800283e33fc462d41ef8e4e1d7c1e641b18e720a540d8407b80f6099c58041ed8b2a41d20f5c5950e79077624b859701d907462208b78838f03c40dec5950b2e41d449840e781ce1cca0dcc2070cc61ec42ba41ab8d3a1c1c1e741038b22040a0d3c11518f60fec62d41a5893203b20bbcf0d0a15057e3b2822882af1a844df414384920baa056c165191500e601c825f0159003600681ea8283032452f80f6815b054405640f9823e03e209eccc50536149208cccdb1db104561fb8e0680330064182411380321a1a087c019021d044600c8208820f00640f64103803238b2080c0190bb903ee00c867881ef006475a40f1803238fa077c0190bad03b600c8478804f006401340eb84a61592074cfb30525039e3af8a6081c7094c26f40dd852e086c12584d881af055c0a140c385f60bf438640bb827a0924839404782ee011c78740ad8612024e6e081ea808f0064064804702be051452f81a1061a041c0888e8503de03c2045c515030a0bca044c5850bda024a001c0e70006038a03fc3b9051901ee136859880cf05ec7f74025853600dc743402388b231aa00fceeb1a32332a00cc0671042009400c801f00463f8c03f807b01161bac076407f80f602b42848825086210bc03f869b0d2202ec40e834901120dfc40f8301028234c43128815106a197432b8827045a20c2044c07b0d221a6c34f8088815b01ec409850d0c8a02b403f869f0d2202ec40e8391011302240259078817701ec348869b0d3e10c421782ff0c4a0ccc35f80bb0996195c10b40bb8c0e3522056c08b105102461338c288117019c410807b0dda1b6441781151069022601280230032007c7f1807b086210bc23986a30c4a20d46d080911911019e033808b00f6009400c801f0046209404481a3015a030c077835d0422204441a80bb0406107441886c506b63f8c04889730ccd02ee03d80c31a8a02ec52f40c3815a01ec05d881300ce006405184770862009400f8473004620747f180c301ae0cfc19a83db1ce6207c146838712b22062061c0250046006400f807b01123f8c40e81a30d8a1bdc41a809112e6030a06bc0ad00f6022c412864500ce01fc20e832b06d21a8c41886d11069022603d808b104a191405d8067011202b605d802303a201ea044c431085e035c056862506560222056c333067e106a033c0190176022c03d847708620094217801f08e6008c15f80670e061bdc08288251fc620d441786450122035c312865b1eba368405640d7804637a2033c2bf00f6019c11b80dd0c8a1a8c41a882908e603ac17482e7057e019c11b807b01ba1914351807f003202ec01280230da220c40fb84f509d23c9c297860901d203c44088091103a204c06b8bc681d703dc03f80eb105103de15f8067046e01ec06e86450d4620d2075c6d5105d03760458824818701ec03f8edb0e0220c205dc07b01161424412408b811601ec2188025003210bc00f8023017601fc06186590cee0f840df8fe301d620bc06e86e70c4a03b631d883081d716fc03d86770cb210c4217804b0ba6189441686430c76191c4158831103a1f143fb866481bb019c03d832b046e0afc164841d07722062061c835017620a403f807b0da2075441840bb811601ec0128019003e008c38186f70e0220bc41a8fe310620d6431580910b8a1dec40d881f07ba41a2056c4fd1541024607b80c2811701ec218842b004a006400f8023102e022c0df80bb106a024441784fd015a1b143808fe3106218ac33087ef0f9235c406e882b0c862ab4557868f0acd037605d882d00f606fc41a801f08e618cc359881b064e0b741ee8b910d6a03dc05c40ad80f601fc3678d511061024603d81bf106a1c0c71c807f015a20c2045c81700f6024402587031c7201fc41880dd01161a8a06ec835015b1b444144091902e02b415380dd06ca01ec23b8431003e11cc21686f71a0a108c78382b30121037623b843108e610b417482dd0121022e03d86470c86183c1748431085a35740258025003206fc6a684010b7e0df411f83bb0772) (ReplayFast.packedGroup 6 0x1e54061872301620aec3e38f5905320b0426b85a102f21692111c223213e2dac246837918d50e967f08b7c8447003c111839ba13e2f4a111d09f18e2123422c803116d6088c0b884a31ee231242f4824914f2182c2c180ec844700c422c80f9180d07b62468dd11e2603b407d81ec801f31740078b24837b06f4076400f98ba2ce462e8f99001e088c2e18b2e86970ea47c04223801e31741cd8b14801f31747cc8b2f0696427c62e8b15001e12341da400f98ba427c0078b15076603f41118767167a09441d2400f98ba3e64597800f18ba2b9a007c34b213e31742468b15001e0ed66db829515f21d740b881f59892013a007c3b300ba1204007852d1cae2cd40fa804f0e6e06147e5874d1e722c721d9c05d0902123422b849d1ea617a459e80f787fe03da1a5cc5d159107ae0b8834b03d603c21d7cbcf0de631821d6c04517790ea622b80c4874b0a5481b439b81560e662e78010872f03b40b481ea872b36840e341b3830a06ca1bcc45d06f10e367f080ef1f0d0236046848517dd0e0e524877686f3113c0c842f784b2064a0accb1905ee2c2a0a4c159014e369400a8148866b162419a434f8b52318a1a2c34518c500d601a81c8868b043c64d41e984c607340f487511dc5088e24686b7044509d61a28b54812b025413a43459852307c2d48c0680fb315c03e8b4083430afc0d0430b94f2326a13ac48d069d01f602a807c83bb17c413a4095891a117c04a8da103b90b463b482d080fb086c54a807c83430a34185890c82c72c8458d852d1f962c0a07bc2510361025624681630192409c75c8a5f01ee06841bc83450129077624681dc844730dc3cd82230a6907760ee8095812a0e32002cbf1000a313a0c1c40b0295033e5dd8b4f0066033a02dc5ed0b0a0a6c24383f704ce04f46fc8fdf0ed21d9c0c281830fa6336c3bc85a11a8633bc67c8383101e153c02d8e491b5a15da1c9c00117a90d860018c5a80171de4005428b856e0d841454391891603b218ec00118c909be137822c845f0004604400580063222000c48705420c7412e8005000208ba1c5c08b19310e260c28650870f33a4755438584ca15221aac35500662b82136c5531dd609b42d143838b0a40d21b7ca8d06dd044e24581128017121c00540e584d60392045c6c50115019672e8064838f11bc0e3419188de0642185c2bf06150cde0188336854b0cbc152405f82a2017a072c03301c9022e2df808a80b32a1c542805917c10c6e243831b18d90e0602e805515c50dfe1798c0286db121c1b6409b93d6279c57d809b15e10dee1508e0286e70a8403a436b96222cc44fd89f901350d5658789f113ea026c59340cf948a290c60c809b180100d608b817d00563202006cf970e5a1c943f08cdb090e203c00589770d560dac1aa400384d6033c39687290ea61d14001860d001a00d206fca7f096900d601a80de86df2a2404d8c9e859b16b4252424787ee097c16640b382ce299c059824906e23f1405440b3890e163415081cd048e02ca1b6c2a119ee2a8a1b5c17d1fa50d8e11b8a1484a7094c1b141138a1a044c288436995ea30642b48bfa819730742f780ca86cb02446a140cb85362bd460e8c0d099a032c0488fdc803f17b400f414982920ebc6ed4363839a0a721a4c3490a6109fe26687390fc209fc291880e842717b42c2829b00ba33147e087350d561e647bd852e837f144410981bf0389050e2f5868b1a86050c377435f8a22351c4e7435d95e63f2c57740b58f1a0a8405a435b854e374205ac4870e661f7405a8e2302fa1aac29a4349842614ba18cc7e106910906124824082631d7c18c4111826204421accc9700ba2eb2075c4c91ffd038e075875101c50cae3968713065632121aac9ff15a227f402c8ae48017336c0054311852a0c421a9c0dd19410d460b38c488597132c849427d87ee0b2a050d00b009d01960b380a104fa362c0a28edf02920f941bd83210c22186c03241c18aa607021a7c16302810d360ab8da11cf90d2e0b885111e42191424b80f11b420c0c089418f82e614320a3c15d031e051c835851084b709c412d43498b1a3bda1a1c6430ae21aa2117c22f01610d0612480a88677059c20b849109c21f3c7958da11daa3b4a19bc02f005a2f1219ac25d1b250cc61158bc2865703ac027432781d63222190c37b0d0203b209ec5ed02790c665c38a6116bd0c5e77487251fc9088e39d822280b3016417e4311852e2ed206fc30902aa037a04dc26900b2026a187cb81191609a45b8430b84a228b44a542c78d5a0b1a02cc72d00b21c92183c2651a160272182c4ad18b50bde01e82f6860740946eb40f5863203d2179c29b090e163412781ef10061ccc1794301974631e42b2804e80b31dac3f08cdb00b10bee0b482fa85fb09a477a42fba04e297c81e8e1685ef154c6ef8eea803f161400f42f3800233e213fc42704fe1332177c42704fe303a005c2ef00150bc653c890885df203c293897685db18544ee42eb80ba08b201cc733010a1d3c01c410f890a0232010c021021d0b9600682ec840b19f4076405984d217b42c2829b090e16dc37a8cf9101e33144bb8fd90b9208147d2805907b21cfa13fc73b04fd0a06362828085c70ffc16fc297049e07bc6d842dd8d4e05dc5194273830a405c7538272856b2f74076427b84f6054c3a5428193ae))) (q (ReplayFast.packedGroup 6 0x3e042208cab02f22cca0d9c14f1cbd06360d98ea71d4505ae087814f02d631ec0c681bb18ce31bc63a844100ba14dc4928b188377043c0dd808b18d106ee02e86f318c211042638463149a2c4c2868c35023e05a41b0418d891603b46d0816b14de043c18a816f18ce071418e416b821e02ac0c681bb09160c540b5820a8377063402e810f037617ec34e8efd0946141c2638249045a31820ddc18d00ba043c06883af0217131c2318a4d087e142c25286ff05da042a0c6c10f18be118c22084c7149a3e047ad8efd186631a41378c6c821f00cc219800f021e08dc0df818d18de06ec24584a303c617ec18d41e3891603b45348c6f006605bc18d81c582ae39f20ddcd870e4a336c0df810f0866003c0c68c6f037631a20c6c10f037e361c3928cdb031906fe6c3872519b6071402e83a70de610cc00781e3033e06fa0f1ced919710716219800f0156004422b81e3211607120f1c0ab0f0a00420e2ccb11952022c65741bf9db22cea0c6c433001e06320ddc2a11de106366bc8ce282b717ec0d5410f852a1c3c6c3872519b6338c219800f195d03f62f5822881bf121c1218d7c819b121c1508cf71cf101ce3bb87c100e61f3a046c0c9197100d60648ca0804300d47c08020804703246574021804600840648c7101be32e2011c021006a07b40fc8f811936018c65b4021806a00cc6e8900d0d0a008c01084a503da17a419a8c9e8043008c010900d18c5008e01a81c50156008c0f6806300223e640bf40238042023401182010609008e04680211e2612fc25b815d019a374428a80c9006a07146a38c7b0d5a008c30081eb11f5008e24e8fe11f16008c21380551f3e27344e889cf0f16145c15c408d8042032463c40218956037c28a80c9038a00cc6e8815d1e26403434280cd096e132425f810f01fa3fc434e86930d7600840aa82bb0e4a336c3ba817d1e76006c4a140219506320c6478e7d1612321c0468e2e8037006c25f865d1f16008483a80ed0a8e078a07ec0c9197d037e0e2824f00aa10ec67c403588c600d206cc0fd193500d606c80df0066003c650836f18c611746498481193e115c0e2815d006a406463f872704b500d6209909f02b63c1401a8487090a327206cc0df038a036422b80ab002210cc0078cbf18f216a422e8cae81b3115c0558011090e036414d8c7714da29c422e87e918d641f40dd40df8532071422b848701be036414d80c9015600446bc40df8532117423180c908ae037c2fe8d0108ea28cc63f81551ba20574789869d037e23dc47c84f1051e328a06fc1c500662a345448a8f19262a2c63184cd01be1a2439a818d0f3219d42b981fb03e631fc15dc15507090a6623180c908ae0a643988ca08533117423180c91942032422b81c518f202ac6578481062203660198d7d09621ccc393878d01b23cb20e2c0450389088e0648b1e838b40340e28b2483f3422c70d84c71b6610fc2858173068507c60648b3e838b02ac02281c500c607c400880951f322cc20f8c0ab038a00443d281c483db17f425241c5808a071458a41eb82aa07c20e2c70f008a10cc0078b3a837317b458a4161981a011458d41118bda0b4c3b08e2281bb17b406e40c9801e0286246831480a312ac0f6404181920104028409588b22ce2028c1611c2e0442007c0510596003a028c0ab012a003e3fe8051193e02840078051213e0e341a78c928143003c0dc80a0818b310c08e40a180a22de2007c05117c60144007909f068900d601a81c4801f427c062800f00a22de4246849f08ae0b040508c62818b01440628c9b001e014402a86f3182d031602880c5193506d624681bc818b003c028848d018a014424680ab03f22a3c0de40c5805a2d3c6db80f880a301445f981b500a2003c11181eb05320e340628cac83d712346d08b8b2002012c0f542999ab205fa111c1b500a2003c1118055071a05fc73780c51841088e0da805103722e2a0e3c0fd0e36047461441b580a22fcc028800f036a2aa455281ec836b427c65b81b508ae3d4c6148c7702f233020dac03101f230a20bfc4591959023622c8485006201543c8878b0f261e7466d87950e461dd405887c71eb2147c29482c505861bba028c08d00a2125c0da834b02fe2fa20dac051036a06e624b8394836b2d24046c08d036a0144007838d038e125c0628da10371071e22c8a9903732a5c0f641b5801e0234028849702fe01543c28e6f018a307a046c051001e023424b81b50d4a4004025822314e607aa0daca1d143607b2046c051011a003a0bfc45d09c20e0a046c38d092e14542df808d010e292c14c8b54811b2dfc54c81c6810f11642408031023e0474640871d0e3605fc3c68cdb0f2a10e421b8ce30f8e0aec2a781b880a30144043808d0735021e02880870b52043c7cc8ca8810f021c84f823714e607b2043c0510156021c1cc8c70810f003c028805501561bcc1cc8c0680a301445a4848d146e28ec0de4051891a014404381b48447127c160845719be013a043c46f1e5606f40438a98836b3e645bf4051891a003c11181b500a22a7454f81bc80a333cc22c848d057e00c403b80f9009e01240288299058305c46244299949e06f20dacb8508b200c407c8a1b143a07b45aa4179823e061480b8ea70369030e22c84810062109c02a89311bb612dc34284370f221e2c3c987d719b6) (q (ReplayFast.packedGroup 6 0x2dc200dc16b008611a406480010bf6009c5108b83091201cc034801b03b5009e0648001004e06560a08b7e804f05ac0228061019200040138b5116fa303c18c8738804f010c234848900d2076c227801b8fc6138c02580ed054e009c2c9801b0a15061e31086130ab60d5a0b5c001159200040648b8d000201340c38a1b143a056c0ca85fd02d605dc06341b18b2641da0cac001009a07fc2de827702d5061e34e86a702c205ae243805500022dac5c78b730bde0fe412681b082c3000402685fd04ee3a220a0c45d00e504ce22c80c4825f122c7c0900102e23c8428884e709e63f1c1a4403b8076116407c412381922fd2090cf19040a14ba08ec0ab01920adc2b541198436091a087c48706f5042e5f68cf317cd03f607384cc8197032c60040fb80022e2a07acecd099903ce0008b6a81bf00045c740d998f62efc5b340cf80022e12066c00116a9026e2c280fc80c300040648b8c804300045bf401180022b22007c05505363f02006c00116f1001622e87768003026c179800f019e0014261800d00560004245809b090e0e441568da11f0205f422b84d100c205340828117028203d473e4005801e033c0028f8108c62f8c04d870f0156003c0678f8108ae00140088bd2801b003c06640018002003404d85bf001e033c00280ab073a1fac5748bd500422f92068c0ed00eb03ec0ca402180220b3c22b807317d1003604d8487001e033c05582bf05360084134807501a21fac006803706a90346010809b00b309a46b48dff029a1a14020c09d19ae264a010c00f000a00841ce8ae8804300ac04d82070999003e064800f000a11a4022907b1d423e045fa8bbd17ee022c5f7400f81a200dc010804100b208fc219800f000a03645eb405980820084068800500b2037c06cc12317850166020804500b20344219800f000a2f045f68edd177e2fc45fc827b1fe22f7a020c1330396010412a80d10866003c06c805d195e034412a8021012e036402e823306563daa06cc25500420344219800f015608c47b5872d0e4a1c4c66d830119f20c446718cae80430084034846101b204cc7524021804203660688433001e00145fa870f17a500862349063008a0344079870f0866003c12785c3190e10cc00785c3052a008413e80d90bd22a0465540f3a0c6011406880370866003c62d80f318de302c240805d04b2054c06c8e9b18ea05f408540f381e6316a085c48b070d03ce25680d080b33a8402c40df8e1e034206ccf6b0e4a336c219800f0ac23bc414a8c6e80b30344219800f000a03643878433001e016206cc39317ad034600280d101b203cc802844303a6130406f822717a228c4245855f072503ce63180df85e60366064800501b20324068819f193903668028bf481a314540678ea1000a11045f140cf873a033c002800117e5033e06780cd01360014068900509f20cc4068846303d90346068839d019e00145e940d181a202ac3d540d1819a026c2438373000a02ac06880d917c604bc17d40d9819a026c1ce800504562f12068c005073a09645ec40cf85e6026a000c001013503361ce800515cd026e064839d00b32fd4002cf990009009610180eb0c4900860648c22800b032401080051856009400280210156307c02c8c17059e033a02cc0cd004b0084002805901922bf4012800115f50096002805900422bdc01285fd004227b44f4803301a20b74090809b0e661c9c079809e813700840648ed915f9009601080c915fa00cc04d8af1004a06fc57a40cf980e307c0128c1680b3016400280210192036422080df0882033c085802503d60464796410b804200cc6008cc5049e1ccc393809f02aa3fc40b040cf8882008406880970216033c1178025849e0092085c0c90042037e60585c3183503660648005004230ac0028187004200046144059800a00840648c2300b204942fe800118410166010800501920dfc611400581b20164085805d01be00145268441160a0e24596410b81b2037c002805902162934220810f0de632241358b06821f2934220814f0066027c116872d160e1c4c193410b80b205a46d940cd80aa2934066804e81bf1fac02c40d9800a121c02a80d9048602c206cc2a1000b01643f580d900b2053c064800519562ccc242818509a10016064814f00660344240805d08c6131c5268e13002a1bcc74d8b3702fa047c0a28169000903662208059821e00d402c810f01b204942fe816a81b3037c02e810f01b227dc4f986f316460e4403c81c500022c9a06cc0df021e00cc0858457023a03e406c871a8217037c02c810f021605ae0008c9e821717f424e84751466053c0198ed90e661c9c04f825918fd037e0078059021e325c0858b210542037a085c00f192e11a40cf908b0716324202cc0c9021e053c01980d102d6042c0dd81b300b22934220891306d610f404f405980b232520d9c10f02d6042c0d981bb029e00cc04b81bf1922303c39987270cd6027a0dfc4c708c610fc166850a83770a6c10541b3891605ac085829b062a128c10585e90536043c0a7803301a2025c02c8c9f0bf617d464c8279013d042e0b5810f029e042c2458e5f062a325a085c1b302d6042c08780ab06b23274653822d04ca0804641410b836605ac2638463149a10fc28584a50b5a042c62b8cbd196a098417541b382d6043c0d98c9708c6) (ReplayFast.packedGroup 6 0xba417087d70f3a050a06cc427090a0362070c0df018e3e6401680550d5a006c2c284850a2a032400080cd16f22dfc213845902ba14341af84b701b3393421b851708e1031e00d859b0002118c0fc8b54818301140648001171a00045aa80938116037a033c0011692019c0498d0f17a5024e0338bd300ce024c1d681131e7a03645ed4093809e145404981850312068c060847f0036166c0558553084a24d448081ad061a067447940c188fe2f8a033c0c90182019c5e082c101f62f2a033c0c100ce031c1608bbc8183019c049901707ee0ffc399878d01820fdc0638fcb17b5031e00d8569009d030600d80c917be2fe423f8fcb02f61a7c5f3850f1795019e04980c900ce2bac0228dc5178205ec1fb8bde80cf019c0d18e1f058203ec56d406780ce062456c406781260afc01380c107ee019c2028dc480cf024c1fb806715bd03060d3813b15d9024e06380c917ea024c6878bd3021e024e23f804f0036030404981231f3203841c0836c81c33eec173812481272f8c00d80c901c22f5c131809301f503865e9801b04c604c2060c0c701ce03f4060847f179e3cf40708bd881fb039c063810b1a1e0b047e5810d149a121400d80c917ce2f645dd826701f9042e23f8bc481cf031c0738d0f003629e408580c701ce343c79e83251255043e02483410261039e073811d021b031c62d80e1021a2f0a073c0c702160bfc0558fcb02f6039c518873d0c260c8c0bd85150a220eac0a4830d1b85039e0638fcb01ce006c064815a8217031c085801b0192043c7e5813b02b703045e58adb0b0a17b400786ad00ce2f32060c01b04c6030407d413b82f63712087c10b019202ac7e5817b1e7a2f0c5eb8dc508fe2b745e78055084e04ec12482b7039a0a84087829d0a3626a209dc01b1e7a11fc5e7817b01922f5c7e58bc3078e1a14725410b97b6042c0634131803617b4477800b0ecd044e0278d0f05822ee2085c0e10216013c086c0c90156343c5eb82b70542247a085c2bf023903f60c2807881f7031c00d80c901f62f040228f9908fe042c57540fb818e006c2b4847f01ce2b6457081710fbe007a073c189018d0386063818901b3031c00d847f1f322b9c5f48be308b2095a063c001169103060c284850192000403c8b4b019212140c2807908fe2f9c049c09303122baa049c01b019212140c280790436405c679873917da1dac16a8fe080f3006c14d8742808f16442c985a720ed00e6288869320ea143200dc0390036010e19481808037006c03980388037010c01c80470036062458b401b808e01e401c801b031207c200dc46d003501e6023803903122cc2023c047008631da023c03908fe032465f801b0d1205fc64f40438072010c5ad8f3d02ce044a021c03905f232dc0218469167200e468a804308ae30a400d802f01f22fca021d08b198200e425285e900363cf464580c902be32fa01cc001171603240008b8d1fe2000401c85fd024a3f84562801b008607b4789815d09e6070c0be825316e5010e7f880390bfa049400080430fd6131c6d98efd029a2e3c5aa8b73159209cc5c2404380720afc00083630086122c1c880790699010e01c85fd1fc200045bf839d007217f40928001159200045aa8b8516f200ec5a440398072010c0b9810c8087006c0eb80ab007203cc02280c90002083c11a804716ea097c14a8042808f03cc00d829b01fa00e4022801b03ae08d4000820f015603cc0648ac104be010e15b828712ad00e606480010072122c0238a1114de128c07685fb0085011e030803901920504023403980c2006c0008039169a2d4c0498b57177e11b45a8409385b2006a02ec5ef058d00e60308ff10192000401c8b69030a017421081a718f614dc356895316c6272a02ec01b000206fc5b2803d030a3fc462d8a6f0d8a1a742fd81ab1dfa0364251854d096e132c2838b45049205441848dd90e6602143a78092807301847f8801b007232240738c0e804f303c14d802680730184064801b03ae000412f83f700ba00e45c485ef11de04c43b440398002017450c806100362efc2fd81ab1dfa2df42a684b70996331401c8b4680bb0fdc00d825f1fe203240eb818501560adc143829512a238044b24047803600042368b7e8037013c00d8d1d008d01360b7823a808f011c00d8d0f009a01cc636404d80ba0134645405d9f96006a026c01b008e0b0402e837d019201340b3813b1bb624c476f84b7018201cc5988beb196603843a084cc80e70644034c48908ba113a02eca5303223082026c1890035011e00d81891672011c00d8d15149a0b045f98c9f08b2071a023ccb7003602ac52682c1193e30a401d804717e5009e2f780268037006c07d40278e6e1edc39c87e1090e1ab429b8185053e08a200dc16100022dac0b5804500c2000400d80270bd2012c2fd8b8f00ba0a6c0648001009a2d5450e83ff1eaa16341268fc116e61ab40638b85008705bc0e240278036018414d816b008a11a40b080c9000202ac1128a8108ea0adc66287390ed6009c4d780690086013472889910492351c47786d9137101a60268e648087331439c876b00022d5c816804d03fe323a013c475000217bc0268e65171d006e0308001003617a42f78fe11706013450b815a8037018414d816b008a11a4000801b1fc22a041d28b511de21ce43b58ff1205a)))) (q (q (ReplayFast.packedGroup 6 0x17b4017856900aa11fc002848702f63f2c7f780f7188d00be013801b033e11fc0078005001a27cc19d8162801f003c0028023004e003400d80c908fe067c09789f315ea0cec09e8b20801f001400680230536006c2f680270192133439c876b1bf211fc0978c16800b0034011829b003617b42c28487004e002c245800504ce00bc2668089001e128407a87330e721cd435587d30ed61f843cc852f0b42135408887c7101a1f347d2402f804600140168027019204bc0cf8af8800b006c00680230bda1614002804f04c6059c0634005804e006c245800d004617b42c28fcb005e1334044800f0e6a15cc3558799000a14bc26a87c7190900be7e58027033e2c72011c0c90046009c064812f1856009c064812f1a2a00bc01d804b0676006c00580c9195e021c5fa403b8036002c0648fe1195e2fd40438c2a805f009c064819f1675009e00580c9004e00bc0c48b36805f009c006800b003616142f6847f005e32240bd8fcb1b8a2c1c5918263018d00be23f8027001a002c00d802f164601147c88c15027a3242017c00d0036099c017802d009100be006801b0bda1614013800b1c3e05c416080c7160d00b6006805b0035009e006802d0536006c0058027191217b426687390ed637e40248171007500b6005808c804f0034005801b01923f2c0138c4f08fe00bc10d8c9d0aa607a2013c17b001a006c2f684cd0e661f4c81c8510801b0034016800b18e1003600d8061098e0034687802d00160c2c79e8c890996009c5f780e3009d0186498800c8093002c613402d801a006c064859b091603b40168f3d16b601247c0402d801a03240978c07005a0184006819f0916345458a813317a50186006847f18c500b6016800d003603242cd8f3d09162d6c7c080ed0093012427380750a15012609080ec805b29bc006833b18d500360008b6b001600045c280010916067c0168049001a2b245aa8459018a0e745a4400d8fd60032024c7eb001a067c245853305960a4480085e91f02115c000801b01920504562859b0092142c0c780d08093009c00d84b7016a10da016c00101920652013c0610016032406c8a6f18ea11fc68a848b033e04bc6338bd716320cec605813318dd002e1ce802d0312002c23f8b25005a11fc00580d918c6009c01681670077006c2b481f4804f002c06f802c804711fc650400b805a0364064800b18f2006c016802701b208040058c5b0b0a024c0b381f4801700b403980271bb61a1410080d90312006c01185ed0076030c00582491a3601ea01dc027005a24c425b801b003e17b46ed86850402002c12482670152012461e4023805a01cc033802d0312006c0648023167600ec679804f058230aa01acc0d1f960da2013c02d01b200d401380c1180d00d6013801b00f2161401a80c1005a166c2f6829b00fa1ab4114800f0fba1f4c763836503120d7203ec079003617b40138035018200b40c4807315fe030c6124027803601e401a80c90156009c14d8c0f05de1ce43f0880f056e0212013c02d004e371463d853700f21ab40c280c10a2a03240558ddb1a8e15fc4a7830d1aa606744e581a91281009e03c80c1005a05ec210802680f300d401680b100f20624064802d00ce2c6401d807318dd01e6058808b006a00b4033801b019201f40d3807902ce05e42f88dc516160704111407d8162022c01a802d00ce006c064817b1b8a24c425b8159023e05e403e40b1811600d4060801b0192302c6178bff0be216aa045c0c1005a006c064859b0092022c60580b102fa370c4988ddb063e02a2058c0c100360324617802d1f96304c1fc81dc811703040168fcb0842069c0168fcb00f214dc4944079805a019c0648c8f02a2059c0588dc5168100d60458035018200b400d859b08fe03340598fcb0842009c0c480ca804f145400d80c9034e009c63d8c5b0d5a1a2c29b89cb1a8e2722013c185090a006c03c80270e2102ce6238bfb004e30c2045c035018200b40648d0f08fe311c5fd808b188900d6016847f01c200d40eb80c1005a006c2cd80b281c3036401640df88fe00d206ccf3d030102ce06c8dc5016615a41b48027165502ce016847f018230040c280b281b3059c0164079822a01e2066c0c1005a032405580cd1b8a3e440a680d91836319c1ac818d194d036623f802c819b0304016806708fe032460d8c67165205e465340c78036154c28684b70b3e346477540c1805a3dc46d2801502e2006c2cd850d1bce1442058c185023e24fc80b40939262376c25b868504d9002e00d8ff300161f42016cf99005a024c030800116d600041508485008a2b1405887350f322dfc00d8001159215a40278a4d16f209fc3e34093819200045c68f99005a006c2cd82750036019c01680f300020a8405580c9056e14542cd81851de21ce43f0880f010a0bbc04988fd05160c340ce8a4d11e2047c561409380020742042c519124100b604990590126019c83d8001010a115c564802d01f20332042c09300ce000483d85ff1fc22b1406080cd00360004751811f0e6602143a78b7f007608045bc8b73149a131c21f804f02da153417240c18126000483d8ac8812703240008b8d00ce024c06080011592037c356801b0bd6161428a80c90002015401680c701c2115c22e80cd16f22dfc0ae8f13096e13cc21b80d91f6e07243c8828116e6) (q (ReplayFast.packedGroup 6 0x8a00dc01f00410036005805b00323e440068189004500360078021000a053c62e846904d23cb439687d70e4a109c030806700820124252801b004e10a467780ff0c02140c2a8854f0d8a20041fb8311060d002e039805b007600f4234800d001612242278fe1008e2c22005c03d08d2129400c800f002a008c0a7803d08d2002c00c87fd00c217a400a80231e5a1cac3a6872d0f3a11a401681a30a6e0ffc35681b70de2045c32f84ff0a0212bc272833d043e1b044e5403d802a008c0048f99009900ee2fe8fe10079006600c87eb00b500660a38011033e122c02c80190046368401d81bc80b301640cf800880b301dc00c838d00fa01361d38066801717ec005849c807b005401185fd024a002401ac067059e016a00cc7eb003100ce2c280b2803300642458021010e02bc026401980c2002400f80230032016c167814100cd0066030801f0046051c0048f8108ae1174033800500223bfc02c807c8013017400c8ae70952281c00482af00660cb470c403380120abc0938009055e00cc0498f6f06263862019c09300e100260048b39006a2cec0dc80df00322b9c04e8035162a024c16f83f707fe2c747b48b3c8033006406f8033007a123c049803505ea2be40a780ed0a160c542868685164a05a4213809f0e5a1ca439587810e9a025467a8fe108ae023c0c980bb0a9e2c545008a05165e2c7423e83f7025a0e8c18b823901b6017a04ac58301be00f42f48d8f0175024e06f80c3096e131c592809304d23d7c16b805c8127037c2638b250012030406484b70126025421b40938012132c574809301be1e4c397803d01be0a8c17a8af881933e64597401980322cd204ecaf9091e035c0f0818b0fb500f601a800904ba083200cc03d159202ec12e80c30fd62c9402e807301761d6439687d7013a281c07880190b06165483b86850b4217a42f886971679030e01a8b14813b00d458a8b3b013a02ec02e80c30fb21cbc17e8faf15cd030e05d85ed0b0a168402e809d06fa051c57c8faf15ce0bf40a7872d0e260b7c0618a471e4633c41fe83f31fee073c3ab8220813b051c57c80bb163a0fdc0a9809d0e5a1dac7f38b3a8177002459c406da002122c0cd838f00da08f405e403580122ce406f805d1e7e115c231801d1649002607080cb15f22c5400480cf162a032400480cd006a02ec06e80cb15f200f4011848f159a032456589e3009a2b1c15a85370d5a272c10b898881bb00f405d8b15049a3fc456040bb962a032400480cd05be2cea01ac0cb15f200d401e8abf161a0b8c5854009806a17ec34e870701762c9402784450ac6002409b40bb8bf6129422b8035007a02ec55f803d0bf6129422b80bb13c2037407140bb8bf602ea071c69d0bf61c1c01e80231582031c0c381b081bb1a7428584b70a2205342fd84a508ae1c1c01e82f7004605dc06340cb85ea017201ac0c9167600f456480350d3a038406e8b14806b038458a805d091e032c01a80ed0b4e0376523814d0a2100d601e80dd15821a9c07089e30196012c58a805d02ee00f456681a5006a2b1a070ce6100b9037606e805c81bf00f456440dd807a2b2424780df05ea037206fcd01162903760648af902a6291c59d40cd819a2cf2067c3ff167903362f78b3a81971df402e40c9820e017205dc69d0175031e24780ec818b0c840cc83e3017900f601e80d9162902360b280a2807b0d440278043167200f4062808d091a127a062cf3f007b0314592803d08ae37ca062c2bf03ae010c19c40c3849e0a5c0f782d0818300dc0158b24816b122c6d0850d095e3b4a026c15700e6122c076804d020502ce1348ff91b2502c62d78424811b02c400f808c8163005404940a99bde19fc1c7407582d20c82039c04b0efa00ea032c105000a05cc3be848f1ff6180415782b114e604aa031c063004100563fe806100e6019400a40739e7a00560548075009e01cc00280a90b7e0adc00a8fbb0436092c11a89568153005468d4075852e0012039c0151f76017200ac073050a369400a81e480e701cc00884691a2a0a0c027807305060a1407480750bf6049203ac0050b7e0adc1428421034e01ec14b899d061201f2039c00500e60a1414b8a611a0e017400880a900f501ce141804e803f059c0fa80d9003e062423f807301ba01d200fc0d9000a410c00f40ab86e2060a054c7670231000600089788127000456a408d80022b5a045c001174902260008b9c810f0004515408580022e5a03ec001172501ee0008ba880f300045cc407580022b3a039c0011741019e0008bae80c300045da405d80022b4a02dc001175501560008b948093000451440418002289201dc001144d00d6241805c805f16fc1ff86ad0a6e0b22016c001176d009e1348040804700045a1402180022eca00dc5e9094900460008b9a801f00045d8400b8d3a002a006c2450009002e23a82410a0d00165d18001819200040028f99171a00140108005004e003400d800b0916008c007821308b20042013c005019200045c68045004e008c007800500022dcc0168b54804f002c00d80c9001a0afc2cd84690916127410086008017001400580ce80470014006800b0036032400084410fd62e1c5638a4d0ad22d7a007c00116f20016006801b0192166c0138023000a003c23f819f025e00d423f800f000a31fc00d8023001a) (ReplayFast.packedGroup 6 0x1164005803f143a2dcc08f8e8b07ee099c38e87210fa61dfc3c6874d1c5e12dc28586850b420e8c1cf85ed015636e45c6400b800a116402b80eb00e600c421984271e5a00541d381391d1a40a401987250a9e2fd4010830317dd001e00d802d01da10cc0758039000a00f4100830f190a2dfc5f483f7000e3cb408f804f0e561d340d7817d0016115c03e8f530bd20b7c657400b800a00f40168b7f1e5a1ca43a2871f023e00c473790730106014c10a806b14a2002a020c02d01da001401e80411f2a0042020c01b01223f842e6806e807f2d2401ec01b086600141a88a7f084a00fc17840218c6a1e54002847d00423cbc2c382b2806f002400dc01f0bf6006c32c8657067e0ccc0428055016e2ada00dc01f0096011c047400782aa152439487450e3e1cb43a983090436001c0f380e5086a020200bc097002e000c0024017810a309a009c037006500465fb8b8f1dfe32c2007c425007e006c484400d810a2d52001c003028e2d52001c00f00f613540a3803b13be1c943ca8003183e28bc0068c2a801f051c22c8003183d002600783510011003e04c8011004600b47e58175002e1f94009803f007629fc21282f1001e109453f803f17c6305c2bd890900f201041b382111379005e7e581750022007c01180350bd20014014803b066e115c2c4840306a6013a008c02d002201d2004c03500920294004803b14fe00fc481401380120232008c01f00a2007c7cc817b0146004c008803d002e008c7e5842500e617442a58aa90e7900d601a8249014a002401d8251006a092405280090076029c12680ac806b00d4127803504ba019201acb8b04a200d202fc5ed052e0944169404180ee04fa01fc0770081002601f8008806717b4019402f8d8a00ba02ec067072d0056034801480b701a42494045857a1eca021c5471da500ee7cc8018807315142b34019873a006402d40218c6a015c23e844b08921d1c29f8505056500660228019001e041401083a70002017401d8039036a060400f859b040201ba010c001004100e603180430075008604280608033011400c8085006a003c1d38020803300b400c802109460d4401c805180a208040c04051808601ba01cc0770082003c21987e50be6021c2128537126a241c53c801a8033003c219810500be007c7b88da502e20b040588013002e004400c87b90071006600c808a801f008c02840018002003c036407f801e01fa048c4950001023e06380008117003c6df4089801e144a043c00f18f5021617a800080fb33d4000407b87a2000203cc109000101d61bb800080e3347c000406f801e1802035c0bf0001019e24d800080cb003c63b4063801e31ca030c00f1809017e0078a7280bb003c535405b801e2f4a02cc00f08410156007842280a3003c631404d801e0a32024c00f051101160078c6a8083003c11a403d99aa000201dc00f16d100d60078b6a805b123c000402780de0002011c937000100860078c06803b30ac2f68c288037003c53f8c768033003c0324011800234d466a400b8296002c0a2400f80021ea40008f3f0002004406c802100e6123c00c800f054a1174231909f00361b040118027068e05a4207850d09e202da008c001091e004484f801f01a2000484f801b001e1b04014846308ba115c06c8021091e17a401680bd0316007401a802716aa2e345c2868b0a6e251201ac001004209c412280090056118c22e80d9091e03b42888583029a363c3458026803b00845b9801d18fd00b6014909f0036003c360846308ae0364010801105b60b840168c8f16e6007428581df09e20aaa016c001091e00a406282e105b6427c00d800f0d82118c22e80d9004207f43f380b7004d00a679f8000804f000412280091962328c3f68b8e80470004122800908aa2a3c54c87ed1439008600087a9000201cc24780190022003c152801f0bf233045548cbf00361b041a38cb70d5a0084614853712710086000818b0fe9007e3be8000803702a40004019800201ac0cb80b8802b2a6451d83a7151d00467308000801f000424782a9033202f2006c00103b2066c24c8fd301e20f4435c81010b2a290403a80b480170ec47384005800209140044003874200061ce800101420014008800b0012000423f802308c6293400c807d009e047c001807b037e0804007400b88820002002d00d0003000401d805b0002002c00280d90045001603180108003016c002800b001a005400080210036004401b80610b0a17b46e98d928037002c008808700a1000600680230042002c0068015003e00446d282c10052018424684a3093e00042f4845720b5005612480150036008c7b880890122098c03c8fcb00a9006e1278015849202140458f7104ba008a006c005001a002403e8015004604a401b859b084e006c02b84591cda009c6d1846707aa3d7c608872d0e4a086410e811b01aa12e425d87130f2a1c342a085570f8634a42268653198e1dcc38c83751e45009e00a802304ca3fc403d401b8016004403384891fc21174227835a801b0114008800b80fa0064005800d004e11a483d90110036008c007c14f00c20084007802d0a6e1ab409a807b02d23f246a3894e803711a4808801b00c1009e0068f990012036401a8022801b002c02d800d1f320024013804d004601cc04381b4804f0024030801b009a))) (q (ReplayFast.packedGroup 4 0x6c64f800d0046006c01a8001000600146d1872d0fc2004414b809b010a3052008c003000a003400d80351b461cb43b583ff00bd0036006800b800e000c00d800a801f01bc7f0400d8006006c042800916aa000400386c500de2e140178b8c801717c42f78cbe800f006c004801f000e3f24001801b006a03bc005800700e601fc05b865700b9002e48889190da21b643658915121a075448b40078036013400186c5010a016401a80050076007c077891112321b640d040038046006c0058009010a001c61680070fca006c0428c290036001401d8085001a277c39687e10006309c615801d0026120c22c8c1f0eda0242005c007010a305a003c39d00460014003802908ae3e640058be31dfe324a005c023000e00dc5bc4007800a00a422e8019000e025c01e8014800f003c1ce801b000e068c005800f04020e74002802908ba0064003820916e6054401f400f873a0014014845d0032115c008801b086600141a8803d137a003a005c20101a60052003cf99000e0e7400a80050036002c1d38bf2802b006c0048b8a8017006c6564007873a001401d8073005a03b4020820101d6002c003802700d2024420b805b0a8e176c20c8043004a41d4038832f0a12011433e80890e11002e0028041007a03ac100802d01da160c039803100ae) (q (ReplayFast.packedGroup 2 0x3dac39687e1000207dc00140018036001c65f8085000e30ac00986850002001c65c8003010a14dc0044013801a006c01a80111ed61cb43eb800b2065002600186c5005a000400382b5003600d40048fc900b201341494011800a0034015800b0046006c00380030022329419a86850d163f2464140118046) (ReplayFast.packedGroup 1 0x700061b14002801b0002003c00c4001801a002c000800305c6003400880170016003400d8011006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22670 : (runProg 6 (evenMask 217) (s22670,get4 s22670 0) p22670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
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
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h46 h52 h72 h77 h85 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u110 (R u104 (R u101 Z1933 101) 104) 110)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u109 := (R u110 (R u101 (R u77 Z2311 77) 101) 110)
  have u112 := (R u110 (R u108 (R u104 Z2472 104) 108) 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s22670 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z935,(R (R Z6013 u52 52) u116 116),Z935,Z935⟩,⟨Z1629,Z7424,Z1629,Z1629⟩,(R Z2907 u116 116)⟩,⟨⟨(R Z164 u8 8),Z4364,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1139,Z6525,Z1139,Z1139⟩,⟨(R u37 Z1971 37),Z7694,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u27 Z522 27),(R (R Z4778 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6795,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R (R u108 Z2275 108) u112 112),Z3303⟩,⟨⟨Z731,Z5461,Z731,Z731⟩,⟨Z1502,Z7006,Z1502,Z1502⟩,Z2646,Z3603⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4008 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1013 u52 52),Z6100,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1656,Z7458,Z1656,Z1656⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4520,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u21 Z1164 21),Z6684,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u104 (R (R Z2060 u72 72) u102 102) 104),(R (R Z7764 u52 52) u116 116),(R u104 (R (R Z2060 u72 72) u102 102) 104),(R u104 (R (R Z2060 u72 72) u102 102) 104)⟩,(R u110 Z3201 110)⟩,⟨⟨Z579,(R (R (R Z4819 u8 8) u72 72) u112 112),Z579,Z579⟩,⟨Z1356,Z6839,Z1356,Z1356⟩,Z2392,Z3355⟩,⟨⟨Z775,Z5519,Z775,Z775⟩,⟨Z1525,Z7108,Z1525,Z1525⟩,(R Z2777 u38 38),Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4096 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z6305,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1760 u102 102),Z7519,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u121 Z2976 121)⟩,⟨⟨Z406,Z4620,Z406,Z406⟩,⟨Z1202,Z6720,Z1202,Z1202⟩,⟨(R u108 Z2145 108),(R (R Z7850 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3262⟩,⟨⟨(R u77 Z647 77),(R Z5041 u112 112),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u91 Z1390 91),Z6883,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u57 Z2497 57),Z3412⟩,⟨⟨(R Z824 u72 72),Z5606,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1546,Z7200,Z1546,Z1546⟩,Z2810,Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4264,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1107,(R (R Z6388 u52 52) u116 116),Z1107,Z1107⟩,⟨(R u108 Z1853 108),Z7647,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z481,Z4704,Z481,Z481⟩,⟨Z1236,Z6754,Z1236,Z1236⟩,(R u108 Z2201 108),Z3278⟩,⟨⟨(R u77 Z703 77),Z5338,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u91 Z1423 91),(R (R Z6955 u52 52) u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2585,Z3521⟩,⟨⟨Z898,Z5954,Z898,Z898⟩,⟨(R u91 Z1586 91),Z7248,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2853,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3881,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z964 91),Z6018,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1640,Z7431,Z1640,Z1640⟩,(R u57 Z2927 57)⟩,⟨⟨Z187,Z4408,Z187,Z187⟩,⟨(R Z1143 u85 85),(R (R Z6553 u52 52) u116 116),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z7723 u52 52) u116 116),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,Z3167⟩,⟨⟨(R u91 Z546 91),(R (R Z4793 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1324,(R (R Z6802 u52 52) u116 116),Z1324,Z1324⟩,(R u110 Z2374 110),(R Z3313 u112 112)⟩,⟨⟨(R u77 Z751 77),(R Z5493 u112 112),(R u77 Z751 77),(R u77 Z751 77)⟩,⟨Z1507,Z7030,Z1507,Z1507⟩,(R u37 (R u21 Z2710 21) 37),Z3619⟩⟩,⟨⟨⟨Z35,(R (R (R Z4024 u8 8) u72 72) u112 112),Z35,Z35⟩,⟨Z1021,(R (R Z6155 u52 52) u116 116),Z1021,Z1021⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7483 u52 52) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4540,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1182,(R (R Z6692 u52 52) u116 116),Z1182,Z1182⟩,⟨(R u57 Z2070 57),(R (R Z7787 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3206⟩,⟨⟨Z596,(R (R (R Z4852 u8 8) u72 72) u112 112),Z596,Z596⟩,⟨(R u27 Z1377 27),Z6846,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2401,Z3375⟩,⟨⟨Z789,(R Z5535 u112 112),Z789,Z789⟩,⟨Z1531,(R (R Z7124 u52 52) u116 116),Z1531,Z1531⟩,Z2784,Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4120,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,(R (R Z6333 u52 52) u116 116),Z1095,Z1095⟩,⟨Z1787,(R (R Z7535 u52 52) u116 116),Z1787,Z1787⟩,(R u121 Z2980 121)⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4648,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1214,(R (R Z6727 u52 52) u116 116),Z1214,Z1214⟩,(R u110 (R u108 Z2155 108) 110),Z3266⟩,⟨⟨(R (R u77 (R Z669 u69 69) 77) u109 109),Z5104,(R (R u77 (R Z669 u69 69) 77) u109 109),(R (R u77 (R Z669 u69 69) 77) u109 109)⟩,⟨(R u27 Z1395 27),(R (R Z6913 u52 52) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u121 Z2529 121),Z3432⟩,⟨⟨(R (R Z829 u72 72) u112 112),(R Z5736 u112 112),(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨(R u27 Z1554 27),(R (R Z7211 u52 52) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2829,Z3784⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4300,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1111,Z6460,Z1111,Z1111⟩,⟨(R u108 (R u104 Z1862 104) 108),Z7655,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,(R u108 Z3090 108)⟩,⟨⟨Z491,Z4724,Z491,Z491⟩,⟨Z1245,Z6761,Z1245,Z1245⟩,(R u108 Z2252 108),Z3282⟩,⟨⟨(R u110 (R u77 Z707 77) 110),Z5425,(R u110 (R u77 Z707 77) 110),(R u110 (R u77 Z707 77) 110)⟩,⟨(R u91 Z1427 91),Z6977,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2589 u116 116),Z3546⟩,⟨⟨Z906,Z5970,Z906,Z906⟩,⟨(R u91 Z1596 91),(R (R Z7261 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2859,Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3976 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z977 91),Z6056,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1644,Z7441,Z1644,Z1644⟩,(R u121 Z2931 121)⟩,⟨⟨Z191,(R Z4444 u112 112),Z191,Z191⟩,⟨Z1147,Z6566,Z1147,Z1147⟩,⟨(R u101 Z1995 101),Z7736,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u110 Z3187 110)⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4806 u8 8) u72 72) u112 112),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1344,Z6820,Z1344,Z1344⟩,(R (R u110 (R (R Z2379 u102 102) u109 109) 110) u112 112),Z3322⟩,⟨⟨Z755,Z5503,Z755,Z755⟩,⟨Z1512,Z7039,Z1512,Z1512⟩,(R u101 Z2732 101),Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4040 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,Z6188,Z1032,Z1032⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7502,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4564 u112 112),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1194,(R (R Z6697 u52 52) u116 116),Z1194,Z1194⟩,⟨(R u121 Z2100 121),(R (R Z7793 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3233⟩,⟨⟨Z605,(R (R Z4858 u8 8) u72 72),Z605,Z605⟩,⟨(R u91 Z1381 91),Z6853,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R Z2430 u109 109) u112 112),Z3382⟩,⟨⟨(R Z799 u8 8),Z5574,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1536,(R (R Z7163 u52 52) u116 116),Z1536,Z1536⟩,Z2794,Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4204,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1099 21),Z6338,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1813,(R (R Z7561 u52 52) u116 116),Z1813,Z1813⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z459,(R Z4664 u112 112),Z459,Z459⟩,⟨(R Z1224 u8 8),Z6743,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u110 Z2161 110),Z3270⟩,⟨⟨Z683,Z5208,Z683,Z683⟩,⟨(R u27 Z1399 27),Z6937,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2558,Z3491⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5785,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1564 27),Z7233,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2836,Z3810⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4316,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1115,(R (R Z6479 u52 52) u116 116),Z1115,Z1115⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7678 u52 52) u116 116),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨Z506,(R (R Z4737 u8 8) u72 72),Z506,Z506⟩,⟨(R Z1252 u72 72),Z6781,(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u108 Z2263 108),Z3289⟩,⟨⟨(R u110 Z712 110),Z5432,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1447,Z6983,Z1447,Z1447⟩,(R Z2593 u116 116),Z3568⟩,⟨⟨Z920,Z5989,Z920,Z920⟩,⟨Z1609,Z7285,Z1609,Z1609⟩,Z2874,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3992 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z995,Z6082,Z995,Z995⟩,⟨Z1652,Z7450,Z1652,Z1652⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4468,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1154,(R (R Z6588 u52 52) u116 116),Z1154,Z1154⟩,⟨(R u101 Z1999 101),Z7740,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z3195⟩,⟨⟨Z566,(R (R Z4812 u8 8) u72 72),Z566,Z566⟩,⟨Z1352,Z6827,Z1352,Z1352⟩,Z2385,Z3341⟩,⟨⟨(R u77 Z764 77),Z5508,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1518,Z7071,Z1518,Z1518⟩,(R Z2748 u85 85),Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4068,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1040 u116 116),(R (R Z6219 u52 52) u116 116),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1735 u38 38),Z7509,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R Z4596 u112 112),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R Z1198 u85 85),Z6706,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2126,(R (R Z7844 u52 52) u116 116),Z2126,Z2126⟩,Z3257⟩,⟨⟨(R u108 Z609 108),(R (R (R Z4888 u8 8) u72 72) u112 112),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1385 91),(R (R Z6878 u52 52) u116 116),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R Z2458 u44 44) u46 46),Z3388⟩,⟨⟨Z804,Z5583,Z804,Z804⟩,⟨Z1541,Z7190,Z1541,Z1541⟩,(R Z2803 u102 102),Z3756⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4244,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1103 21),Z6365,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1822,Z7633,Z1822,Z1822⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z472,Z4684,Z472,Z472⟩,⟨Z1229,Z6749,Z1229,Z1229⟩,Z2188,Z3274⟩,⟨⟨(R u77 Z699 77),Z5321,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u27 Z1403 27),Z6947,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2565 u52 52),Z3510⟩,⟨⟨Z884,(R Z5850 u112 112),Z884,Z884⟩,⟨(R u27 Z1572 27),Z7238,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2841,Z3817⟩⟩,⟨⟨⟨Z149,(R Z4344 u112 112),Z149,Z149⟩,⟨Z1135,(R (R Z6517 u52 52) u116 116),Z1135,Z1135⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u109 109),(R (R Z7683 u52 52) u116 116),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u109 109),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u109 109)⟩,(R u121 Z3136 121)⟩,⟨⟨Z510,(R (R Z4764 u8 8) u72 72),Z510,Z510⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6789 u52 52) u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R (R u108 Z2270 108) u112 112),Z3295⟩,⟨⟨(R u110 Z716 110),Z5452,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u77 Z1483 77),(R (R Z6997 u52 52) u116 116),(R u77 Z1483 77),(R u77 Z1483 77)⟩,(R Z2641 u116 116),Z3578⟩,⟨⟨Z931,Z5993,Z931,Z931⟩,⟨Z1621,Z7292,Z1621,Z1621⟩,(R u104 Z2895 104),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z941 27),(R (R Z6014 u52 52) u116 116),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1631,Z7425,Z1631,Z1631⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z166 u8 8),Z4368,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1140,Z6528,Z1140,Z1140⟩,⟨(R u37 Z1972 37),Z7695,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z3155 u109 109)⟩,⟨⟨(R u27 Z531 27),(R (R Z4784 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6796,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u37 Z2287 37),Z3305⟩,⟨⟨Z732,Z5462,Z732,Z732⟩,⟨Z1504,Z7008,Z1504,Z1504⟩,Z2700,Z3604⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4012 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1014 u52 52),Z6122,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1657,Z7459,Z1657,Z1657⟩,(R u121 Z2943 121)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4524,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1167,(R (R Z6689 u52 52) u116 116),Z1167,Z1167⟩,⟨(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u112 112),(R (R Z7765 u52 52) u116 116),(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u112 112)⟩,Z3202⟩,⟨⟨(R Z588 u44 44),(R (R Z4823 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1357,Z6843,Z1357,Z1357⟩,Z2394,Z3359⟩,⟨⟨Z777,Z5521,Z777,Z777⟩,⟨Z1526,(R (R Z7114 u52 52) u116 116),Z1526,Z1526⟩,(R Z2778 u38 38),Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4104,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6309,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z1761 u102 102),(R (R Z7527 u52 52) u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u1 Z408 1),(R Z4624 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1206,Z6721,Z1206,Z1206⟩,⟨(R u108 Z2147 108),(R (R Z7851 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3263⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z5065,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u91 Z1391 91),(R (R Z6897 u52 52) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u121 Z2516 121),Z3413⟩,⟨⟨(R (R Z825 u72 72) u112 112),Z5661,(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨Z1547,Z7203,Z1547,Z1547⟩,Z2811,Z3775⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4272,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1108,Z6390,Z1108,Z1108⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R Z7648 u52 52) u116 116),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,(R Z3074 u52 52)⟩,⟨⟨Z482,Z4712,Z482,Z482⟩,⟨Z1238,Z6755,Z1238,Z1238⟩,(R u108 Z2205 108),Z3279⟩,⟨⟨(R u110 (R u77 Z704 77) 110),Z5339,(R u110 (R u77 Z704 77) 110),(R u110 (R u77 Z704 77) 110)⟩,⟨(R u91 Z1424 91),Z6956,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2586,Z3524⟩,⟨⟨Z901,Z5956,Z901,Z901⟩,⟨(R u91 Z1590 91),(R (R Z7253 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2855,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3882,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z967 91),Z6026,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1641,Z7432,Z1641,Z1641⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z188 u72 72),Z4412,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1144 u85 85),(R (R Z6554 u52 52) u116 116),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z7727 u52 52) u116 116),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,Z3173⟩,⟨⟨(R u91 Z548 91),(R (R Z4799 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1329,Z6804,Z1329,Z1329⟩,(R (R u110 (R (R Z2376 u102 102) u109 109) 110) u112 112),(R Z3316 u112 112)⟩,⟨⟨(R u77 Z752 77),Z5494,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨Z1509,(R (R Z7031 u52 52) u116 116),Z1509,Z1509⟩,(R u37 Z2714 37),Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4028 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1026,(R (R Z6156 u52 52) u116 116),Z1026,Z1026⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7484 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z300,Z4544,Z300,Z300⟩,⟨Z1183,(R (R Z6693 u52 52) u116 116),Z1183,Z1183⟩,⟨(R u57 Z2074 57),Z7789,(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3211⟩,⟨⟨(R u108 Z598 108),(R (R Z4853 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1378 91),Z6847,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2406,Z3376⟩,⟨⟨Z793,Z5536,Z793,Z793⟩,⟨Z1533,(R (R Z7133 u52 52) u116 116),Z1533,Z1533⟩,Z2788,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4132,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1096 21),(R (R Z6334 u52 52) u116 116),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1788,Z7536,Z1788,Z1788⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z441 65),(R Z4652 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1219,Z6729,Z1219,Z1219⟩,(R u110 (R u108 Z2156 108) 110),Z3267⟩,⟨⟨(R (R u77 (R Z670 u69 69) 77) u109 109),(R Z5165 u112 112),(R (R u77 (R Z670 u69 69) 77) u109 109),(R (R u77 (R Z670 u69 69) 77) u109 109)⟩,⟨(R u27 Z1396 27),Z6915,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2537,Z3470⟩,⟨⟨Z830,(R Z5737 u112 112),Z830,Z830⟩,⟨(R u27 Z1558 27),Z7213,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2830,Z3786⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4304,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1112,Z6476,Z1112,Z1112⟩,⟨(R u37 Z1879 37),(R (R Z7656 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u108 Z3094 108)⟩,⟨⟨Z497,Z4728,Z497,Z497⟩,⟨(R Z1248 u72 72),Z6762,(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u108 Z2257 108),Z3283⟩,⟨⟨Z708,Z5428,Z708,Z708⟩,⟨(R u91 Z1428 91),(R (R Z6978 u52 52) u116 116),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2590 u116 116),Z3550⟩,⟨⟨Z908,Z5971,Z908,Z908⟩,⟨(R u91 Z1597 91),Z7262,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2861,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3980 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z980 91),Z6058,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1646,Z7442,Z1646,Z1646⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z192 u72 72),Z4448,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1148,Z6568,Z1148,Z1148⟩,⟨(R u101 Z1996 101),(R (R Z7737 u52 52) u116 116),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u110 Z3192 110)⟩,⟨⟨(R u91 Z557 91),(R (R Z4809 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1345,Z6824,Z1345,Z1345⟩,(R u110 (R (R Z2380 u102 102) u109 109) 110),Z3326⟩,⟨⟨Z758,Z5505,Z758,Z758⟩,⟨Z1513,(R (R Z7049 u52 52) u116 116),Z1513,Z1513⟩,(R u101 Z2734 101),Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4044 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1037 u116 116),Z6189,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1712,Z7503,Z1712,Z1712⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4576,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1195 u85 85),(R (R Z6698 u52 52) u116 116),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2106 121),Z7794,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3234⟩,⟨⟨(R u108 Z606 108),(R (R Z4867 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1382 91),Z6854,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R (R Z2431 u109 109) u112 112),Z3384⟩,⟨⟨(R Z801 u8 8),Z5576,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1538,(R (R Z7167 u52 52) u116 116),Z1538,Z1538⟩,Z2797,Z3722⟩⟩,⟨⟨⟨Z88,Z4208,Z88,Z88⟩,⟨(R u21 Z1100 21),Z6340,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1814,(R (R Z7562 u52 52) u116 116),Z1814,Z1814⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z460,(R Z4668 u112 112),Z460,Z460⟩,⟨(R Z1225 u8 8),(R (R Z6744 u52 52) u116 116),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u110 Z2162 110),Z3271⟩,⟨⟨Z685,(R Z5261 u112 112),Z685,Z685⟩,⟨(R u27 Z1400 27),Z6941,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2560,Z3495⟩,⟨⟨(R u65 Z859 65),(R Z5847 u112 112),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1566 27),(R (R Z7234 u52 52) u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2837,Z3811⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4320,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1132,(R (R Z6480 u52 52) u116 116),Z1132,Z1132⟩,⟨(R u101 Z1894 101),Z7679,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z507,(R (R Z4745 u8 8) u72 72),Z507,Z507⟩,⟨(R Z1253 u72 72),Z6782,(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u108 Z2264 108),Z3291⟩,⟨⟨(R u110 Z713 110),Z5441,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u21 Z1456 21),(R (R Z6988 u52 52) u116 116),(R u21 Z1456 21),(R u21 Z1456 21)⟩,Z2594,Z3572⟩,⟨⟨Z922,Z5990,Z922,Z922⟩,⟨Z1614,(R (R Z7287 u52 52) u116 116),Z1614,Z1614⟩,(R u104 Z2888 104),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3996 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,(R (R Z6086 u52 52) u116 116),Z1001,Z1001⟩,⟨Z1653,Z7451,Z1653,Z1653⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4488 u112 112),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1158,Z6600,Z1158,Z1158⟩,⟨(R u101 Z2000 101),(R (R Z7759 u52 52) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u110 Z3196 110)⟩,⟨⟨Z567,(R (R Z4813 u8 8) u72 72),Z567,Z567⟩,⟨Z1353,Z6829,Z1353,Z1353⟩,Z2386,Z3351⟩,⟨⟨(R u77 Z765 77),Z5509,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1520,(R (R Z7078 u52 52) u116 116),Z1520,Z1520⟩,Z2753,Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4076,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1041 u116 116),(R (R Z6220 u52 52) u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1736,Z7512,Z1736,Z1736⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4608,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1199,Z6708,Z1199,Z1199⟩,⟨Z2137,(R (R Z7845 u52 52) u116 116),Z2137,Z2137⟩,Z3258⟩,⟨⟨(R u108 Z610 108),(R (R Z4900 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1387 91),(R (R Z6879 u52 52) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2460 u40 40) u44 44),Z3390⟩,⟨⟨Z806,Z5584,Z806,Z806⟩,⟨Z1542,Z7192,Z1542,Z1542⟩,(R Z2804 u102 102),Z3758⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4252,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1104 21),(R (R Z6385 u52 52) u116 116),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u104 Z1845 104),(R (R Z7639 u52 52) u116 116),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z475,Z4688,Z475,Z475⟩,⟨Z1231,Z6750,Z1231,Z1231⟩,(R Z2193 u44 44),Z3275⟩,⟨⟨(R u77 Z700 77),Z5326,(R u77 Z700 77),(R u77 Z700 77)⟩,⟨(R u27 Z1404 27),Z6948,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2574,Z3512⟩,⟨⟨Z887,(R Z5852 u112 112),Z887,Z887⟩,⟨(R u91 Z1580 91),(R (R Z7244 u52 52) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2845,Z3818⟩⟩,⟨⟨⟨Z161,Z4348,Z161,Z161⟩,⟨Z1136,(R (R Z6518 u52 52) u116 116),Z1136,Z1136⟩,⟨Z1958,(R (R Z7684 u52 52) u116 116),Z1958,Z1958⟩,(R u121 Z3138 121)⟩,⟨⟨Z511,(R (R Z4767 u8 8) u72 72),Z511,Z511⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6790,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R (R u108 Z2271 108) u112 112),Z3297⟩,⟨⟨(R u110 Z717 110),(R Z5457 u112 112),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1495 u85 85),Z6998,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2642 u116 116),Z3589⟩,⟨⟨Z932,Z5995,Z932,Z932⟩,⟨Z1622,Z7401,Z1622,Z1622⟩,(R u104 Z2899 104),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z945 27),(R (R Z6015 u52 52) u116 116),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1634,Z7429,Z1634,Z1634⟩,(R u57 Z2924 57)⟩,⟨⟨(R Z167 u8 8),Z4380,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1141,Z6533,Z1141,Z1141⟩,⟨(R u37 Z1973 37),(R (R Z7701 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3158⟩,⟨⟨Z534,(R (R Z4788 u8 8) u72 72),Z534,Z534⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6797,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u37 Z2290 37),Z3308⟩,⟨⟨Z733,Z5463,Z733,Z733⟩,⟨Z1505,(R (R Z7027 u52 52) u116 116),Z1505,Z1505⟩,(R u37 Z2703 37),Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4016 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1016,(R (R Z6153 u52 52) u116 116),Z1016,Z1016⟩,⟨Z1658,Z7460,Z1658,Z1658⟩,(R u121 Z2945 121)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z4528 u112 112),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1180,(R (R Z6690 u52 52) u116 116),Z1180,Z1180⟩,⟨(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u112 112),Z7766,(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u112 112)⟩,(R u110 Z3203 110)⟩,⟨⟨Z593,(R (R Z4827 u8 8) u72 72),Z593,Z593⟩,⟨Z1358,(R (R Z6844 u52 52) u116 116),Z1358,Z1358⟩,Z2395,Z3372⟩,⟨⟨Z780,Z5529,Z780,Z780⟩,⟨Z1528,Z7115,Z1528,Z1528⟩,(R Z2779 u38 38),Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4112,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6311,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z1763 u102 102),Z7529,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z429 u13 13),Z4640,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1208,Z6722,Z1208,Z1208⟩,(R u110 Z2150 110),Z3264⟩,⟨⟨(R (R u77 (R Z666 u69 69) 77) u109 109),(R Z5066 u112 112),(R (R u77 (R Z666 u69 69) 77) u109 109),(R (R u77 (R Z666 u69 69) 77) u109 109)⟩,⟨(R u91 Z1392 91),Z6905,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 Z2519 121),Z3415⟩,⟨⟨(R (R Z827 u72 72) u112 112),(R Z5734 u112 112),(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨Z1548,Z7205,Z1548,Z1548⟩,Z2815,Z3776⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4288 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1109,Z6449,Z1109,Z1109⟩,⟨(R u104 Z1857 104),Z7649,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z484,Z4716,Z484,Z484⟩,⟨Z1240,Z6759,Z1240,Z1240⟩,Z2222,Z3280⟩,⟨⟨(R u77 Z705 77),Z5420,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u91 Z1425 91),Z6972,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2587,Z3525⟩,⟨⟨Z904,Z5958,Z904,Z904⟩,⟨(R u91 Z1591 91),Z7254,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2856,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z970 91),Z6028,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1642,Z7434,Z1642,Z1642⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z189 u72 72),Z4416,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1145 u85 85),(R (R Z6555 u52 52) u116 116),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z7728 u52 52) u116 116),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R Z3181 u46 46)⟩,⟨⟨(R u91 Z550 91),(R (R Z4802 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1330,Z6805,Z1330,Z1330⟩,(R (R u110 (R (R Z2377 u102 102) u109 109) 110) u112 112),Z3317⟩,⟨⟨(R u77 Z753 77),Z5496,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨Z1510,(R (R Z7032 u52 52) u116 116),Z1510,Z1510⟩,(R u37 (R u21 Z2716 21) 37),Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4032 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,Z6162,Z1027,Z1027⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7485 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4548,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1184,(R (R Z6694 u52 52) u116 116),Z1184,Z1184⟩,⟨(R u57 Z2076 57),(R (R Z7791 u52 52) u116 116),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3219⟩,⟨⟨(R u108 Z600 108),(R (R Z4856 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1379 91),Z6851,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2427,Z3378⟩,⟨⟨Z796,Z5540,Z796,Z796⟩,⟨Z1534,Z7135,Z1534,Z1534⟩,Z2790,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4188,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1097 21),(R (R Z6335 u52 52) u116 116),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1789,(R (R Z7557 u52 52) u116 116),Z1789,Z1789⟩,(R u121 Z2982 121)⟩,⟨⟨(R u77 (R u65 Z443 65) 77),(R Z4656 u112 112),(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R Z1222 u8 8),Z6730,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u108 Z2157 108),Z3268⟩,⟨⟨Z671,Z5171,Z671,Z671⟩,⟨(R u27 Z1397 27),Z6934,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2541,Z3472⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5767,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1559 27),Z7214,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2833,Z3787⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4308,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1113,(R (R Z6477 u52 52) u116 116),Z1113,Z1113⟩,⟨(R u37 Z1880 37),Z7657,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z3100 u116 116)⟩,⟨⟨Z498,Z4732,Z498,Z498⟩,⟨(R Z1250 u72 72),Z6763,(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R u108 Z2258 108),Z3284⟩,⟨⟨(R u110 Z710 110),Z5430,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u91 Z1429 91),Z6979,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2591 u116 116),Z3563⟩,⟨⟨Z909,Z5972,Z909,Z909⟩,⟨(R u91 Z1598 91),Z7263,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2863,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3984 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,Z6062,Z989,Z989⟩,⟨Z1648,Z7448,Z1648,Z1648⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z193 u72 72),Z4460,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1151 21),(R (R Z6585 u52 52) u116 116),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1997 101),Z7738,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3193⟩,⟨⟨(R u91 Z558 91),(R (R Z4810 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1347,(R (R Z6825 u52 52) u116 116),Z1347,Z1347⟩,Z2382,Z3327⟩,⟨⟨Z759,Z5506,Z759,Z759⟩,⟨Z1515,Z7068,Z1515,Z1515⟩,(R u101 Z2738 101),Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4048 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1038 u116 116),(R (R Z6217 u52 52) u116 116),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1726,Z7507,Z1726,Z1726⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z326 u5 5),Z4584,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1196 u85 85),(R (R Z6699 u52 52) u116 116),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2112 u109 109),Z7796,(R Z2112 u109 109),(R Z2112 u109 109)⟩,Z3236⟩,⟨⟨(R u108 Z607 108),(R (R (R Z4883 u8 8) u72 72) u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1383 91),(R (R Z6874 u52 52) u116 116),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R (R Z2432 u109 109) u112 112),Z3385⟩,⟨⟨(R Z802 u8 8),Z5578,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1539,(R (R Z7168 u52 52) u116 116),Z1539,Z1539⟩,(R Z2800 u102 102),Z3733⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4212,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1101 21),Z6345,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1817,(R (R Z7563 u52 52) u116 116),Z1817,Z1817⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z463,(R Z4672 u112 112),Z463,Z463⟩,⟨(R Z1227 u8 8),Z6745,(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2170,Z3272⟩,⟨⟨Z688,(R Z5297 u112 112),Z688,Z688⟩,⟨(R u27 Z1401 27),(R (R Z6942 u52 52) u116 116),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2562 u52 52),Z3508⟩,⟨⟨(R u65 Z866 65),(R Z5848 u112 112),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1570 27),Z7235,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2839,Z3813⟩⟩,⟨⟨⟨Z139,Z4328,Z139,Z139⟩,⟨Z1133,Z6486,Z1133,Z1133⟩,⟨(R u101 Z1896 101),Z7680,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z508,(R (R Z4750 u8 8) u72 72),Z508,Z508⟩,⟨Z1254,Z6783,Z1254,Z1254⟩,(R u108 Z2265 108),Z3292⟩,⟨⟨Z714,Z5442,Z714,Z714⟩,⟨(R u21 Z1462 21),Z6990,(R u21 Z1462 21),(R u21 Z1462 21)⟩,(R Z2616 u52 52),Z3574⟩,⟨⟨Z924,Z5991,Z924,Z924⟩,⟨Z1618,(R (R Z7288 u52 52) u116 116),Z1618,Z1618⟩,Z2889,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4000 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1006,(R (R Z6088 u52 52) u116 116),Z1006,Z1006⟩,⟨Z1654,Z7452,Z1654,Z1654⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4504,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1160 21),(R (R Z6674 u52 52) u116 116),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u112 112),Z7761,(R (R u104 (R Z2058 u102 102) 104) u112 112),(R (R u104 (R Z2058 u102 102) 104) u112 112)⟩,(R u110 Z3198 110)⟩,⟨⟨Z570,(R (R Z4814 u8 8) u72 72),Z570,Z570⟩,⟨Z1354,(R (R Z6835 u52 52) u116 116),Z1354,Z1354⟩,Z2388,Z3352⟩,⟨⟨Z768,Z5510,Z768,Z768⟩,⟨Z1521,Z7079,Z1521,Z1521⟩,Z2771,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4080,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1044 21),Z6222,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1737 u38 38),Z7513,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z4612,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R Z1200 u85 85),Z6714,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2140 u44 44) u46 46),Z7848,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,Z3259⟩,⟨⟨(R u108 Z611 108),(R (R Z4902 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1388 91),(R (R Z6880 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R (R Z2461 u40 40) u44 44) u46 46),Z3401⟩,⟨⟨Z809,Z5587,Z809,Z809⟩,⟨Z1543,(R (R Z7198 u52 52) u116 116),Z1543,Z1543⟩,(R Z2805 u102 102),Z3760⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4256,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1105 21),(R (R Z6386 u52 52) u116 116),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z7640,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z478,Z4692,Z478,Z478⟩,⟨Z1232,Z6752,Z1232,Z1232⟩,(R u108 Z2197 108),Z3276⟩,⟨⟨(R u110 (R u77 Z701 77) 110),Z5327,(R u110 (R u77 Z701 77) 110),(R u110 (R u77 Z701 77) 110)⟩,⟨(R u91 Z1421 91),Z6950,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2577,Z3517⟩,⟨⟨Z894,Z5910,Z894,Z894⟩,⟨(R u91 Z1584 91),Z7245,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2847,Z3820⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4352,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1137,(R (R Z6519 u52 52) u116 116),Z1137,Z1137⟩,⟨(R u37 Z1969 37),Z7688,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u27 Z515 27),(R (R Z4770 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6791,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R (R u108 Z2272 108) u112 112),Z3299⟩,⟨⟨Z724,Z5458,Z724,Z724⟩,⟨Z1500,Z7004,Z1500,Z1500⟩,(R Z2644 u116 116),Z3591⟩,⟨⟨Z933,Z6009,Z933,Z933⟩,⟨Z1623,(R (R Z7407 u52 52) u116 116),Z1623,Z1623⟩,(R u104 Z2901 104),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z954 27),(R (R Z6016 u52 52) u116 116),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1635,(R (R Z7430 u52 52) u116 116),Z1635,Z1635⟩,(R u57 Z2925 57)⟩,⟨⟨Z183,(R Z4396 u112 112),Z183,Z183⟩,⟨(R Z1142 u85 85),Z6535,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1974 37),Z7703,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3160⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4792 u8 8) u72 72) u112 112),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1307,Z6801,Z1307,Z1307⟩,(R (R Z2299 u13 13) u46 46),(R Z3311 u112 112)⟩,⟨⟨Z734,(R Z5492 u112 112),Z734,Z734⟩,⟨Z1506,Z7029,Z1506,Z1506⟩,(R u37 Z2708 37),Z3616⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4020 u8 8) u72 72),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1018,(R (R Z6154 u52 52) u116 116),Z1018,Z1018⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7479 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2946⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4536,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1181,(R (R Z6691 u52 52) u116 116),Z1181,Z1181⟩,⟨(R u57 Z2067 57),Z7768,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u110 Z3204 110)⟩,⟨⟨(R u108 Z595 108),(R (R Z4838 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1371 27),Z6845,(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2398,Z3373⟩,⟨⟨Z784,Z5530,Z784,Z784⟩,⟨Z1530,Z7118,Z1530,Z1530⟩,Z2781,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4116,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6313,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1773,Z7530,Z1773,Z1773⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z434 65),Z4644,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1212,Z6726,Z1212,Z1212⟩,(R u110 (R u108 Z2154 108) 110),Z3265⟩,⟨⟨(R (R u77 (R Z668 u69 69) 77) u109 109),Z5072,(R (R u77 (R Z668 u69 69) 77) u109 109),(R (R u77 (R Z668 u69 69) 77) u109 109)⟩,⟨(R u91 Z1393 91),Z6912,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2525 121),Z3425⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R Z5735 u112 112),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1552,Z7210,Z1552,Z1552⟩,Z2824,Z3780⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4292,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1110,Z6457,Z1110,Z1110⟩,⟨(R u108 Z1859 108),Z7650,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z485,Z4720,Z485,Z485⟩,⟨Z1242,(R (R Z6760 u52 52) u116 116),Z1242,Z1242⟩,(R u108 Z2251 108),Z3281⟩,⟨⟨(R u110 (R u77 Z706 77) 110),Z5421,(R u110 (R u77 Z706 77) 110),(R u110 (R u77 Z706 77) 110)⟩,⟨(R u91 Z1426 91),Z6973,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2588 u116 116),Z3545⟩,⟨⟨Z905,Z5969,Z905,Z905⟩,⟨(R u91 Z1592 91),Z7255,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2858,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3891,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z971 91),Z6046,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1643,(R (R Z7440 u52 52) u116 116),Z1643,Z1643⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z190 u72 72),Z4440,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1146 u85 85),(R (R Z6556 u52 52) u116 116),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z7729 u52 52) u116 116),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,Z3186⟩,⟨⟨(R u91 Z554 91),(R (R Z4803 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1331,Z6819,Z1331,Z1331⟩,(R (R u110 (R Z2378 u109 109) 110) u112 112),Z3321⟩,⟨⟨(R u77 Z754 77),Z5498,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨Z1511,(R (R Z7033 u52 52) u116 116),Z1511,Z1511⟩,(R u101 Z2729 101),Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4036 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1029,Z6173,Z1029,Z1029⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7488,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4552,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1193,(R (R Z6696 u52 52) u116 116),Z1193,Z1193⟩,⟨(R u121 Z2093 121),(R (R Z7792 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3232⟩,⟨⟨(R u108 Z604 108),(R (R Z4857 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1380 91),(R (R Z6852 u52 52) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R (R Z2429 u109 109) u112 112),Z3380⟩,⟨⟨(R Z798 u8 8),(R Z5568 u112 112),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1535,(R (R Z7141 u52 52) u116 116),Z1535,Z1535⟩,Z2792,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4200,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1098 21),(R (R Z6336 u52 52) u116 116),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1812,Z7559,Z1812,Z1812⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u77 (R u65 Z450 65) 77),(R Z4660 u112 112),(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1223,Z6738,Z1223,Z1223⟩,(R u108 Z2159 108),Z3269⟩,⟨⟨Z682,(R Z5177 u112 112),Z682,Z682⟩,⟨(R u27 Z1398 27),Z6936,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2547,Z3489⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5773 u112 112),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1560 27),Z7228,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2834,Z3789⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4312,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,(R (R Z6478 u52 52) u116 116),Z1114,Z1114⟩,⟨(R u37 Z1885 37),Z7658,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3105⟩,⟨⟨Z501,(R (R Z4735 u8 8) u72 72),Z501,Z501⟩,⟨(R Z1251 u72 72),Z6779,(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u108 Z2259 108),Z3288⟩,⟨⟨Z711,Z5431,Z711,Z711⟩,⟨(R u91 Z1430 91),Z6982,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2592,Z3564⟩,⟨⟨Z914,Z5986,Z914,Z914⟩,⟨Z1606,(R (R Z7283 u52 52) u116 116),Z1606,Z1606⟩,Z2868,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3988 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,Z6066,Z992,Z992⟩,⟨Z1649,(R (R Z7449 u52 52) u116 116),Z1649,Z1649⟩,(R u121 Z2934 121)⟩,⟨⟨Z247,Z4464,Z247,Z247⟩,⟨(R u21 Z1152 21),(R (R Z6586 u52 52) u116 116),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1998 101),Z7739,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u110 Z3194 110)⟩,⟨⟨Z565,(R (R Z4811 u8 8) u72 72),Z565,Z565⟩,⟨Z1350,Z6826,Z1350,Z1350⟩,Z2383,Z3339⟩,⟨⟨(R u77 Z761 77),Z5507,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1516,Z7070,Z1516,Z1516⟩,(R u101 Z2740 101),Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4056,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1039 u116 116),(R (R Z6218 u52 52) u116 116),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1734 u38 38),(R (R Z7508 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z4588,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1197 u85 85),(R (R Z6700 u52 52) u116 116),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2117,(R (R Z7843 u52 52) u116 116),Z2117,Z2117⟩,Z3245⟩,⟨⟨Z608,(R (R (R Z4886 u8 8) u72 72) u112 112),Z608,Z608⟩,⟨(R u91 Z1384 91),Z6876,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2445,Z3386⟩,⟨⟨(R Z803 u8 8),Z5579,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1540,(R (R Z7169 u52 52) u116 116),Z1540,Z1540⟩,(R Z2802 u102 102),Z3754⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4228 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1102 21),Z6362,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1818,Z7566,Z1818,Z1818⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z471,Z4680,Z471,Z471⟩,⟨Z1228,Z6746,Z1228,Z1228⟩,Z2181,Z3273⟩,⟨⟨(R u77 Z698 77),Z5313,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u27 Z1402 27),Z6945,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2563 u52 52),Z3509⟩,⟨⟨Z883,(R Z5849 u112 112),Z883,Z883⟩,⟨(R u27 Z1571 27),Z7236,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2840,Z3816⟩⟩,⟨⟨⟨Z141,Z4340,Z141,Z141⟩,⟨Z1134,Z6513,Z1134,Z1134⟩,⟨(R u101 Z1899 101),(R (R Z7682 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z509,(R (R (R Z4761 u8 8) u72 72) u112 112),Z509,Z509⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6784,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u108 Z2269 108),Z3294⟩,⟨⟨(R u110 Z715 110),Z5443,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1470 u13 13),Z6992,(R Z1470 u13 13),(R Z1470 u13 13)⟩,(R Z2618 u52 52),Z3577⟩,⟨⟨Z930,Z5992,Z930,Z930⟩,⟨Z1620,(R (R Z7289 u52 52) u116 116),Z1620,Z1620⟩,(R u104 Z2893 104),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4004 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1011 u52 52),Z6090,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1655,(R (R Z7457 u52 52) u116 116),Z1655,Z1655⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4512,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1162 21),(R (R Z6676 u52 52) u116 116),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R u104 (R (R Z2059 u72 72) u102 102) 104) u112 112),(R (R Z7763 u52 52) u116 116),(R (R u104 (R (R Z2059 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2059 u72 72) u102 102) 104) u112 112)⟩,(R u110 Z3200 110)⟩,⟨⟨Z576,(R (R Z4815 u8 8) u72 72),Z576,Z576⟩,⟨Z1355,Z6837,Z1355,Z1355⟩,Z2389,Z3353⟩,⟨⟨Z770,Z5518,Z770,Z770⟩,⟨Z1524,(R (R Z7091 u52 52) u116 116),Z1524,Z1524⟩,(R Z2776 u38 38),Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4092,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6232,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1759 u102 102),(R (R Z7518 u52 52) u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z352 u69 69),Z4616,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1201,Z6717,Z1201,Z1201⟩,⟨(R u110 (R u108 Z2144 108) 110),(R (R Z7849 u52 52) u116 116),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,Z3260⟩,⟨⟨Z612,(R (R Z4903 u8 8) u72 72),Z612,Z612⟩,⟨(R u91 Z1389 91),Z6881,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u57 Z2490 57),Z3403⟩,⟨⟨Z815,Z5596,Z815,Z815⟩,⟨Z1545,Z7199,Z1545,Z1545⟩,Z2806,Z3762⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4260,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1106,(R (R Z6387 u52 52) u116 116),Z1106,Z1106⟩,⟨(R u104 Z1851 104),Z7643,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3052⟩,⟨⟨Z480,Z4700,Z480,Z480⟩,⟨Z1234,Z6753,Z1234,Z1234⟩,(R u108 Z2198 108),Z3277⟩,⟨⟨(R u77 Z702 77),Z5337,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u91 Z1422 91),Z6954,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2584,Z3519⟩,⟨⟨Z896,Z5918,Z896,Z896⟩,⟨(R u91 Z1585 91),Z7246,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2852,Z3823⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4360,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1138,(R (R Z6520 u52 52) u116 116),Z1138,Z1138⟩,⟨(R u37 Z1970 37),(R (R Z7693 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u27 Z518 27),(R (R (R Z4777 u8 8) u72 72) u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6792,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R (R u108 Z2274 108) u112 112),Z3301⟩,⟨⟨Z729,Z5460,Z729,Z729⟩,⟨Z1501,(R (R Z7005 u52 52) u116 116),Z1501,Z1501⟩,(R Z2645 u116 116),Z3599⟩,⟨⟨Z934,Z6011,Z934,Z934⟩,⟨Z1626,Z7409,Z1626,Z1626⟩,(R u104 Z2905 104),Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22670 ok22670)
