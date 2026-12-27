import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s12103 : Store4 := (node (node (node (node (node (lf 57349) (lf 1548349) (lf 139104597278908) (lf 81373255860236)) (node (lf 221195) (lf 1679555) (lf 3342667) (lf 1540156)) (node (lf 8043492070650799079562) (lf 1794139) (lf 1008913530458210348) (lf 8043492070650799079562)) (node (lf 8412526040113757855876) (lf 127008761233574) (lf 6346436652957855711262) (lf 8412526040113757855876))) (node (node (lf 1597587) (lf 9298023808194401632412) (lf 3326221) (lf 90169483231246)) (node (lf 9961593105863866925062) (lf 5302181903) (lf 3457383) (lf 122059079008326)) (node (lf 6241624093) (lf 68725987057755) (lf 756690508969213980) (lf 6241624093)) (node (lf 4094009357) (lf 2056437) (lf 7084360466799689891884) (lf 4094009357))) (node (node (lf 13221568645) (lf 532541) (lf 3211553) (lf 7305757411287486660628)) (node (lf 14161240211) (lf 14430134419) (lf 3408249) (lf 14161240211)) (node (lf 6375596059) (lf 1826911) (lf 864786795630952494) (lf 6375596059)) (node (lf 167130062766124) (lf 16980549845) (lf 7231754255613330292744) (lf 167130062766124))) (node (node (lf 10134610055) (lf 11953940559313576148996) (lf 3359035) (lf 8191345245313766752282)) (node (lf 10671562903) (lf 1540282755446358038) (lf 13087408200) (lf 10671562903)) (node (lf 6510092319) (lf 1843421) (lf 8412499007516312977432) (lf 6510092319)) (node (lf 104465954029718) (lf 16980598971) (lf 120955406614536) (lf 104465954029718)))) (node (node (node (lf 548871) (lf 68723570860061) (lf 17114808510) (lf 107761535320076)) (node (lf 1155085) (lf 1925327) (lf 3244381) (lf 1622086)) (node (lf 1946378261) (lf 6376087635) (lf 954870336271843392) (lf 1946378261)) (node (lf 11342766215) (lf 1876137) (lf 774711499716657192) (lf 11342766215))) (node (node (lf 1409359877) (lf 8523341883) (lf 3260687) (lf 107761669537806)) (node (lf 7600842263877932630150) (lf 1695943) (lf 3309933) (lf 7600842263877932630150)) (node (lf 121506572230805) (lf 53332555767837) (lf 1008892088102420508) (lf 121506572230805)) (node (lf 103915460010125) (lf 2056403) (lf 1008900880974020652) (lf 103915460010125))) (node (node (lf 11074183301) (lf 12953551032) (lf 3375401) (lf 8191345242015231868948)) (node (lf 83418980732527781374738436) (lf 51132995510293) (lf 3187075) (lf 83418980732527781374738436)) (node (lf 87421577519247) (lf 69825364451415) (lf 1135012668878323776) (lf 87421577519247)) (node (lf 11363716799950966136868) (lf 25233924212) (lf 81372987424776) (lf 11363716799950966136868))) (node (node (lf 40134926082057) (lf 1026932878448541828) (lf 3227973) (lf 107763145932836)) (node (lf 14429642887) (lf 14430036119) (lf 126456924602470) (lf 14429642887)) (node (lf 1297089471254331416) (lf 1876069) (lf 8264898035527627112476) (lf 1297089471254331416)) (node (lf 8120639529) (lf 16846119099) (lf 7305793433487435923464) (lf 8120639529)))) (node (node (node (lf 1204357) (lf 103916399665325) (lf 3227913) (lf 8117414146134136815628)) (node (lf 9887652997285959254020) (lf 8634058124478226382986) (lf 3162463) (lf 8117450201319434911804)) (node (lf 15944730714125) (lf 14967087323) (lf 138551552344136) (lf 15944730714125)) (node (lf 2751766537) (lf 24428642404) (lf 8486276985408123666472) (lf 2751766537))) (node (node (lf 2483134469) (lf 12953575583) (lf 3195157) (lf 84672327663636)) (node (lf 9731956877) (lf 13893165199) (lf 3309935) (lf 9731956877)) (node (lf 103914386137229) (lf 12839492374438441861148) (lf 810734804009386014) (lf 103914386137229)) (node (lf 1433647) (lf 8121131109) (lf 8265096203806836424750) (lf 1433647))) (node (node (lf 1105927) (lf 680003) (lf 3244337) (lf 90170288537626)) (node (lf 117110136316053) (lf 14295916741) (lf 3506557) (lf 117110136316053)) (node (lf 855771350710796430) (lf 9371954918371161194702) (lf 6346382606463792283672) (lf 855771350710796430)) (node (lf 1098979476296204436) (lf 2039993) (lf 81372987424776) (lf 1098979476296204436))) (node (node (lf 92919001391241) (lf 963883583311200390) (lf 3162439) (lf 1343524)) (node (lf 10268893321) (lf 15101255833) (lf 107212853280796) (lf 10268893321)) (node (lf 55528894308389) (lf 13134604253569890156580) (lf 6862963500321660567580) (lf 55528894308389)) (node (lf 16711622837) (lf 8389566557) (lf 108860778528776) (lf 16711622837)))) (node (node (node (lf 1335431) (lf 106115557073053) (lf 3195149) (lf 122055186694156)) (node (lf 7527046286980976582794) (lf 14832738501) (lf 3391845) (lf 108864805060676)) (node (lf 4093878293) (lf 16846151899) (lf 702645114417414168) (lf 4093878293)) (node (lf 828755251310133384) (lf 201217473626158) (lf 9298113868637915480104) (lf 828755251310133384))) (node (node (lf 4630814725) (lf 12819226783) (lf 3195163) (lf 107762072190996)) (node (lf 1543675923) (lf 123159128408208) (lf 3473779) (lf 1543675923)) (node (lf 990878240020267148) (lf 9298167940976811344028) (lf 1134993977180651550) (lf 990878240020267148)) (node (lf 12752117902) (lf 7852564533) (lf 9150593962542034059310) (lf 12752117902))) (node (node (lf 2617368583) (lf 1728707) (lf 3391797) (lf 8117414153830718210074)) (node (lf 7822230218758660702340) (lf 16443416773) (lf 116561319460875) (lf 7822230218758660702340)) (node (lf 999903581552427150) (lf 193520556818524) (lf 7895981166252251250712) (lf 999903581552427150)) (node (lf 1515671) (lf 8523833435) (lf 90169080578056) (lf 1515671))) (node (node (lf 756688309946753158) (lf 745551) (lf 3162443) (lf 8191345250811324891172)) (node (lf 1269787) (lf 136354475983060) (lf 878307491057238046) (lf 1269787)) (node (lf 99517413499043) (lf 1892455) (lf 9150359765465805717532) (lf 99517413499043)) (node (lf 11585104751533025091610) (lf 139104664395965) (lf 5682263784414951669772) (lf 11585104751533025091610))))) (node (node (node (node (lf 286725) (lf 35738222026805) (lf 2089087) (lf 84671790792716)) (node (lf 1155211) (lf 1794253) (lf 3473749) (lf 120959433146436)) (node (lf 8043618171440365453450) (lf 6376104027) (lf 1008901980485607470) (lf 8043618171440365453450)) (node (lf 6912548903) (lf 2040039) (lf 7822203200455068467230) (lf 6912548903))) (node (node (lf 1597603) (lf 9298010295745849426076) (lf 3162383) (lf 108861181181966)) (node (lf 9961593105864873598986) (lf 778319) (lf 3178861) (lf 122060555403356)) (node (lf 51129237020685) (lf 68725718605909) (lf 783712106733486108) (lf 51129237020685)) (node (lf 499757) (lf 2007267) (lf 810742495758942252) (lf 499757))) (node (node (lf 10000375941) (lf 532537) (lf 3277089) (lf 8117414150532183326740)) (node (lf 945840594210685075) (lf 8043744303020015894674) (lf 3424633) (lf 945840594210685075)) (node (lf 4228112399) (lf 69825498701915) (lf 1008901983707070510) (lf 4228112399)) (node (lf 167130062766120) (lf 16980549813) (lf 76974940848136) (lf 167130062766120))) (node (node (lf 13355835527) (lf 11953940565910645915652) (lf 3350935) (lf 120956614574106)) (node (lf 14429642899) (lf 14430134471) (lf 116561319952468) (lf 14429642899)) (node (lf 4362313753) (lf 1859683) (lf 9150368770466037219352) (lf 4362313753)) (node (lf 8120639541) (lf 17114816747) (lf 122054918258696) (lf 8120639541)))) (node (node (node (lf 286739) (lf 35738221977629) (lf 3383707) (lf 108861046964236)) (node (lf 1206980094170578948) (lf 1794243) (lf 3277149) (lf 1802332)) (node (lf 1946378253) (lf 8255168603) (lf 1008913531800387648) (lf 1946378253)) (node (lf 15503581351) (lf 2039977) (lf 7895981175048344272936) (lf 15503581351))) (node (node (lf 2483101701) (lf 8523341855) (lf 3293455) (lf 108861181181966)) (node (lf 7600842271574581174410) (lf 1827023) (lf 3342701) (lf 7600842271574581174410)) (node (lf 103914386186381) (lf 68725987057693) (lf 1026906486611935260) (lf 103914386186381)) (node (lf 12617883812) (lf 1859795) (lf 1026915279751938092) (lf 12617883812))) (node (node (lf 13221666949) (lf 1597507) (lf 3408169) (lf 120956211920916)) (node (lf 83418980840616371454885892) (lf 12544200348022960848916) (lf 3219847) (lf 83418980840616371454885892)) (node (lf 105014032031887) (lf 69825364451359) (lf 1008922874427998292) (lf 105014032031887)) (node (lf 103915996881045) (lf 206716307144760) (lf 7231790284410349322248) (lf 103915996881045))) (node (node (lf 9740061028098481635332) (lf 56630687899719) (lf 3260741) (lf 108862657576996)) (node (lf 1253401) (lf 999917328870719638) (lf 1008913529116033048) (lf 1253401)) (node (lf 1297089473536049180) (lf 6778806341) (lf 8412471988117571960860) (lf 1297089473536049180)) (node (lf 12953526453) (lf 9372081034554964132026) (lf 8117450172732132589576) (lf 12953526453)))) (node (node (node (lf 1335429) (lf 103916399599773) (lf 3260681) (lf 107761535320076)) (node (lf 95118293082253) (lf 1679557) (lf 3318163) (lf 8117459208518689669180)) (node (lf 51129237069845) (lf 14832853203) (lf 1008922877850550356) (lf 51129237069845)) (node (lf 10920724715757726105608) (lf 24428445740) (lf 9150359772062875484200) (lf 10920724715757726105608))) (node (node (lf 4630618117) (lf 17114341567) (lf 3227925) (lf 90169885884436)) (node (lf 9731956873) (lf 14966972559) (lf 3482023) (lf 9731956873)) (node (lf 121506572181645) (lf 123709890928797) (lf 864777999537930270) (lf 121506572181645)) (node (lf 385039) (lf 8121131061) (lf 9298113871936450363438) (lf 385039))) (node (node (lf 1006706695) (lf 811075) (lf 3309873) (lf 120956614574106)) (node (lf 6641530511650192507012) (lf 14832804037) (lf 3359103) (lf 6641530511650192507012)) (node (lf 999886538786652302) (lf 8265145767599913156766) (lf 8412417942723020161048) (lf 999886538786652302)) (node (lf 1396149973103722518) (lf 2056315) (lf 84671522357256) (lf 1396149973103722518))) (node (node (lf 684626317392527492) (lf 1035941177349128326) (lf 3211591) (lf 8117450188125295378468)) (node (lf 10268876937) (lf 16711950549) (lf 954870333855924252) (lf 10268876937)) (node (lf 88255274414894044227608610) (lf 16443547813) (lf 7084324429206577840156) (lf 88255274414894044227608610)) (node (lf 12953526441) (lf 8389369917) (lf 120955406614536) (lf 12953526441)))) (node (node (node (lf 1597575) (lf 139101174472861) (lf 3244301) (lf 81373390077966)) (node (lf 7527046286980775231620) (lf 13758931085) (lf 3457381) (lf 120959433146436)) (node (lf 6241361941) (lf 14967070875) (lf 756688309945958424) (lf 6241361941)) (node (lf 1417261) (lf 201219084238894) (lf 9150593959243499175976) (lf 1417261))) (node (node (lf 9463472261) (lf 17114325151) (lf 3277083) (lf 120956211920916)) (node (lf 1812111379) (lf 6107619411) (lf 3506547) (lf 1812111379)) (node (lf 990895282651824268) (lf 9298167940976811278492) (lf 864783497096069160) (lf 990895282651824268)) (node (lf 104465350049934) (lf 16980582645) (lf 9298167915131978907694) (lf 104465350049934))) (node (node (lf 4764852231) (lf 1859779) (lf 3359031) (lf 7305793443383040573466)) (node (lf 7822230220957683957892) (lf 14295802005) (lf 107212853870620) (lf 7822230220957683957892)) (node (lf 6509813789) (lf 15101321437) (lf 8264916047727113371672) (lf 6509813789)) (node (lf 1564839) (lf 8523833403) (lf 8191093033839028895752) (lf 1564839))) (node (node (lf 756688309946753156) (lf 647179) (lf 3195211) (lf 120957285662756)) (node (lf 85232590831888008332066826) (lf 123159665344664) (lf 1116985074618228776) (lf 85232590831888008332066826)) (node (lf 6641602578041397330052) (lf 6913024071) (lf 9297933718055750565916) (lf 6641602578041397330052)) (node (lf 105016045559963) (lf 139105000128732) (lf 81373255860236) (lf 105016045559963))))) (node (node (node (node (lf 155655) (lf 35738222026781) (lf 1720444884831944766) (lf 90169349013516)) (node (lf 1171595) (lf 1925325) (lf 3490135) (lf 1605700)) (node (lf 8043618172539877081226) (lf 8255152219) (lf 878307492936286266) (lf 8043618172539877081226)) (node (lf 11342766243) (lf 1892521) (lf 8264925058224903012382) (lf 11342766243))) (node (node (lf 7158066364012550996100) (lf 9298023808193998979228) (lf 3211535) (lf 120955809267726)) (node (lf 96217938927759) (lf 6375989263) (lf 3195245) (lf 96217938927759)) (node (lf 86322065875085) (lf 68725718605853) (lf 85771571232796) (lf 86322065875085)) (node (lf 368653) (lf 2007251) (lf 7084387488397454164012) (lf 368653))) (node (node (lf 11074117765) (lf 12953567420) (lf 3227941) (lf 107762072190996)) (node (lf 1220629) (lf 1744981) (lf 3449251) (lf 1220629)) (node (lf 6375596047) (lf 69825498701911) (lf 1026916382216585262) (lf 6375596047)) (node (lf 167130062749736) (lf 16443547861) (lf 78074452492296) (lf 167130062749736))) (node (node (lf 13355901063) (lf 1026937276964839618) (lf 3178821) (lf 122056126218266)) (node (lf 10671546503) (lf 14967038151) (lf 117660831580246) (lf 10671546503)) (node (lf 6510092313) (lf 6913040483) (lf 6346436651858344083484) (lf 6510092313)) (node (lf 4362543145) (lf 17114816731) (lf 1114120) (lf 4362543145)))) (node (node (node (lf 548883) (lf 68723839311925) (lf 3178761) (lf 120955675049996)) (node (lf 1206988890263601156) (lf 1925315) (lf 3293533) (lf 1818718)) (node (lf 4093878299) (lf 6376087579) (lf 1135014321366990912) (lf 4093878299)) (node (lf 1384489) (lf 136354878750888) (lf 8264916056523206393896) (lf 1384489))) (node (node (lf 4630585349) (lf 12953575611) (lf 3326223) (lf 120955809267726)) (node (lf 7600842271574514024582) (lf 1695887) (lf 3162479) (lf 7600842271574514024582)) (node (lf 121506572230797) (lf 68725718556701) (lf 1134992877669023772) (lf 121506572230797)) (node (lf 11611177100) (lf 137455329886418) (lf 1144008871808401452) (lf 11611177100))) (node (node (lf 13221798021) (lf 565315) (lf 3178801) (lf 90170288537626)) (node (lf 83418980840616371656237060) (lf 12544308438262509764628) (lf 3375485) (lf 83418980840616371656237060)) (node (lf 122606218076303) (lf 105784551419033653416149022) (lf 1135023663994601556) (lf 122606218076303)) (node (lf 1098981675520925860) (lf 206716307144760) (lf 8117233999950018412552) (lf 1098981675520925860))) (node (node (lf 9740205143286557491204) (lf 98530627489893313900199942) (lf 3293509) (lf 120957285662756)) (node (lf 1677910025) (lf 16711868629) (lf 878307490923020316) (lf 1677910025)) (node (lf 1297089473536032792) (lf 7852564549) (lf 9297915703657241051164) (lf 1297089473536032792)) (node (lf 12416622761) (lf 2072701) (lf 8191237149027105013768) (lf 12416622761)))) (node (node (node (lf 1597573) (lf 139100906021037) (lf 3326217) (lf 108861046964236)) (node (lf 7526974222789667537028) (lf 1810637) (lf 3490145) (lf 8117459212916736180292)) (node (lf 51129237069837) (lf 16846135515) (lf 1135023667417153620) (lf 51129237069837)) (node (lf 11342766217) (lf 24428642348) (lf 9371720700947792756776) (lf 11342766217))) (node (node (lf 2483200005) (lf 12819325103) (lf 3277077) (lf 90169885884436)) (node (lf 9731940489) (lf 1695889) (lf 3359091) (lf 9731940489)) (node (lf 121508719730837) (lf 9298167940976811344076) (lf 1026907586123563038) (lf 121508719730837)) (node (lf 12752117926) (lf 8389566565) (lf 8265105211006091182126) (lf 12752117926))) (node (node (lf 4764803079) (lf 1614019) (lf 3326257) (lf 122056126218266)) (node (lf 7822122132367603810436) (lf 16443482325) (lf 3383707) (lf 7822122132367603810436)) (node (lf 999903581552459926) (lf 9371954918371161129118) (lf 6641602569237720039448) (lf 999903581552459926)) (node (lf 1564857) (lf 8523849851) (lf 8117261021547782684680) (lf 1564857))) (node (node (lf 756683911430455428) (lf 40136939708425) (lf 3227975) (lf 107763145932836)) (node (lf 12416393353) (lf 15101239449) (lf 1116978477548462108) (lf 12416393353)) (node (lf 88255274378863047984037892) (lf 15369543845) (lf 774704902646890524) (lf 88255274378863047984037892)) (node (lf 12953526425) (lf 14020088513050675216444) (lf 122054918258696) (lf 12953526425)))) (node (node (node (lf 1204363) (lf 103915996946589) (lf 3260685) (lf 84671925010446)) (node (lf 1171471) (lf 14832738445) (lf 3359079) (lf 122058944790596)) (node (lf 4093878285) (lf 1810525) (lf 783709907710230552) (lf 4093878285)) (node (lf 3020201997) (lf 958547) (lf 9298167911833444024360) (lf 3020201997))) (node (node (lf 10000343173) (lf 1581121) (lf 3326235) (lf 1212436)) (node (lf 5570256915) (lf 14430150867) (lf 3252619) (lf 5570256915)) (node (lf 1302559) (lf 9298154428528259072156) (lf 783720902826508332) (lf 1302559)) (node (lf 4362444841) (lf 16712114357) (lf 1117015860944044104) (lf 4362444841))) (node (node (lf 9597689991) (lf 1613893) (lf 3408183) (lf 107762474844186)) (node (lf 7822230220957885309060) (lf 9003002017000365523092) (lf 107213927612460) (lf 7822230220957885309060)) (node (lf 4362330137) (lf 15101321437) (lf 8412490000317058220056) (lf 4362330137)) (node (lf 1564823) (lf 16980599019) (lf 103363220307976) (lf 1564823))) (node (node (lf 106507) (lf 745539) (lf 3260747) (lf 122056797306916)) (node (lf 120409073901723) (lf 136354475983000) (lf 878307491996762156) (lf 120409073901723)) (node (lf 8412526040113757855906) (lf 1612345298024710182) (lf 8412580074508629049372) (lf 8412526040113757855906)) (node (lf 104466222637210) (lf 139105000128700) (lf 6936642381429482881036) (lf 104466222637210))))) (node (node (node (node (lf 286727) (lf 33539064504349) (lf 17114808542) (lf 90169349013516)) (node (lf 1269899) (lf 1695939) (lf 3178845) (lf 120959567364166)) (node (lf 1286173) (lf 6241869851) (lf 107215269199936) (lf 1286173)) (node (lf 11745435815) (lf 2040037) (lf 6862963506918730334248) (lf 11745435815))) (node (node (lf 872488965) (lf 8523358271) (lf 3244303) (lf 1163278)) (node (lf 7600770206283894702214) (lf 647183) (lf 3244397) (lf 7600770206283894702214)) (node (lf 103914386186389) (lf 68725987057749) (lf 954848892573876252) (lf 103914386186389)) (node (lf 3020201997) (lf 2056419) (lf 963864884029227052) (lf 3020201997))) (node (node (lf 13221601413) (lf 12953567416) (lf 3309861) (lf 108861583835156)) (node (lf 83417800140907063963435012) (lf 51132995625029) (lf 3473785) (lf 83417800140907063963435012)) (node (lf 52228882915343) (lf 69825498701855) (lf 105562780532800) (lf 52228882915343)) (node (lf 1482805) (lf 16443416757) (lf 6051198663690790535176) (lf 1482805))) (node (node (lf 1122313) (lf 954875284410613892) (lf 3195205) (lf 103365099356196)) (node (lf 14429708439) (lf 14967038103) (lf 123154966773827) (lf 14429708439)) (node (lf 1297071879068287000) (lf 15772475619) (lf 7822176177757792567324) (lf 1297071879068287000)) (node (lf 8120705081) (lf 16846250171) (lf 7305757404690416893960) (lf 8120705081)))) (node (node (node (lf 1106053) (lf 106115557187741) (lf 3211529) (lf 1146892)) (node (lf 1206988891270258698) (lf 1925339) (lf 3342685) (lf 7305793462074738245692)) (node (lf 6241361947) (lf 6107586587) (lf 123158389325896) (lf 6241361947)) (node (lf 2751782921) (lf 16779141346) (lf 8412490009113151242280) (lf 2751782921))) (node (node (lf 1409392645) (lf 12953575599) (lf 3178773) (lf 8117261028144852451348)) (node (lf 79724190736521) (lf 14966972615) (lf 3285391) (lf 79724190736521)) (node (lf 121508719730843) (lf 12839366271999406669852) (lf 783713206245113886) (lf 121508719730843)) (node (lf 12617883788) (lf 8389599349) (lf 8412580084404233699374) (lf 12617883788))) (node (node (lf 7231862348606289805445) (lf 581699) (lf 3211569) (lf 8117306067439661121562)) (node (lf 117108525703317) (lf 14832804051) (lf 3416479) (lf 117108525703317)) (node (lf 122608365592731) (lf 122610245099679) (lf 1135030261064368224) (lf 122608365592731)) (node (lf 1098981675520925844) (lf 2040053) (lf 8191020976244990836744) (lf 1098981675520925844))) (node (node (lf 9740205152082650513412) (lf 1035945575865442498) (lf 3342661) (lf 122056797306916)) (node (lf 1677893641) (lf 14430150809) (lf 85771235688476) (lf 1677893641)) (node (lf 1351717) (lf 6778560549) (lf 6641602571436743295004) (lf 1351717)) (node (lf 12416622745) (lf 8389615709) (lf 107761266884616) (lf 12416622745)))) (node (node (node (lf 1204359) (lf 106115557138589) (lf 3178765) (lf 120955675049996)) (node (lf 7527046280383705464964) (lf 1679501) (lf 3514795) (lf 8191246189211708604484)) (node (lf 1946329101) (lf 14832853147) (lf 1117015860944044099) (lf 1946329101)) (node (lf 11342749833) (lf 200119438573612) (lf 8265096200508301541416) (lf 11342749833))) (node (node (lf 4630683653) (lf 12819325087) (lf 3162395) (lf 103364025614356)) (node (lf 79724123619464) (lf 1843345) (lf 3391859) (lf 79724123619464)) (node (lf 121508719730829) (lf 8265136760400524181660) (lf 1116979578671136798) (lf 121508719730829)) (node (lf 11745411214) (lf 7852564565) (lf 8412724199592309817390) (lf 11745411214))) (node (node (lf 1543626759) (lf 1630403) (lf 3375413) (lf 1261594)) (node (lf 7822230220957885309074) (lf 14832803989) (lf 3441023) (lf 7822230220957885309074)) (node (lf 999903581552459918) (lf 6510338141) (lf 7084324427007554584600) (lf 999903581552459918)) (node (lf 1515687) (lf 8389615707) (lf 84671522357256) (lf 1515687))) (node (node (lf 756688309476966532) (lf 180324806475844) (lf 3375433) (lf 108862657576996)) (node (lf 828746454143238280) (lf 16711852185) (lf 783713201077731358) (lf 828746454143238280)) (node (lf 88255274414894044227608580) (lf 1099004218327990436) (lf 8412490002516081475612) (lf 88255274414894044227608580)) (node (lf 12416524441) (lf 139105067049149) (lf 78074720927756) (lf 12416524441)))) (node (node (node (lf 1335443) (lf 139100905906333) (lf 3293453) (lf 90169483231246)) (node (lf 9961593097067773902854) (lf 647239) (lf 3424615) (lf 120959567364166)) (node (lf 6241361933) (lf 53332555817045) (lf 864774701003046936) (lf 6241361933)) (node (lf 368677) (lf 1666398940121808978) (lf 6862999537914772619308) (lf 368677))) (node (node (lf 11074084997) (lf 532543) (lf 3178785) (lf 7231970434992514236436)) (node (lf 10403094675) (lf 14295916691) (lf 3375481) (lf 10403094675)) (node (lf 2080595983) (lf 9298167940976408625308) (lf 864785696119324716) (lf 2080595983)) (node (lf 167128854790184) (lf 16980549861) (lf 5682227753418909384712) (lf 167128854790184))) (node (node (lf 13355786375) (lf 11953868501719538221060) (lf 3473719) (lf 108861986488346)) (node (lf 5838675991) (lf 1761367) (lf 107215269789760) (lf 5838675991)) (node (lf 6509813785) (lf 1843423) (lf 9371720692151699734552) (lf 6509813785)) (node (lf 1368215) (lf 16980599003) (lf 107761266884616) (lf 1368215))) (node (node (lf 122891) (lf 1486237360290545674) (lf 3293515) (lf 122058407919676)) (node (lf 6862900449933387776138) (lf 136354475966616) (lf 107213927022636) (lf 6862900449933387776138)) (node (lf 8412526040113556504708) (lf 15504007367) (lf 8412724189696705167388) (lf 8412526040113556504708)) (node (lf 137451705696443) (lf 139104999932092) (lf 8117234002149041668108) (lf 137451705696443))))))
set_option maxRecDepth 524288 in
private def p12103 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1d8e15983528ec30c1c23d475f837e028c3aec42308991d6e152814501451d6621684808e23001c03746b984ea00b435c4479833e11e439f446d88da05d235cc6b906de1c423abc00500d511e625484788eab00e41b782628ea7016c150809e88a30c4409984508e5706cc05146bb82061cac080448b854e1aea235c2c90e16122c38e440188d611bc200807b0ea6032218ac03700aa09d418a43c186760cdc1e083dd07591d4e002806c8ea3018c231c25708c51ca605d8736862b1ca418a870a8e9f08dc081470b806e1c2a39ac14506ae1cd23a6c425094a0e4a3a5c71d0e5e10b4247474981461d1e1cc8415085509e602982788e8b00a40298729081e103421c842304f11d0e023829b05a6099a3a0c06b038e06340bd473f86de0e4a39ec35b066903d6180845e81e303d407881e083df0a8c22f41cf83de073a21ac43504bd1cee188835b066d1c761ab871c8e7302fc081473782820c3407d471f822e1c7c3944717860e04fc38b80fa8e6b1cbc0b48733888610a20dcc03d03711cbe152872e84f304fc13c809e8e6302ec064472f828a027a396c03d05ae03cc06a46b180b60a8409f810b013e1ac4045472b846e07fa394c0ef00d91c9e36c86ca8e4b100420e46b5833a023206ec0dd0d691c8e152814701451c8606983c701a91c1636c826081bb109420c808c81af037400880d68df706740c886fd0e0a1bea38fc70501151c2e164825e8943105c04841d38942074a21dc2a70e1509fe21d827e8e3b0c0c197471b88e2103238cc0bb022603ea38bc43b0852027a38ac3c505b91c4e1d5837684df0b941374711862a0982387c27504bd148e0db85228e1b0a6c02380948e17014c35d470986061202373c2b100c606c405646df824600bc04846cb8592098a267c0bf020112b618684ac8997069437e44c98562018c05644bd832e01da25dc1b30d6912e60a38497000a027a25bc1b3073512ce1588063014d12b601784b6892f02043734463855e1b2a12fc24d04bd098e126826284c3093413040fb810203ea051c07f0145027e03f809e84db093c136408b80fa022a047c07d011d024603e8090887b118c21e442d88c610b223dc4cb08f5121624b8484893712cc24d4499899e126223ac4bd08e9117e264845e89231324256447f899212421cfc4bb073d11f625c839e84ff11f413f447b88f609fa23cc47f04fd117e23c827e83a7117c0e946b5854201fc35a46d7808209a21ffc08707fd03fe04380fe8207021c0814105810e0412137c25704dd02b604280ac8203021c08042c384b20b0a04cc0830131026e041809a84cf0954133427184ae09c2132c25504c909a612a82688157021405540a7810a029a353c0850d4d025e0418096812b020c04a46cf855a1b3a364c0830d911a9612a86a4896f01f408880bb0dbe0242258c03d00e50c56233840e86270c541894493855e1b5a20ac493096101ee231841480f301e4007807a8533095414c82d3009a099a22ec3f30661060602a86fa82fb074c1cf84b708b9004e0c0801302f90c4e18983ac8873132c21c43bb87760ff2370c25505320104370470784aa0a4c1334705881e10662658418895f095402682688917122c257846a8e070fcc1ca454987e61522380c44302cd10de21b80c9099210ba36dc241038111562318454857b0af41d6445186b61b6a218c4cb086110460e28411097a114237fc0b5057110ce25e84328dcb061c0da46cf810a017405980a6815f017401d80af00e90f86120816a83ff0f840ff427b84b60eb213cc27b04f21b92262c0b10d9d10862318420888712bc221449f893e131426b46fd804e023237dc02700dd10ee257843a8df30b5c09a83388def062c0da46f58de20232379c39509521232378c6ab0729114e24984528ddf01f40178117011512a624984a8839b0a24147835282f308440e781cd03fa01240bc80bf00491206240827e8ddb08dc0fe44d3897a104222cc45909a51bae21284a589961292374c38b05f9135626a84d28dcf0c340a380fa8dcb02ec07d46e38db20232233c4cb08cd1b8616982668dbf03ec36ec6af082d1b6e16b83368db31084231846e88c303cc03943b389aa11820abc3b302ad1b5e17283528dab0b3c1d641e38462091a0abc1e302ad1b4e0cc81db048d130e1e083fc8983019c07b445989aa12fa0eec4c50985055e1e681c908b213020a8c23b02a1054e0a981dd02ad0e9e1d383fa8da30d8419b44b586c20cd2250c4b30941102e20584b5073d1166267845888b7102c22d81d2893b135424e41b981e601da0dbc1b703b606e221ac46b080312bc21a43ff862e0402124c40107420ffa122c24903aa0912367c0450d511b36041804301291b2e1728270894f129c234c4bd08d11b2614e804302660252352c0470d4909ce12b82728d8f020c023829b012d02a604280a88d8b00c40ce86c3811a06fc20c84cb089d1aa604186a88d83107435fc4af09151af6126836f00720982236c46d088f124c22346bb83660282222c031088a023603e808c8d7300e40c8827500aa01ba050c07f014112de26784b688e3132423846b781de05a235ac05b01411ace0cb80748d63105c211c4c908451abe26484368d5b10e426584248d5712a4249841e8d530a5c04b444582ea106c25e84448d4f0ab40544495892e1252352c29b04d1) (ReplayFast.packedGroup 6 0x3de0eb81df009603da321c11f022e190a21bc029086d12de15384b6893302fc24c43c1851e0f023cdc3610f35001e0c880270512111420d80070f390f0e0d783c2891f0b1424746c981621b22397c2a500fe108c22f80090e5d1e4e151839885b7093c385404b80960b6a395c2a70e551c063808428877f02c439f43a78d4a02da1bbc3bf074e0dda0b8c1710cf91e2e07181b4837708e40dd40a18f1602823b1c11b0e691d2e02d874a8183095c041812d062e0d840608291002e0f041b3827285b70b6c383475d81661cfa247c795023e1d2c247800108421d9a19bc35d066d1b3609886cc8e5b04ac3c342c7827e1d4a0bec2c702f9038e0548239014d030e16080e30185146e077851a8e3f090426f4703848213f21c7c75d0db50b8e0f7841685870ea41c740c185c603041614573829a02b22b7c31b029a1d8a256c14109590fde13a871e841b02fc3814203854609fa0ffc1350e5907f61fb87928207040c0fe8202820715bc081857303fe08342bd40d9843a0362161c2cf05851eb614a83170b470b5c36845898b1205c42d14331860a0cc23bdc13f0ef51eae159814d014d1ea612d836705211b7e07080f68db30fb435942298dbe1b6411447a58646117a1e1c3730786004a36ac2d50da91ace019833506760b1408387a48d5b0c5c097833a8397072c35644a180ba02cc359411182221c5c250434d85460d323d1c13505051d3e10880d286170c2c22f473782161cda187c30f09991ace01f86b28967018c15882730e9e062c259471785461c5a197c2df027a1e8a089c3070592044c1974771835a0892388c141021a059a385c29f08bd1af614f847a807300b435e836f033e0644237803900f61c42200c02d01de1c2c164811b08011ce609287388ae30ac42b844bd807e12f20abc20d02ad1c0e093810283c303840f046db83461b6a19bc135066d08d611a81b48dcf070409e86e68de7068c3814175888e134c0ba4479849a11e221bc0ef0e52042405d8436869b0504186834c84ff0204186827f0e51117622e83f30de51c7608d871c8d5b02fc09386ac8e3b0b2438e471781021c5a259c4b30ee21d3a189c7a7066e0fe418947a786760a0c16a83128c5f045c085811f0c5d1e9604886d904bd1e5608f871c84f30a7c13c4717861a117a1aac35f06a90f7e1b0833a809302fc09380490396036a0bdc015004605ea01cc03907bd133e15284ce822b043c38b40fb822a03ea00bc29d002d0d4e15083528d970ec41e6421580520852114c0370d95089e11383d483f308a40fc4451853a11423b5c29d0ed51dfe14e879484cf02cc3bf4047808e099a0f5c1eb048d1e8e181834c8e4f00cc393808a8f430b243aa40c781de031a39fc29506c21bc239ec19f0e7d11ae188873c867b0c5c097833c88c3046c23540f1816603c219fc35706060cfa1d1c295074500f601e80b300ba1182367c0b30d9e1dc43bf46c583661b12103c0b5040d1e7e029872e899b102c26683f484f7096413d472982121ca23c0c0ef0e630424398447d88fa11b624d837082eb01ac003817486eb0dd417843df88da09821a9c27507bd07be18181ee81e3017436780f10efd073e173835281a30f1c06881ce87ab0f5420246dd854e1e0235ac0330d6a1b643aa40fb860e03ec36e808e817b02f40be444989aa11223cec4d300d503c611c80f08efb02d43be479b85ae0bea3ccc21904891e5e051875d0381079608f808e837f06fc0f281c08f2b04dc3c3479387f20eb23c8c31105561e420fdc1fb03691e461ae83548f1f0494366478d887606cc3c5c75d037d1e1e02287868f1301140d480968f0f06a404d46b782361ada3c2c1f703310abe0ef819884df0abc13747818f0202823c1c0f300f11e0621584150735017e154805f04e51dfe02e86a68efb00ec35440fb822a03ea257c18306ca0df2178c293095d08161af8204859b00ec05a82a905e20b323bdc307021e03ea22ec12106ae0c0c22e46ff8066097a132c29304c90e8e154836105710e760d2808c86730e8c16e42cd852e1bfa165c339011d0a6e166839d0595081e14b820684cf0a6c13345a580e207dc07b45a186220abc1a8459f80aa09d4036426d853e09b2138c10b046d082e03182b104e1081e01d8094840b0aac15c4203841608142b782030ae508161058205040e16822b8c06304e5082e2b8859f04161692333c1a3033e199a3bcc02d00d91dde019808c89731abc21182a509711dd607180248e4700cc371825e8d5b012406944978e461ab424b4773834a0e52360c115060e03ea19fc12301160ce6360832e85070ce4141833e8ee308e40da476f852e02c404a474582121d1238cc0330ecd03c60398075030e03c2378c2ad05710ffe378809087bf016c13643dd860e1c6204fc41f08560234000809e811700bc091808a84f3015413642378066022a10ac0ef021202ec064842f08461abc13c4017801e005c18b812d02060ffc04d833b046e08540ff43db87ba0f7c14841f987b607e23a7c063056202a2178c05f04e20bc403946d785261b5a267c07f028e0c343ac809e851300c435a423b866e0cfc18083ed08be128c1ca41cd851207341a8823b081112663a784ce88971264225476d851e0cda3b5c0430266026a3b4c0270ecf047c045438f87560e3a3b2c13f013d1c7e02a80270e3d)) (q (ReplayFast.packedGroup 6 0x834093874e82f7032c01c82570c2a033c30b8267005a0b1413a825f08ca092c04083070e15052612b80390196185402a826704ea1de2067c03901960254067821304b609640fe82570c2a099c146828b05020a1c1b083350daa0fac201814904ea0ae42e180b30bee016c0afc1b30db90526145809504b6096401c80cb03fa033c1408361066a0b1413381350c0200dc09786030432095c30a80150292170c07885f70a1e141c0b28328829300dc07784350e61033e04a825b04b207f4145828107bd032e04a80cb019e09640bd817f04ae056c0a482eb0716005400d80b309ca01d4270826b070a13a206dc28b002a008410681270422036a067c0cf012a05ec065817f0336099c3bb841d0d7e0a0412d85f502be1e542f9812f06c207620afc09502f6032c0bf80cf0bea056c09e819b04ce1ddc20e8443002a008416282090be6047c16483570ba2057c0b442098502096c12c81fd0679033e12c809502f6032c0bf825702b60524175838b0336099c3bb841b09a600cc13a859f0e4603ac16284e1056e0bea065c38b02f6099c0cd80150196033c107872301660b1410485d6841f032c1c5817b04ce005406784e08413032c1c5819b04ce1ddc20d84d30066025400a802107ee167c318815f81d60352067c27501e2175a065c38b02f6066c1338777083611a400d810b02be0b1437f82750196082410780b309b6033c258420f85ae17ca104c19b04ce1ddc1c5841700fa0c1c125870a8197099c1c5819b0eee106c234815f058a1bfc13a810b02f6107435f8433082e1abc019803901960c740898139042a1742065c15f02160a04143820f0196136c19982b8819705ec05982670716066c3bb841b08d20b1437f827504c6042c219841f0952105c019807d012a080412585d105aa02ec13d80cb07a60ee41b5870b061e1dca0afc10b071605ec133815f0412083c14582810da202541458281043e12d210ac0b309b5083e1c5817b04ce00e409c864b09b60fdc05985f2841300e401180150036008418e813909e6136c16480b30ba209d4012415f802a008404a80d504ce066c3bb838b0066106c26980eb0b3e03cc2f2411382261cc40af83dc82ff05340ad417b8716189c0cd82670eee105c2118033012a1ac43a9813d0cae056e1458230812b00e40d740938c1e00e61f082670502095c01c80950162024c39681310efe05fa049c095007205ec10a828b0502008434081a309fa024c0ad86bb0a1a0fcc15b833b0d15056e01c817b042a025434081a309fa024c276828b02b609240868119035618c20adc03902f6085404a8681034613f404984ed04121bb427c82b702b6142a0bfc6890bca18f413a840082f70a3414582810046005412287870352085c107821b02f605fc0f9824704660fac1b9409783e61b4a04ac2150502005404b80950f32137a10ac03907c2099c140825704821a040d4872d02621dfc26282150be2175c2f985c50ba202ec150805b022908561258257058e191c315869f0cbe0b2410a42c784ea100430d86310c9601fc15082c7060e1d62200c4010cc61d14316403987c2099c12b8463007219c223cc25708c7179413a8688807300e42f243e187c21a0405a877d0352005412a801b02af055c03a43e1840e1df43cc80b50e3d0e2e12b868884cf0954342420989da1414104850c846300840808213020908be39983e083ef08bc08e8121023217fa0d0c1a10d01043e30b810f0c0500060d280a10366000436141e183ee0782117c64304ce1842055c231045e02aa196c3110675045e31881170c050ca616383290e61099e08d81210bf9087614986f0825304a43d641ab852a168a0cac43b03660a9c3a3418784ce061c3674157831a0e241c58195070a017c36781b7065a1df414b80b5040e06ac3cc821f043a0814095813702a6118c0ab861d0c4a020418386210c460a7c23c415782ae19341b781b30a89055e09f85330a7214d4298853706de055a231c153036e18a40d9852f028a1a72196c05f0c1e0cb436786c50c4d0cb6231866b0d9e0cb430f446383361df4045c1a501150c4e020870680cb1d4403241e1830e0782167c42308be002424541d98f4e0c4c16781fc800f067400340d983b207540ac40d581b20352098c1310f0d0dce1b9827a877b0f6c261401786b6019400b8462873b06941c984a30956108c210848b00020e7211cc19f03221e320aac0e302a9078611c81e083e30ef40f881d081d303a43ba4481854e1202277c1ad0a7910be14b8788814306cc15380a0865b016c15081b30141098e01986e304c5062631781890c190ca6211842e8313046c08785f88117067c302402f805e022a091c18902460cac1938566831316642ce83290ad9048e1968568819b0624293408b8246022c39280cc857f0afc16e402589de13c40124529862e0cd20c4c1070a520622196c597065a1672294c32d0656152a293c1890a520c9c29341898a5a1534194854e82ef06240bb41bb830e02940dd42af83ee169403882ae8b4303ac1c182fe892700b438286fc830b05143954177830a00920a8c3e3080d01961ad831105ca118c24985a100ca05420b9c2850ed900ae015806a800705dc001817283b7076c0ea81988f6306ac35447af852e081225cc297016a0812138c10b0972105c138479d8526081219fc2c9067d) (ReplayFast.packedGroup 6 0x1a6207dc12104721a040808297026219c2064c0ef0191019e04e81b700ce0adc0a2872b085a06cc1ab83030a06056a033c1450682040414b809d036603ec08a86810d9a06dc297815301b2078c03386df03a2150208ac14503660d04080809d0efa081c0cd808d036e04ac0a9852e8197032c08a835082bf0c7412482450206086a08ac31907c60382080c0010c1d035617380d5039d02fe0008600813f1d3421d408f8002184a046c1b3054e05140818796801b023400482a7001a023618382a70202056c002843d0ef5019e0958522801b003408a405b805203bc3a0805a80af09d4130405180a6057a026c08f0d561dca000c05100020134044809d00ae00040e685de80af02dc3ce400180020146019808c800308c402b8639017e06e4028809f00ce122c212842b08321294229841503660a9c00081a505121dcc1cc8183037e064c2248226817f0634000409f86820a940268067034a051404f84a908a610540d98001073a1dcc05f8399037e0ed420b818306ca0a240c9844b06e108c636b83690739013602681cd804e0232026c5e30462013401981cd0bc209c409485d2809b08cc02b85cf0b96015c11a85c7009a0a64383848f0b9908d6018808c8467012c2ef423180ae17220e6c767039a105a117c5b70ac205942d7422d852a0cd20f6c29503da11aa115c6d7074d089e0e082270735087e095820684371524340407785ae01da10cc24d0e11053e16f814e842f0e943894215810e0c5c070405983660a9c12081a3021e1b6c3cb844f089a05140a184a5084612441ca839309160e6425b836b00b20f5424f837c84270adc2d84211836e022c27741618db61a42080c101084a1d9200ac2ab002902fe1538160803f049405f401d803a007a05fc087017d00de164803681830a74060420f81ca0fea106c7010e5500561ae8095002a0cb2082c2350209082630b871d0c0107f6120868e82c3108c0b041ed87da0e520f3c2c301c1074e034851883a3058c28e41678dce059a0d3c3e7034d018e158806305d20b940aa41cd86061cba0d3c3e901c1068639e86eb0e55048637981b30956115436d40fb82420d5c0a2822f0309015e02b86ee811b06940468057883e015c20b400b834e002c07d405788a610542118056828f0c340a3817682d309340b4843a8333042424b417f849a05a40c2416182c212dc1a5872a82f7082c19784c882f30c0c08f8357059503c6078819881d303bc003400b8016111200fc01f01d1015e0d281b3054e0e74000848b096e12ec39581bf0732060c25780570456074a0bbc72b02d310b40ad415182a2101c1f280e081d30044074411385ae1e8a01bc0370225058603f82ce81830aa406040178ea2005a0adc07f090103a616080e905d505560aa80a682b30ea41d082dc82af1e2c054414f858a0bea0a4c71b04f105063708608827f0914081854682230acc2b9410f897606cc1c7410384821a02080c0810ec1005600a83bc81d3005407440f1802a05da072c01507b5038600a82908043008411240d385fe034c17e40dd878e07b40e840d3878a0af205fc015017e010c39c81010932056406c80e101ca1c840bc80d281b70ebc0f383cb08b2089a038c0710f09035607082fc819f0c8423d40cb851e0732063c02d0b3d01de188807681430aa41394095852a1cea049c201020501ee14283c080ef0a5419b405b8052031a01cc2a30615008e12786bc8043088c11682468037068c34040158072183c1c5801500420a2c1408255049601f40d284dd003617bc01180270996080420f84170952016c15b85010e161dcc19083d707da0ed41fa869b09a21be435684950c8a1974088835880b7095400a85ef004b132c20f84a9034a0e4a00dc01b002a11e200dc1a5004213fa00ac2570d12099c04981a50066005431381b301b9005612a8015003602cc2508156804706840108681048a1c0a010c077012a0054010805b004a03540758022804b00e406580cf0c2e0d5c30c826704ae185404a824b0c020b2408d84d909e6087c10c81390a2a14240bf832102c217dc3a982a10eb1008e01c80cb019e185c02d807704ce095c30a8095002a008406a80db01e6043c2e1802d04ea167c207846704be0c9c011801500360084012821f0a21016e03b8267019600e4067861704ae185403d805b0c320d7c27585130592180407985c304ea143a02dc07b00ee032c01c80cf0c2e095c30a8267012a005402d85f701e2170c01682750b3e118420986010886036c301810f028205a202dc0cb0072033c30b82570c2a025402d87350ec6043c06d860080f701dc13380cb0072033c30b82570c2a025400a802101d6035430082c9023603bc27185130b8602cc1af85f70e96186203bc0cb0072005400d807b0b8604fc07580f10bee01dc0c682570072032c30a805b0336028209fc0390196053c301807b0b860b1412b861504ce005407885f7027e05240798601006e0ca20a7c0cb007201ec2e180cf0c2e095c30a80950516095400a8259050e056c09e814905ea0bbc079860105ba0e8407885f700b61d8c30c814f08120d420a4c0cb007201ec2e182c504ce095c30a8015003603c42fb8753097a109430384670ea901ee1628267019600e412b8615005a09d412f846f00f605ec30181490072032c04a828b002a008407580ef0c02))) (q (q (ReplayFast.packedGroup 6 0xd7c3a880a3031204e405b82170e2a0ddc05d8191024502ee33a86070e4e18d205bc56b032219dc33a83150c6902d60ed86e4815f0efc00040a3800202c43d740a180021d742f2409f8ea2000204ec6c90001021604280008013094c004825108fa1bec205847704ed026e151857102f60de40d88398811f07ec07f408d8e7e0002043c1a50db21bd2041c24d083611a420b802700fa0a7c3d2870e80ff046408e860080e3069403e835703ca139c171406f852e1b32030c1df00c2055a032c2970d9a010c3d8405f816210ba02dc11b05921c7424484d3086600d202cc45b08ad00d601a819101de1d5c00b405385be09d40a480c680a303dc038404d84821044037402987560ce200fc3f90785007609380d680030004313401986ae0d3200bc029019100560d2804c801b178400684a10002189402e80b3030e0054057866d0c1a0a2420f84a90e7a1a0a00ac0410dae0e2403a400d8c4a00060068015002e178400a800d047219ec0008015001a0dd434d40018876109c2698425086206541bc823900a6040414b80150002003400f805104de028433c800f0032016400e81a90f0e1cb409881070cc2192405d805a80a3007c00a800d0d3d007e028816907b200b421d842708ea134c2128467032a0004063835304ea0dec15d80df05c20984242836d073d007600a8001001a19fc1378692802f040400a8001001a12e435140158202007400f805108061e4409e8743002e017c228829d0106019400a863e80cb007c11c874300be1dfc334401f803a12e43a1805f0bbd005e00f805f003a1d0c25c8017021e17a200fc1b3003d017e02c801d09720a9c1ad829d010e017c0cf82390e7a01fc251812d026e108c03284bb0bcd021e00e82ab06220d6c228829d01061dfc043843b032a01442138379080611d4137879106a204f416f83530c82005607780150206041c10640878efe007425c85dc80bf007425c85d9003a0aac188835b087601442138403002e11d41a882df06a619aa00ec01d053a0004153874306c2017c33f81370efe081c2ed85ed033e01fa02fc743003a000402c85ed059a043c34b401d8366000400e867f003f0e3c21d401d8efe000411c866e8037032c0704001803a021c00082970036014c1a0800d013a017c1268169099e0c0400f866280bf006c21d842b08a608e40d9801d010e012c0008297001a19cc0988160803b021c000801b018a0d04006809d02661dac16b812906c2027c0a2819b0f3e054c1418301084a0fb425281b3047206540b4839706ca06dc2c1829b076e11b42414001810e026c094801d049a006c0298001099e180a00ec0870096023a00dc0870096021c000808d013604a400d85c10b7e09340a3401b8136021c079879b028a0d040d9872b085610543c9837900be00740ff801a811b02340a280b5049a028c043809f060205da05ac087016a04cc10385ee816b021c0d98145054a00342f5877d016a1e0c0cd818d0ebd028e0a28297001a05fc05181a1061a17543278659016a1e22046c087052e0d04006809d02521e3c00f80b5060205fc2f54087811a093405b8087052e020c05f82a5013a051413f81b3030a006c0bf842b03421dfc18084150ca212dc0608361036e0452046c08d016e021c3a186750efe006e0a282a50036033a046c0b7010e1d0c043808d040e08e42f7408d810e02dc09b819f0119033e08180ce80ff0dbc126807f04760b141c984a70ea902de0438297017e00340c281b30856035422986db0d0202dc11c86630e5a19ea05bc0b7001a178205bc087017e003410f8185084a10e439486528147090407d4087817e036c04d836101460c5c0438001036602740db8295068205143ad842b082a12dc08a817f024202dc297821101b21b7c14c851d01de1702090c001028104561a08349068616d42c2854301ce0ad40f382ea814706cc04e81b70682054c0a28585013a0d040a9814509ee0a94051842b085a10540ad8343096d036e04d82a5013a0e8c05b805f06f205140d9874881ab02ec0cc40bf817e045406d80d502421dfc0814121847218d208ac0d501b6040c09085d081ab00042fd811501b61dfc31a819f01a9048609b8206822b18dc07dc2a50346051406740db801a18ea06ac145054a033e0d98796813f04cc0d5409b801a0004306406781d6053a00fc043024a007c04d400d80ce040404f8121001a19fc0678655043e178a067c067024219fc0068101052e08e4332872d0cf9027e08084b90bca03ec21d842b082a1094080800d0f5e0d7c15581b3054e0a5c041831d00fe02740908399096e0de4201826f0d02027c1e78387041e08ac08a830106a20bb40db80cf0b760c8c10940cf84fa033c18f85b2813f06cc21d842b082a0a9c1cc837904de12dc214844308a61094252842d06be019c03f80d506d20e2404f839107e20fbc06d81c3031e05b41e484bf093a135420281430306033c127825306f9060e21d842908861adc31e416d854e040403f81830a2e16f40ad8069064a05b20c1c0cf0656093c27a812b0cbd036e0de80db0b3613ec06740d5836610ec2158415054e0e641bc826f096e100c229835f0556019c04e822b071a06340e1823d047e090c08a8301060a0d5406a84050376169426b81dd03061b2c11741838b7205942b141158876109403f81690046) (ReplayFast.packedGroup 6 0x1a2a00fc03b004607d403940138026006e00886848027004c00d8129003e042c32b401f8026041c00d82d7012a1a34046808b02520d8414a80a10c06043434080210056185200dc29506c202340458013020e01c4050802d00fe1a040ec83ab0036045c10a86ad0062011c1f680b50dea010c30a80ef0071006e009810b0212010a009c29500e202840168013013a0b5c094801b00821854301805504ea1ae430380210d1a01dc2358681010a068c02683fd031a007a020c01b002604a416b8361046e069420f841708361074254845309a6110c0f6868d0082044c1f687728083069405081030d02071402080c70e22197a020c0a106c20a5403480408037004c04e812905ae0d8414a80b5013e00ac34681030d02068c00d8237083e107422984430b4202fa00dc361049a180c1c182ff01d61c5c21f871080270a5400d831701420d84016808d0116011411b81a5083e10741ff84a908a6110c1f6873d072614a435986ad06d209d40818245038a06bc0c680690aae02fc06880130ced0116046808b0c1d00e60388295042a0c5c1b080a1005a015413a80c7081e103423384710e1e09b416282df02e608b417c812f010a0eea00dc0a1049a00e402180ef011a022c30182030d1a027c00d80530c29010e0078600807318f4050831d01de0fdc021865f013e00e43464043814208dc20d8433083e12a40d2802d095a1e0416281ed0d190106019807d049a021c15180f4807702ac123402381560102010c275005a0934040830d0e2e008c206846508e6031c12f836100ce09e2007c08b0076016c0218045001e023c03880b30dca008403284c1048e014408180a3011a02ec095804f0c7a046c28d81910cf5016e053805b00be04dc345405f80b600ec0458001002202bc343868304ea04fa02dc08b02be00ec045801100be01bc05186710c7a1a3402d86848077022c038805d00ea00ec03c404780f6066c00882970116011c05b80990076010c0cf8667026e04ac33486330cda018c18a866a80f7069430740798096024a032c1d703aa06d2024c03f00c20194024407580e2017403080a4809701240f0804b0bc9012602485e480e701e42f24065832e179201dc03b0bc9018604b85e4807f00fc2f2405d80ba1792015c02b0169006e14a801a80970174039404980ba01d2023c08b0d5101060f98246807b012417781ca80630d9c03d402b826a0dfc0ec400782de001c0458064800f182c0038025807a1792003c007004a04a40c88031033a004432d810b0122107c20b841b08a61abc269802b000a1cdc34b81c500ee07f2012c0110d3206440ce80250ed200c41b78060804b004434a800786de001a008c0410bca00441b4804b004a011c074863c808f011c3074025808e0dd402085e500220da40128606800312cc000409b8136000202fc05f000102fe0b380008177055400040b7898a0002055c0ab000102d62b880008167038c00040b18f560002056c20b000102a62648000807b00f400040a78ede0002042c08501c902960548000812f02cc000405d80ba0002049c0a70001023e3538000811702c40004071855a0002030c41f02ea106a023c00100220dd402085e5052602c4363870d008e1bc416283890f32012c10282f500c204ac346863d0a3610dc0c8865080c3040c028c51f0a8e01a429d402180c20002008c08500020bc435281ad0116008405a82b704ca0b4c16c829304d2003c008804b0dae179412e82ad041e01440498383012e04e42b285770af615e404783b503d20f3407b82ef098e082c24d819100e20e0204bc0010dae012c149826505a60b4416c82c504d20bc435285e5055a029404b868d032219ec0bc8606812f164c2b2858d0b1e0ec409d83c9040212fc1d98096814b00040078011029a044418d818b0209025e04280f902a21a342ca834703f21604052858681270004042838d0ae20bb417b81f1011e04e42b78151012e024c2c685910b2a162c13583450d41024e0348092812f16ac2c485ad0b4e16a41a2867c8127156c2ae855f0aaa15641a28170811f15942ba80690aa1014600082ad056e0b4c168804b00a2076c06e83850dca025c3748571015a039c175814d069e04e404982250d01008600080850dae012c149826505a60b6417886a5055a041c0fb802101ba083c04b877080430004042826505a6012c14986a503ee062408380b505a20b64134800f00220bc4156820f011e0e340f883d1035a0082047c001011e02b40a580a5035a08840f58222814b02140d380fd0f520eb2047c001014a062c04740b5800209941498269001e0ab4353821d05e602d405b838c816b00041498269001e1a9c17886d7016902de07186f680e30d8c1b840418002010402e829301660c4c37882f500e500e600081a5046e1074221841f08a612a420b824d00fa0a8c1c980150072117c1b5836d02ce0c2412084cc801300041518303023e01f40d2801500e207941f883ef0166105c21085e503de0b6c10c80090049006e0008085055a0d74188801a80c70004031820a809f14940e9852080530004051818902720d7c02780b30051013e295821706ee1c5406640298146013c1af8189027202dc15780bb0052056405f80d30afe154c04b81650af902fe04283d1079e0afc07840bb810a0bec17f80c307a203c205bc0010bca)) (q (ReplayFast.packedGroup 4 0x4c3458689015a027c16f803d0d1a006432b400180220014012800104ea1a12000c013000a009401184cb083a1afc20d84d3034a009c0088103047e090c0008055030201b437d818f01d603b40b2816302ba002433a867b0e46124c1b6836b002a05f2004c013004e132c20b841d0d7e106c23486af0396195c34586850d82015c00a836d06d602f2000c02300421a2404f80010d1a0adc004402980260644265841700fa004433b86750cf6027c12681ef0d19008e0028103002f183c045806e802b0fbc19840058026004400d8005002a0174030800f0c2e005c058804900520dbc30340178026185c300807100c2017404980750d1a1c742448469009600fc3d08606802b00140218013000a006c00a80a30c2e0c5404f8614802b006c002868d001e0036009861704120c541ab848d090e185420a847f0135001600d80230d1a003438c841d0d7e106c21984170d5e107c254800500ba0184058801500921cf431a4015806e012439e8650800b006c011868d001a1c6420d843309a6047c019823f0482090c00a82c901de001400b81bd0ead0056346809f002a020c32340058e32106c21984d3023e00cc164822901de00d400b802f000a02e41dc806b0392063c02c400d8026192c04f869f07ee0032011c01b00420cfc31e40218026) (q (ReplayFast.packedGroup 3 0x184000c01b00021a240018005801e183a001c4cb083e12a401080830ee5000600780470002110420c84cb000500060238001001e000e04f80210d1a000c22e8681002e00343004001813e0084265811f083e114c00281b1015204f400083570d190026038801e800300040b54007800214fa002c0010381000e00886128003004c0818005004a004401184cb083e12a400080090006001c34d873d0cf5001e04f868d004a132c20b847f083e10541ab809a8007004c00280250046000408180090052132c20f8447034a004434c869f0cee001c1b786b501d60574001800b058a071c00e865e80130094265841708fe) (ReplayFast.packedGroup 0 0x140008049000600040448009000606b402380068007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12103 : (runProg 5 (evenMask 217) (s12103,get4 s12103 0) p12103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3938 := (m.poolC true [41] [4, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h64 h80 h85 h104 h108 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u116 (R u104 Z2891 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2897 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2904 104) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6445 u21 21) u64 64) u85 85) u128 128)
  have u89 := (R (R (R (R Z6446 u21 21) u64 64) u85 85) u128 128)
  have u59 := (R (R (R (R Z6447 u21 21) u64 64) u85 85) u128 128)
  have u123 := (R (R (R (R Z6448 u21 21) u64 64) u85 85) u128 128)
  have u16 := (R (R (R (R (R Z7422 u21 21) u64 64) u80 80) u85 85) u128 128)
  have u24 := (R (R (R (R (R Z7577 u21 21) u64 64) u85 85) u88 88) u128 128)
  have u54 := (R (R (R (R (R Z7631 u21 21) u64 64) u85 85) u118 118) u128 128)
  have u55 := (R (R (R (R (R Z7632 u21 21) u64 64) u85 85) u119 119) u128 128)
  have u53 := (R u55 (R u54 (R u37 Z2703 37) 54) 55)
  have good : Claims4 f s12103 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1500,(R (R Z3210 u118 118) u128 128),(R (R Z6916 u64 64) u128 128)⟩,⟨(R u37 (R u1 Z212 1) 37),(R u101 Z1890 101),Z3670,(R (R (R (R Z7587 u21 21) u64 64) u85 85) u128 128)⟩,⟨Z666,Z2276,Z4344,Z666⟩,⟨Z935,(R (R Z2646 u119 119) u123 123),Z5193,Z935⟩⟩,⟨⟨(R u65 Z32 65),Z1550,Z3380,(R (R Z7094 u64 64) u128 128)⟩,⟨(R Z323 u8 8),(R u37 Z1971 37),Z3789,(R (R Z7790 u64 64) u128 128)⟩,⟨(R u16 Z687 16),Z2332,(R Z4752 u8 8),(R u16 Z687 16)⟩,⟨(R u24 Z1109 24),(R u121 Z2931 121),Z5432,(R u24 Z1109 24)⟩⟩,⟨⟨(R u65 Z65 65),(R u24 (R u16 Z1620 16) 24),Z3470,Z7239⟩,⟨(R u65 Z450 65),(R u121 Z2106 121),Z3859,(R u65 Z450 65)⟩,⟨(R u16 Z728 16),Z2382,(R Z4815 u8 8),(R u16 Z728 16)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R u121 Z2978 121),Z6721,(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1735 u38 38),Z3589,Z7383⟩,⟨(R u91 Z544 91),(R (R Z2193 u44 44) u59 59),(R (R Z4012 u8 8) u100 100),(R u91 Z544 91)⟩,⟨(R u16 Z787 16),(R u108 (R u104 Z2472 104) 108),Z4973,(R u16 Z787 16)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u121 Z3138 121),(R (R Z6812 u21 21) u85 85),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1510,(R (R (R Z3259 u119 119) u123 123) u128 128),(R (R Z6961 u21 21) u85 85)⟩,⟨Z247,(R u101 Z1896 101),Z3745,(R (R (R (R Z7604 u21 21) u64 64) u85 85) u128 128)⟩,⟨(R u16 Z672 16),(R u37 Z2287 37),Z4520,(R u16 Z672 16)⟩,⟨(R u91 Z970 91),(R u120 (R u116 Z2686 116) 120),(R Z5317 u100 100),(R u91 Z970 91)⟩⟩,⟨⟨(R u1 Z37 1),(R u27 Z1566 27),Z3386,(R (R Z7136 u64 64) u128 128)⟩,⟨Z349,(R u104 (R u101 Z1985 101) 104),Z3816,Z349⟩,⟨Z704,Z2342,(R Z4761 u8 8),Z704⟩,⟨Z1138,(R u121 Z2940 121),(R Z5466 u100 100),Z1138⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1658 u80 80) u88 88) u128 128),Z3508,Z7278⟩,⟨Z481,Z2135,Z3866,Z481⟩,⟨Z761,Z2394,(R Z4857 u8 8),Z761⟩,⟨(R Z1329 u25 25),(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),(R (R Z6751 u21 21) u85 85),(R Z1329 u25 25)⟩⟩,⟨⟨Z161,(R Z1761 u100 100),Z3635,(R (R Z7491 u21 21) u85 85)⟩,⟨(R u91 Z558 91),(R u108 Z2205 108),(R Z4032 u8 8),(R u91 Z558 91)⟩,⟨(R u16 (R Z799 u8 8) 16),Z2541,Z5081,(R u16 (R Z799 u8 8) 16)⟩,⟨(R u27 Z1403 27),(R u121 Z3150 121),Z6839,(R u27 Z1403 27)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1531,Z3353,Z6986⟩,⟨(R Z272 u38 38),(R u101 Z1904 101),Z3750,Z7691⟩,⟨Z676,(R u101 Z2304 101),(R Z4584 u100 100),Z676⟩,⟨(R u24 Z1001 24),(R (R u54 (R (R Z2774 u38 38) u53 53) 54) u56 56),Z5322,(R u24 Z1001 24)⟩⟩,⟨⟨(R u1 Z41 1),(R u91 Z1585 91),Z3413,(R (R Z7187 u64 64) u128 128)⟩,⟨(R u104 Z383 104),(R u101 Z1997 101),Z3824,(R u104 Z383 104)⟩,⟨Z714,(R Z2353 u38 38),(R Z4771 u8 8),Z714⟩,⟨Z1148,(R u57 Z2948 57),Z5552,Z1148⟩⟩,⟨⟨Z88,(R u37 (R u1 Z1677 1) 37),Z3547,(R (R Z7319 u64 64) u128 128)⟩,⟨Z501,(R u108 Z2145 108),Z3878,Z501⟩,⟨(R Z771 u80 80),Z2429,Z4906,(R Z771 u80 80)⟩,⟨(R Z1357 u89 89),(R u116 (R u108 Z3098 108) 116),(R (R Z6763 u64 64) u128 128),(R Z1357 u89 89)⟩⟩,⟨⟨Z184,(R Z1813 u100 100),Z3642,(R (R (R (R Z7500 u21 21) u64 64) u85 85) u128 128)⟩,⟨(R u108 Z600 108),(R u108 Z2256 108),(R Z4152 u100 100),(R u108 Z600 108)⟩,⟨Z898,(R Z2565 u52 52),Z5090,Z898⟩,⟨(R u91 Z1424 91),(R u54 Z3175 54),(R (R Z6855 u64 64) u128 128),(R u91 Z1424 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1540,Z3373,(R (R Z7030 u64 64) u128 128)⟩,⟨Z297,(R u101 Z1936 101),Z3776,(R (R Z7740 u64 64) u128 128)⟩,⟨(R u16 Z683 16),(R u101 Z2316 101),(R Z4733 u8 8),(R u16 Z683 16)⟩,⟨(R Z1036 u88 88),(R (R u55 (R Z2829 u53 53) 55) u56 56),Z5388,(R Z1036 u88 88)⟩⟩,⟨⟨(R u1 Z45 1),(R u91 Z1596 91),Z3443,(R (R Z7217 u21 21) u85 85)⟩,⟨(R u1 Z408 1),(R u104 (R Z2059 u100 100) 104),Z3839,(R u1 Z408 1)⟩,⟨(R Z719 u80 80),Z2378,(R Z4782 u8 8),(R Z719 u80 80)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u119 119),(R u57 Z2955 57),Z5569,(R (R (R Z1198 u85 85) u88 88) u119 119)⟩⟩,⟨⟨(R u1 Z100 1),(R u101 (R u65 Z1703 65) 101),Z3564,Z7347⟩,⟨Z509,(R u108 Z2157 108),Z3938,Z509⟩,⟨(R Z775 u80 80),(R (R (R Z2456 u40 40) u44 44) u64 64),Z4958,(R Z775 u80 80)⟩,⟨(R u91 Z1381 91),(R u57 Z3117 57),(R (R Z6793 u21 21) u85 85),(R u91 Z1381 91)⟩⟩,⟨⟨(R Z192 u100 100),(R u37 Z1879 37),Z3661,Z7552⟩,⟨Z618,(R u108 (R Z2270 u100 100) 108),Z4212,Z618⟩,⟨Z914,Z2594,Z5099,Z914⟩,⟨(R Z1470 u25 25),Z3203,Z6901,(R Z1470 u25 25)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1501,Z3211,(R (R Z6931 u64 64) u128 128)⟩,⟨(R u101 (R u65 Z227 65) 101),(R u101 Z1891 101),Z3712,(R (R Z7591 u21 21) u85 85)⟩,⟨Z669,(R u37 Z2278 37),Z4395,Z669⟩,⟨(R u27 Z945 27),(R u120 (R u116 Z2678 116) 120),Z5226,(R u27 Z945 27)⟩⟩,⟨⟨(R u65 Z33 65),Z1551,Z3382,(R (R Z7098 u21 21) u85 85)⟩,⟨(R Z324 u8 8),(R u55 (R u37 Z1972 37) 55),Z3810,(R (R Z7836 u64 64) u128 128)⟩,⟨Z689,Z2335,(R Z4754 u8 8),Z689⟩,⟨(R u54 (R u24 Z1110 24) 54),(R u121 Z2932 121),(R Z5433 u100 100),(R u54 (R u24 Z1110 24) 54)⟩⟩,⟨⟨(R u65 Z66 65),(R u24 (R u16 Z1623 16) 24),Z3472,Z7242⟩,⟨(R Z455 u89 89),Z2112,Z3860,(R Z455 u89 89)⟩,⟨(R u16 Z732 16),Z2385,(R Z4819 u8 8),(R u16 Z732 16)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R u121 Z2979 121),(R (R Z6730 u64 64) u128 128),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1737 u38 38),Z3613,(R (R Z7387 u64 64) u128 128)⟩,⟨(R u91 Z554 91),(R u108 Z2198 108),(R Z4016 u8 8),(R u91 Z554 91)⟩,⟨(R u16 Z789 16),Z2488,Z4976,(R u16 Z789 16)⟩,⟨(R u27 Z1398 27),(R u121 Z3142 121),(R (R Z6813 u21 21) u85 85),(R u27 Z1398 27)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1512,Z3341,(R (R Z6962 u21 21) u85 85)⟩,⟨(R (R Z269 u8 8) u38 38),(R u101 Z1898 101),Z3746,(R (R (R (R Z7622 u21 21) u64 64) u85 85) u128 128)⟩,⟨(R u16 Z673 16),(R u37 Z2290 37),Z4528,(R u16 Z673 16)⟩,⟨(R u91 Z980 91),(R u120 (R u116 Z2691 116) 120),Z5319,(R u91 Z980 91)⟩⟩,⟨⟨(R u1 Z38 1),(R u27 Z1572 27),Z3388,(R (R Z7144 u64 64) u128 128)⟩,⟨Z350,(R u104 (R u101 Z1986 101) 104),Z3817,Z350⟩,⟨Z705,Z2345,(R Z4762 u8 8),Z705⟩,⟨(R (R (R Z1143 u85 85) u88 88) u118 118),(R u121 Z2942 121),(R Z5467 u100 100),(R (R (R Z1143 u85 85) u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z70 65),Z1659,Z3509,(R (R Z7282 u64 64) u128 128)⟩,⟨Z484,(R Z2139 u44 44),Z3868,Z484⟩,⟨Z764,Z2398,(R Z4869 u8 8),Z764⟩,⟨Z1350,(R (R (R Z3074 u52 52) u59 59) u64 64),Z6754,Z1350⟩⟩,⟨⟨(R Z162 u8 8),Z1773,Z3637,(R (R Z7492 u21 21) u85 85)⟩,⟨Z565,(R Z2222 u123 123),Z4096,Z565⟩,⟨(R u16 (R Z801 u8 8) 16),(R u54 Z2547 54),Z5082,(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1421 91),Z3155,Z6842,(R u91 Z1421 91)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1534,Z3355,(R (R Z7000 u64 64) u128 128)⟩,⟨Z287,(R u104 (R u101 Z1932 101) 104),Z3756,Z7699⟩,⟨Z678,(R u101 Z2307 101),Z4596,Z678⟩,⟨(R Z1013 u52 52),(R (R u54 (R (R Z2776 u38 38) u53 53) 54) u56 56),Z5324,(R Z1013 u52 52)⟩⟩,⟨⟨(R u1 Z42 1),(R u91 Z1586 91),Z3415,(R (R Z7202 u21 21) u85 85)⟩,⟨(R u104 Z386 104),(R u101 Z1999 101),Z3830,(R u104 Z386 104)⟩,⟨Z715,Z2368,(R Z4773 u8 8),Z715⟩,⟨(R u55 (R u24 Z1158 24) 55),(R u57 Z2950 57),Z5557,(R u55 (R u24 Z1158 24) 55)⟩⟩,⟨⟨(R u1 Z89 1),(R u37 (R u1 Z1678 1) 37),Z3550,(R (R Z7326 u21 21) u85 85)⟩,⟨Z506,(R u108 Z2154 108),Z3880,Z506⟩,⟨(R Z772 u80 80),Z2430,Z4915,(R Z772 u80 80)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z3105,(R (R Z6766 u21 21) u85 85),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩⟩,⟨⟨(R Z189 u100 100),(R Z1814 u100 100),Z3644,Z7525⟩,⟨(R u108 Z606 108),(R u108 Z2261 108),Z4156,(R u108 Z606 108)⟩,⟨Z905,(R u116 Z2582 116),Z5091,Z905⟩,⟨(R u91 Z1425 91),(R u54 Z3178 54),(R (R Z6873 u64 64) u128 128),(R u91 Z1425 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1542,Z3375,(R (R Z7052 u64 64) u128 128)⟩,⟨Z298,(R u101 Z1938 101),Z3780,(R (R Z7758 u64 64) u128 128)⟩,⟨(R u16 Z684 16),(R u101 Z2317 101),(R Z4735 u8 8),(R u16 Z684 16)⟩,⟨Z1095,(R (R u55 (R Z2830 u53 53) 55) u56 56),Z5400,Z1095⟩⟩,⟨⟨(R u65 Z62 65),(R u91 Z1598 91),Z3446,(R (R Z7221 u21 21) u85 85)⟩,⟨(R u1 Z411 1),(R u57 Z2076 57),Z3840,(R u1 Z411 1)⟩,⟨(R Z723 u80 80),Z2379,(R Z4788 u8 8),(R Z723 u80 80)⟩,⟨(R (R Z1199 u88 88) u119 119),(R u121 Z2973 121),Z5570,(R (R Z1199 u88 88) u119 119)⟩⟩,⟨⟨(R u1 Z101 1),(R u101 (R u65 Z1704 65) 101),Z3572,Z7353⟩,⟨Z510,(R u108 Z2158 108),(R Z3980 u8 8),Z510⟩,⟨(R u16 Z781 16),(R u108 Z2462 108),Z4959,(R u16 Z781 16)⟩,⟨(R u91 Z1387 91),(R u57 Z3118 57),Z6801,(R u91 Z1387 91)⟩⟩,⟨⟨(R Z193 u100 100),(R u37 Z1881 37),Z3663,(R (R Z7556 u64 64) u128 128)⟩,⟨Z640,(R u108 (R Z2271 u100 100) 108),Z4303,Z640⟩,⟨Z930,(R u55 Z2606 55),Z5100,Z930⟩,⟨Z1476,(R (R Z3205 u118 118) u128 128),(R (R Z6904 u21 21) u85 85),Z1476⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1503,(R (R Z3234 u59 59) u64 64),(R (R Z6946 u21 21) u85 85)⟩,⟨(R u101 (R u65 Z233 65) 101),(R u101 Z1892 101),Z3722,(R (R (R (R Z7596 u21 21) u64 64) u85 85) u128 128)⟩,⟨Z670,(R u37 Z2284 37),Z4472,Z670⟩,⟨(R u91 Z964 91),(R u120 (R u116 Z2680 116) 120),Z5228,(R u91 Z964 91)⟩⟩,⟨⟨(R u65 Z34 65),Z1552,Z3384,(R (R Z7101 u21 21) u85 85)⟩,⟨Z334,(R u37 Z1973 37),Z3811,Z334⟩,⟨Z702,Z2339,(R (R Z4758 u8 8) u100 100),Z702⟩,⟨(R u54 (R u24 Z1111 24) 54),(R u121 Z2933 121),Z5443,(R u54 (R u24 Z1111 24) 54)⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1656 u80 80) u88 88) u128 128),Z3491,(R (R Z7256 u64 64) u128 128)⟩,⟨Z459,Z2117,Z3861,Z459⟩,⟨(R u16 Z733 16),Z2388,(R Z4820 u8 8),(R u16 Z733 16)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R u121 Z2980 121),(R (R Z6747 u64 64) u128 128),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1759 u100 100),Z3632,(R (R Z7391 u64 64) u128 128)⟩,⟨(R u91 Z555 91),(R u108 Z2201 108),(R Z4020 u8 8),(R u91 Z555 91)⟩,⟨(R u16 Z796 16),(R u57 Z2490 57),Z5073,(R u16 Z796 16)⟩,⟨(R u27 Z1399 27),(R u121 Z3143 121),(R (R (R (R Z6817 u21 21) u64 64) u85 85) u128 128),(R u27 Z1399 27)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1513,Z3351,(R (R Z6965 u21 21) u85 85)⟩,⟨(R (R Z270 u8 8) u38 38),(R u101 Z1899 101),Z3747,(R (R (R (R Z7626 u21 21) u64 64) u85 85) u128 128)⟩,⟨(R u16 Z674 16),(R u37 Z2291 37),Z4548,(R u16 Z674 16)⟩,⟨Z989,(R u116 (R Z2697 u100 100) 116),Z5320,Z989⟩⟩,⟨⟨(R u1 Z39 1),(R u91 Z1580 91),Z3390,(R (R Z7162 u64 64) u128 128)⟩,⟨Z352,(R u104 (R u101 Z1988 101) 104),Z3818,Z352⟩,⟨Z706,Z2348,(R Z4766 u8 8),Z706⟩,⟨(R (R (R Z1144 u85 85) u88 88) u118 118),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z5472 u100 100),(R (R (R Z1144 u85 85) u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z71 65),(R u37 (R u1 Z1666 1) 37),Z3545,(R (R Z7307 u21 21) u85 85)⟩,⟨Z485,(R Z2143 u44 44),Z3873,Z485⟩,⟨Z765,Z2404,(R Z4874 u8 8),Z765⟩,⟨(R Z1355 u89 89),(R (R (R Z3076 u44 44) u52 52) u59 59),Z6758,(R Z1355 u89 89)⟩⟩,⟨⟨(R Z163 u8 8),Z1787,Z3639,(R (R Z7495 u21 21) u85 85)⟩,⟨(R u16 Z570 16),(R u108 Z2252 108),Z4148,(R u16 Z570 16)⟩,⟨(R u16 (R Z803 u8 8) 16),(R u54 Z2558 54),Z5086,(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1422 91),Z3158,Z6843,(R u91 Z1422 91)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1535,Z3359,(R (R Z7008 u64 64) u128 128)⟩,⟨Z295,(R u104 (R u101 Z1933 101) 104),Z3762,Z7735⟩,⟨Z680,(R u101 Z2310 101),Z4616,Z680⟩,⟨(R u116 Z1025 116),(R (R u54 (R (R Z2777 u38 38) u53 53) 54) u56 56),Z5326,(R u116 Z1025 116)⟩⟩,⟨⟨(R u1 Z43 1),(R u91 Z1590 91),Z3417,(R (R Z7214 u64 64) u128 128)⟩,⟨(R u104 Z392 104),(R u120 (R u104 Z2047 104) 120),Z3833,(R u104 Z392 104)⟩,⟨Z716,Z2376,(R Z4778 u8 8),Z716⟩,⟨(R (R (R Z1196 u85 85) u88 88) u119 119),(R u57 Z2951 57),Z5559,(R (R (R Z1196 u85 85) u88 88) u119 119)⟩⟩,⟨⟨(R u1 Z92 1),(R u101 (R u65 Z1692 65) 101),Z3551,(R (R Z7327 u21 21) u85 85)⟩,⟨Z507,(R u108 Z2155 108),Z3881,Z507⟩,⟨(R Z773 u80 80),Z2432,Z4953,(R Z773 u80 80)⟩,⟨(R u91 Z1379 91),(R u57 Z3106 57),Z6773,(R u91 Z1379 91)⟩⟩,⟨⟨(R Z190 u100 100),Z1822,Z3645,(R (R Z7530 u64 64) u128 128)⟩,⟨(R u108 Z611 108),(R u108 Z2262 108),Z4179,(R u108 Z611 108)⟩,⟨Z906,(R u116 Z2583 116),(R Z5092 u100 100),Z906⟩,⟨(R u91 Z1426 91),(R Z3181 u64 64),(R (R Z6877 u64 64) u128 128),(R u91 Z1426 91)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1543,Z3376,(R (R Z7055 u21 21) u85 85)⟩,⟨Z300,(R u101 Z1940 101),Z3784,(R (R Z7762 u64 64) u128 128)⟩,⟨(R u16 Z685 16),Z2329,(R Z4737 u8 8),(R u16 Z685 16)⟩,⟨(R u24 Z1107 24),(R u57 Z2917 57),Z5401,(R u24 Z1107 24)⟩⟩,⟨⟨(R u65 Z63 65),Z1606,Z3449,(R (R (R (R Z7226 u21 21) u64 64) u85 85) u128 128)⟩,⟨(R u1 Z424 1),(R u121 Z2093 121),Z3854,(R u1 Z424 1)⟩,⟨Z724,Z2380,(R Z4799 u8 8),Z724⟩,⟨(R u24 Z1212 24),(R u121 Z2976 121),(R Z5771 u100 100),(R u24 Z1212 24)⟩⟩,⟨⟨(R u65 Z115 65),Z1712,Z3574,(R (R Z7361 u64 64) u128 128)⟩,⟨Z511,Z2168,(R Z3992 u8 8),Z511⟩,⟨(R u16 Z783 16),(R u104 Z2463 104),Z4960,(R u16 Z783 16)⟩,⟨(R u91 Z1388 91),(R u121 Z3136 121),(R (R Z6807 u21 21) u85 85),(R u91 Z1388 91)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u37 Z1882 37),Z3666,(R (R Z7560 u64 64) u128 128)⟩,⟨Z660,(R u108 (R Z2274 u100 100) 108),Z4328,Z660⟩,⟨Z931,(R (R Z2618 u52 52) u59 59),Z5142,Z931⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z3206 u118 118) u128 128),Z6906,(R (R Z1494 u85 85) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1506,(R (R (R Z3258 u119 119) u123 123) u128 128),(R (R Z6958 u64 64) u128 128)⟩,⟨(R u101 (R u65 Z238 65) 101),(R u101 Z1894 101),Z3742,(R (R Z7599 u21 21) u85 85)⟩,⟨Z671,(R u37 Z2285 37),(R Z4516 u100 100),Z671⟩,⟨(R u91 Z967 91),(R u120 (R u116 Z2684 116) 120),Z5315,(R u91 Z967 91)⟩⟩,⟨⟨(R u1 Z36 1),(R u27 Z1560 27),Z3385,(R (R (R (R Z7106 u21 21) u64 64) u85 85) u128 128)⟩,⟨Z348,(R u55 (R u37 Z1974 37) 55),Z3813,Z348⟩,⟨Z703,Z2341,(R Z4759 u8 8),Z703⟩,⟨(R u54 Z1114 54),(R u121 Z2939 121),(R Z5465 u100 100),(R u54 Z1114 54)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1657 u80 80) u88 88) u128 128),Z3495,(R (R Z7264 u64 64) u128 128)⟩,⟨Z480,Z2122,Z3862,Z480⟩,⟨Z739,Z2392,(R (R Z4849 u8 8) u100 100),Z739⟩,⟨Z1307,(R u121 Z2982 121),Z6750,Z1307⟩⟩,⟨⟨Z141,(R Z1760 u100 100),Z3633,(R (R Z7490 u21 21) u85 85)⟩,⟨(R u91 Z557 91),(R u108 Z2203 108),(R Z4023 u8 8),(R u91 Z557 91)⟩,⟨(R u16 (R Z798 u8 8) 16),(R u121 Z2525 121),Z5079,(R u16 (R Z798 u8 8) 16)⟩,⟨(R u27 Z1401 27),(R u121 Z3149 121),Z6830,(R u27 Z1401 27)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1529,Z3352,(R (R (R (R Z6970 u21 21) u64 64) u85 85) u128 128)⟩,⟨(R (R Z271 u8 8) u38 38),(R u101 Z1901 101),Z3749,Z7688⟩,⟨(R u16 Z675 16),(R u37 Z2294 37),(R Z4564 u100 100),(R u16 Z675 16)⟩,⟨(R u24 Z995 24),(R (R (R Z2748 u85 85) u118 118) u119 119),Z5321,(R u24 Z995 24)⟩⟩,⟨⟨(R u1 Z40 1),(R u91 Z1584 91),Z3412,Z7182⟩,⟨Z380,(R u101 Z1995 101),Z3823,Z380⟩,⟨Z707,(R Z2351 u38 38),(R Z4770 u8 8),Z707⟩,⟨(R (R (R Z1145 u85 85) u88 88) u118 118),(R u57 Z2947 57),Z5536,(R (R (R Z1145 u85 85) u88 88) u118 118)⟩⟩,⟨⟨Z87,(R u37 (R u1 Z1672 1) 37),Z3546,Z7314⟩,⟨Z498,(R u108 Z2144 108),Z3875,Z498⟩,⟨Z766,Z2421,(R Z4887 u8 8),Z766⟩,⟨(R Z1356 u89 89),(R u116 (R u108 Z3092 108) 116),Z6759,(R Z1356 u89 89)⟩⟩,⟨⟨(R Z164 u8 8),(R Z1812 u100 100),Z3641,(R (R Z7496 u21 21) u85 85)⟩,⟨(R u16 Z576 16),(R u108 Z2253 108),(R Z4150 u100 100),(R u16 Z576 16)⟩,⟨Z883,(R u54 Z2560 54),Z5089,Z883⟩,⟨(R u91 Z1423 91),(R u54 Z3166 54),(R (R Z6847 u64 64) u128 128),(R u91 Z1423 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1538,Z3372,(R (R Z7026 u64 64) u128 128)⟩,⟨Z296,(R u104 (R u101 Z1935 101) 104),Z3763,Z7736⟩,⟨(R u16 Z682 16),(R u101 Z2311 101),Z4663,(R u16 Z682 16)⟩,⟨(R u116 Z1031 116),(R (R u54 (R Z2779 u38 38) 54) u56 56),Z5383,(R u116 Z1031 116)⟩⟩,⟨⟨(R u1 Z44 1),(R u91 Z1591 91),Z3441,(R (R Z7216 u21 21) u85 85)⟩,⟨(R (R Z400 u80 80) u88 88),(R u120 (R u104 Z2057 104) 120),Z3835,(R (R Z400 u80 80) u88 88)⟩,⟨Z717,Z2377,(R Z4781 u8 8),Z717⟩,⟨(R (R (R Z1197 u85 85) u88 88) u119 119),(R u57 Z2954 57),Z5566,(R (R (R Z1197 u85 85) u88 88) u119 119)⟩⟩,⟨⟨(R u1 Z99 1),(R u101 (R u65 Z1698 65) 101),Z3563,(R (R (R (R Z7331 u21 21) u64 64) u85 85) u128 128)⟩,⟨Z508,(R u108 Z2156 108),Z3883,Z508⟩,⟨(R Z774 u80 80),(R u16 Z2439 16),Z4955,(R Z774 u80 80)⟩,⟨(R u91 Z1380 91),(R u57 Z3111 57),(R (R Z6778 u64 64) u128 128),(R u91 Z1380 91)⟩⟩,⟨⟨(R Z191 u100 100),(R (R (R Z1839 u40 40) u44 44) u52 52),Z3652,(R (R Z7538 u64 64) u128 128)⟩,⟨(R Z612 u80 80),(R u108 Z2265 108),Z4199,(R Z612 u80 80)⟩,⟨Z909,(R Z2592 u118 118),Z5096,Z909⟩,⟨(R u91 Z1428 91),Z3194,(R (R Z6900 u64 64) u128 128),(R u91 Z1428 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1546,Z3378,(R (R Z7082 u21 21) u85 85)⟩,⟨(R Z322 u8 8),(R u55 (R u37 Z1970 37) 55),Z3787,(R (R Z7786 u64 64) u128 128)⟩,⟨(R u16 Z686 16),Z2330,(R Z4740 u8 8),(R u16 Z686 16)⟩,⟨(R u54 (R u24 Z1108 24) 54),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z5431,(R u54 (R u24 Z1108 24) 54)⟩⟩,⟨⟨(R u65 Z64 65),(R u24 (R u16 Z1614 16) 24),Z3469,Z7238⟩,⟨(R u65 Z437 65),(R u121 Z2100 121),Z3858,(R u65 Z437 65)⟩,⟨(R u16 Z726 16),Z2381,(R Z4802 u8 8),(R u16 Z726 16)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R u121 Z2977 121),Z6715,(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1734 u38 38),Z3577,(R (R Z7369 u64 64) u128 128)⟩,⟨(R u27 Z522 27),Z2170,(R Z4008 u8 8),(R u27 Z522 27)⟩,⟨(R u16 Z784 16),(R u108 (R u104 Z2466 104) 108),Z4965,(R u16 Z784 16)⟩,⟨(R u91 Z1390 91),(R u121 Z3137 121),(R (R Z6808 u21 21) u85 85),(R u91 Z1390 91)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R (R u37 Z1888 37) u38 38) u53 53),Z3668,(R (R Z7583 u21 21) u85 85)⟩,⟨Z665,(R u108 (R Z2275 u100 100) 108),(R Z4332 u100 100),Z665⟩,⟨Z934,(R u116 Z2623 116),Z5172,Z934⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z3208 u118 118) u128 128),Z6911,(R (R Z1495 u85 85) u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12103 ok12103)
