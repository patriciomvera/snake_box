import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s35787 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093889002893308969022) (lf 1153035864151949392) (lf 57349)) (node (lf 8486285992611741450374) (lf 7896107267041817853976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197630113) (lf 8855446067257749012544) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129454243881) (lf 1071933684510195720) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1225023081257467912) (lf 3260681) (lf 9445777888822361391136) (lf 1225023081257467912)) (node (lf 1062952877965025420) (lf 9298023790048298139676) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7583965263) (lf 135800423710728) (lf 7583965263) (lf 7583965263)) (node (lf 132507057823917) (lf 990900775847247880) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 101165808427158) (lf 3260747) (lf 990895278289256508) (lf 101165808427158)) (node (lf 93696104730989123072213014) (lf 7379562412976084877352) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853203) (lf 135800424710176) (lf 14832853203) (lf 14832853203)) (node (lf 132507191877809) (lf 9445471633052583362572) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 4362346527) (lf 3383707) (lf 4362346527) (lf 4362346527)) (node (lf 68723570810909) (lf 8855301941074556616748) (lf 68723570810909) (lf 68723570810909)) (node (lf 106390194929469984315408416) (lf 1044933531652653104) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 113643749955258445950943320) (lf 7674638249566820237332) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 872488965) (lf 70927023743041) (lf 7305649331493499338784) (lf 872488965)) (node (lf 101716705222821) (lf 9150548914451132366872) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630279) (lf 9150548940839411433544) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 103364428267528) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46732801187861) (lf 3277077) (lf 9445579732637779984420) (lf 46732801187861)) (node (lf 3288719401) (lf 9298275991627431346204) (lf 3288719401) (lf 3288719401)) (node (lf 14295916691) (lf 120952453488648) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090855) (lf 1044956066809085960) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 51129505521677) (lf 3244381) (lf 8707800060372300988486) (lf 51129505521677)) (node (lf 1515577) (lf 8265096200508301541416) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 140749502103680) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445818463007429755056) (lf 8781496932788888633356) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1008894837821505688) (lf 8855139800492854706200) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 103915996946589) (lf 8486511174787770613804) (lf 103915996946589) (lf 103915996946589)) (node (lf 15369789603) (lf 1112510066856788028) (lf 15369789603) (lf 15369789603)) (node (lf 8255135803) (lf 1153002877057957908) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1368199) (lf 141304359002305) (lf 7305757417884556427296) (lf 1368199)) (node (lf 4094042157) (lf 9372080980121890029592) (lf 4094042157) (lf 4094042157)) (node (lf 57730333745223) (lf 9298167937122211463254) (lf 57730333745223) (lf 57730333745223)) (node (lf 136905372803273) (lf 1044923081459761160) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 117110136348821) (lf 3260715) (lf 7674737344151785357360) (lf 117110136348821)) (node (lf 132504104607913) (lf 8412490009113151242280) (lf 132504104607913) (lf 132504104607913)) (node (lf 1761367) (lf 1112477078286237708) (lf 1761367) (lf 1761367)) (node (lf 62129856946281) (lf 8559955859918876213260) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88521223348365) (lf 3244397) (lf 8781641085360360095824) (lf 88521223348365)) (node (lf 9150449853405299277976) (lf 8855464068462118993960) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1135030266232520916) (lf 990890335050367008) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1728691) (lf 1044912086343942156) (lf 1728691) (lf 1728691))) (node (node (lf 88255274414891845003001860) (lf 8412471985918548705304) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341855) (lf 8412580084404233699374) (lf 8523341855) (lf 8523341855)) (node (lf 134706081112293) (lf 990906279244038224) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889492541) (lf 90170288963620) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 11678236806) (lf 9482770506747171569856) (lf 8117504229121800667168) (lf 11678236806)) (node (lf 59927477723173) (lf 6862963500321660567580) (lf 59927477723173) (lf 59927477723173)) (node (lf 876623) (lf 9298276031209849946212) (lf 876623) (lf 876623)) (node (lf 68727060930661) (lf 96762929217544) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14429642887) (lf 3277117) (lf 8781695110963702595632) (lf 14429642887)) (node (lf 33538661720085) (lf 7084360464600666636328) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882073) (lf 1112516660705427468) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926084153425) (lf 6936696424625011425292) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1302559) (lf 3391859) (lf 1302559) (lf 1302559)) (node (lf 35738222026781) (lf 6862999537914772619308) (lf 35738222026781) (lf 35738222026781)) (node (lf 139653010899102) (lf 98417297260580) (lf 139653010899102) (lf 139653010899102)) (node (lf 16980549861) (lf 936833394821169172) (lf 16980549861) (lf 16980549861))) (node (node (lf 8412490009117514285188) (lf 6641611576436974796824) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862469153) (lf 8265006138411358617658) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407277777095) (lf 1071986465699643500) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224653501) (lf 936852086921494588) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 286727) (lf 17249067199) (lf 130852219371608) (lf 286727)) (node (lf 57727112241189) (lf 8855337958876459368472) (lf 57727112241189) (lf 57727112241189)) (node (lf 9445602264933595480224) (lf 9298185939426093072448) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66528037642341) (lf 738671705165299720) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10109185075051545919507) (lf 3195149) (lf 7674638258362913259556) (lf 10109185075051545919507)) (node (lf 7449485359) (lf 8486457122796149047324) (lf 7449485359) (lf 7449485359)) (node (lf 131956429430984) (lf 103358119960584) (lf 131956429430984) (lf 131956429430984)) (node (lf 1080994218402152620) (lf 1153030364848504840) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 120407194837147) (lf 3211601) (lf 8560280145480326545468) (lf 120407194837147)) (node (lf 1515671) (lf 8412580081105698816040) (lf 1515671) (lf 1515671)) (node (lf 2056411) (lf 103366106759228) (lf 2056411) (lf 2056411)) (node (lf 141303419347153) (lf 792710506137124876) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 6509830169) (lf 3342721) (lf 6509830169) (lf 6509830169)) (node (lf 95509714830349899516968988) (lf 8412616112101741101100) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 17248821457) (lf 1071955129416925232) (lf 17248821457) (lf 17248821457)) (node (lf 141303956283625) (lf 8707655917696434176020) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 2483134469) (lf 70926889590849) (lf 8560027928508030550048) (lf 2483134469)) (node (lf 828759099802173604) (lf 9150593950447406153752) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 98531217821735768226848834) (lf 9150611991234194735176) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835916005) (lf 120956614574088) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 83418980840616371454885892) (lf 3277089) (lf 8560226089090658467876) (lf 83418980840616371454885892)) (node (lf 4362477609) (lf 6862945487022662680606) (lf 4362477609) (lf 4362477609)) (node (lf 51133264076883) (lf 127555362160648) (lf 51133264076883) (lf 51133264076883)) (node (lf 132507192058031) (lf 1062977062656868360) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 51131384569877) (lf 3318163) (lf 8707854103567829532742) (lf 51131384569877)) (node (lf 8120639529) (lf 9298113868637915480104) (lf 8120639529) (lf 8120639529)) (node (lf 105181121531399715726917660) (lf 846764694902824992) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2007267) (lf 8117459182130410602508) (lf 2007267) (lf 2007267))) (node (node (lf 1335331) (lf 6198817661073102192664) (lf 1335331) (lf 1335331)) (node (lf 7084401006900703232156) (lf 8486529189186280128556) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1053968771944571042) (lf 936857586157355078) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 16980598971) (lf 891800697484918816) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4899282953) (lf 141304358904033) (lf 8560136014899087638560) (lf 4899282953)) (node (lf 3020201997) (lf 6862945485923151052828) (lf 3020201997) (lf 3020201997)) (node (lf 48933703852041) (lf 9298185957018279116896) (lf 48933703852041) (lf 48933703852041)) (node (lf 9150634525732254580904) (lf 792723697592205320) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7822230218758660702340) (lf 3457327) (lf 8117504237917893689392) (lf 7822230218758660702340)) (node (lf 1080969475564880040) (lf 9297933724652820332584) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430134471) (lf 846775145632071692) (lf 14430134471) (lf 14430134471)) (node (lf 70926084202601) (lf 792718206208180236) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 121506840682637) (lf 3162479) (lf 8781713142954398154832) (lf 121506840682637)) (node (lf 11585104751533025091634) (lf 8855473075661373751336) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15101288663) (lf 1062947929088426016) (lf 15101288663) (lf 15101288663)) (node (lf 8121131109) (lf 8560280119092047478796) (lf 8121131109) (lf 8121131109))) (node (node (lf 125905424130211) (lf 9297915701458217795608) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114341567) (lf 9371972905825460846638) (lf 17114341567) (lf 17114341567)) (node (lf 15638241445) (lf 1071971072536854608) (lf 15638241445) (lf 15638241445)) (node (lf 68726792364093) (lf 1071946881603321892) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11678236806) (lf 3162371) (lf 9445669802431304302624) (lf 11678236806)) (node (lf 97318390243469) (lf 9297933718055750565916) (lf 97318390243469) (lf 97318390243469)) (node (lf 1917146) (lf 9372063014101892137072) (lf 1917146) (lf 1917146)) (node (lf 110016824881924623630630956) (lf 1071953475719790600) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 48930482233365) (lf 3375425) (lf 7674737350748855124028) (lf 48930482233365)) (node (lf 103916265447573) (lf 8855247895680004816936) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426865689) (lf 1153019920293822476) (lf 66526426865689) (lf 66526426865689)) (node (lf 111225898279995991998988336) (lf 8117288045344570212364) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10805829783) (lf 3375481) (lf 10805829783) (lf 10805829783)) (node (lf 68723570860085) (lf 9150395803058917769260) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555800657) (lf 1062947929356861476) (lf 53332555800657) (lf 53332555800657)) (node (lf 16443547829) (lf 1071941383642529812) (lf 16443547829) (lf 16443547829))) (node (node (lf 3154452519) (lf 8412526029114077249560) (lf 3154452519) (lf 3154452519)) (node (lf 106115691323553) (lf 9298185936127558189114) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394310) (lf 666609712007053320) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 139104127525053) (lf 1062952876488097852) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1106053) (lf 2105473) (lf 1153042461221716060) (lf 1106053)) (node (lf 31338833158153) (lf 8486457120597125791768) (lf 31338833158153) (lf 31338833158153)) (node (lf 15369674953) (lf 9150666030031676768320) (lf 15369674953) (lf 15369674953)) (node (lf 66527500738601) (lf 936830091722391560) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403111059) (lf 3326221) (lf 8707655926492527198244) (lf 10403111059)) (node (lf 11879702695) (lf 9150593952646429409308) (lf 11879702695) (lf 11879702695)) (node (lf 131956429430984) (lf 108863664209928) (lf 131956429430984) (lf 131956429430984)) (node (lf 1957999) (lf 1062963868517138440) (lf 1957999) (lf 1957999))) (node (node (lf 981886983952629915) (lf 3359063) (lf 8707908141265799938108) (lf 981886983952629915)) (node (lf 1466519) (lf 9298023796645367906344) (lf 1466519) (lf 1466519)) (node (lf 1810525) (lf 114361223037008) (lf 1810525) (lf 1810525)) (node (lf 141303419314353) (lf 8781442889593360089100) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 123705863954589) (lf 6641530511643681980440) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100906021037) (lf 9298059827641410191404) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890896033) (lf 891816092325429308) (lf 123709890896033) (lf 123709890896033)) (node (lf 1153058410315284664) (lf 846758099712180244) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1155205) (lf 70926621089889) (lf 7305703374689027883040) (lf 1155205)) (node (lf 1044936280432255142) (lf 9150611964845915668504) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 118210990497927) (lf 9150666034429723279432) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404841) (lf 140747824168968) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 117108257235091) (lf 3260709) (lf 8781695104366632828964) (lf 117108257235091)) (node (lf 97318524526761) (lf 6420241649148895789096) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832804051) (lf 135805658841096) (lf 14832804051) (lf 14832804051)) (node (lf 140203773485231) (lf 1153051255569743880) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 103914654638235) (lf 3539297) (lf 8781713137456840015942) (lf 103914654638235)) (node (lf 12416622745) (lf 9150548923247225389096) (lf 12416622745) (lf 12416622745)) (node (lf 123709890977949) (lf 891811143248035872) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023651) (lf 9445624755439914237964) (lf 2023651) (lf 2023651))) (node (node (lf 15235063971) (lf 6420223625954293252120) (lf 15235063971) (lf 15235063971)) (node (lf 9298010295745849426076) (lf 8855473077860397006892) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 64328745918501) (lf 1112510067527876678) (lf 64328745918501) (lf 64328745918501)) (node (lf 16846250171) (lf 1044923084815794208) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9887797121271134789636) (lf 141304224686305) (lf 7674737335355692335136) (lf 9887797121271134789636)) (node (lf 7315234829) (lf 8264898035527627112476) (lf 7315234829) (lf 7315234829)) (node (lf 15638012103) (lf 9298240000213807661152) (lf 15638012103) (lf 15638012103)) (node (lf 909419) (lf 90165859352584) (lf 909419) (lf 909419))) (node (node (lf 5838725143) (lf 3408183) (lf 9445669811227397324848) (lf 5838725143)) (node (lf 417827) (lf 8264925063722461151272) (lf 417827) (lf 417827)) (node (lf 48934106603593) (lf 936847138179645452) (lf 48934106603593) (lf 48934106603593)) (node (lf 70926084202545) (lf 84671791300620) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 121508719730837) (lf 3309935) (lf 9445777921807710224476) (lf 121508719730837)) (node (lf 855787295844221082) (lf 9150666016837537234984) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101255839) (lf 1153019921635999776) (lf 15101255839) (lf 15101255839)) (node (lf 8389566549) (lf 8781695091172493295628) (lf 8389566549) (lf 8389566549))) (node (node (lf 95119098552453) (lf 7379472332187444281368) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 8265006135112823734324) (lf 12819226783) (lf 12819226783)) (node (lf 9003074085041039229092) (lf 129754385449048) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304224768237) (lf 936845489851727920) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 3288604685) (lf 3293443) (lf 1071944679627096096) (lf 3288604685)) (node (lf 130304007577741) (lf 9297969746852769595420) (lf 130304007577741) (lf 130304007577741)) (node (lf 7315628109) (lf 98415686025224) (lf 7315628109) (lf 7315628109)) (node (lf 110016824881924623227781164) (lf 103359999082504) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 48932092846089) (lf 3162439) (lf 8781541995173441486908) (lf 48932092846089)) (node (lf 103915996881045) (lf 7084387486198430908456) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426767385) (lf 806241100255068180) (lf 66526426767385) (lf 66526426767385)) (node (lf 141303419363565) (lf 9445453618654073847820) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671579287) (lf 3473785) (lf 10671579287) (lf 10671579287)) (node (lf 35738221977645) (lf 7379535393577343860780) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332555735073) (lf 891811144321777712) (lf 53332555735073) (lf 53332555735073)) (node (lf 974951) (lf 7674566191972782178324) (lf 974951) (lf 974951))) (node (node (lf 11745435815) (lf 8264979098121896673304) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171361) (lf 9372080998813587701818) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870067985174806694) (lf 792710503452475400) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9445872513899808129212) (lf 108861986635846) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1335431) (lf 70927023841345) (lf 1071986464021921900) (lf 1335431)) (node (lf 89464347826477860678582280) (lf 9371900836136794882072) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14228717700) (lf 9372062987713613070400) (lf 14228717700) (lf 14228717700)) (node (lf 62129453998121) (lf 1071938082556772360) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1220629) (lf 3522835) (lf 846766895805202468) (lf 1220629)) (node (lf 16040583343) (lf 9150620974244193681436) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 114357195898888) (lf 5839151123) (lf 5839151123)) (node (lf 69826438291503) (lf 127550328864776) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 18143888187405) (lf 3490139) (lf 9445804925813288452156) (lf 18143888187405)) (node (lf 1368215) (lf 8855337967672552390696) (lf 1368215) (lf 1368215)) (node (lf 68725718605853) (lf 120958292803676) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445818464107210014896) (lf 846753701665669132) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 123705863938201) (lf 7895909108658213191704) (lf 123705863938201) (lf 123705863938201)) (node (lf 139101174472885) (lf 8486457131592242069548) (lf 139101174472885) (lf 139101174472885)) (node (lf 1859683) (lf 1112503469786923068) (lf 1859683) (lf 1859683)) (node (lf 8523849851) (lf 8560226080294565445652) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1105927) (lf 116061638510497148122693696) (lf 8560081971703559094304) (lf 1105927)) (node (lf 1342130966965370924) (lf 9150666008041444212760) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1646665) (lf 8486511196778003169364) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 891800691847462920) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 86321931657349) (lf 3457321) (lf 846773492874969136) (lf 86321931657349)) (node (lf 132504104607919) (lf 7379472340983537303592) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832803989) (lf 135800021942284) (lf 14832803989) (lf 14832803989)) (node (lf 1144046262788374702) (lf 6493920523659648335884) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 121506572230805) (lf 3228009) (lf 1062963868517204048) (lf 121506572230805)) (node (lf 16711688377) (lf 9150593959243499175976) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218709) (lf 936836691409895456) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056403) (lf 8707800028486463782924) (lf 2056403) (lf 2056403))) (node (node (lf 55528894308389) (lf 7379454317788934766616) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341807) (lf 9150666019036560490540) (lf 4228341807) (lf 4228341807)) (node (lf 128108474425509) (lf 1071965574978715718) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889607277) (lf 792723704705843236) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 11543879812) (lf 141303956119745) (lf 8707755003485306273824) (lf 11543879812)) (node (lf 33538393350157) (lf 9150341751067296202780) (lf 33538393350157) (lf 33538393350157)) (node (lf 647245) (lf 8855473108646722584676) (lf 647245) (lf 647245)) (node (lf 16040943843) (lf 1153011673150554120) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429659287) (lf 3391803) (lf 8707854091473201627184) (lf 14429659287)) (node (lf 1466531) (lf 9150368779262130241576) (lf 1466531) (lf 1466531)) (node (lf 66526963769431) (lf 135799081992204) (lf 66526963769431) (lf 66526963769431)) (node (lf 62129722695729) (lf 1071941383105658892) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 8117414157133615939732) (lf 3441009) (lf 9445804950002544263272) (lf 8117414157133615939732)) (node (lf 1126004372998078618) (lf 9372062974519473537064) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17114554527) (lf 846775147242684452) (lf 17114554527) (lf 17114554527)) (node (lf 16980582645) (lf 9445804899425009385484) (lf 16980582645) (lf 16980582645))) (node (node (lf 99517413499013) (lf 8855211858086892765208) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738221944865) (lf 8855473082258443518004) (lf 35738221944865) (lf 35738221944865)) (node (lf 61029808136231) (lf 1062977067421630568) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304224719085) (lf 1062946279418331184) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 5436088329) (lf 3383707) (lf 8781641058972081029152) (lf 5436088329)) (node (lf 130304812884109) (lf 7896071240443822080028) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449747535) (lf 12013748232) (lf 7449747535) (lf 7449747535)) (node (lf 139104127639781) (lf 1071960072789655560) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 828750302635278484) (lf 3342663) (lf 8560226102284798001212) (lf 828750302635278484)) (node (lf 9002857885867424759972) (lf 8855274917277769089064) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869907) (lf 1071955127537877012) (lf 6241869907) (lf 6241869907)) (node (lf 132507192074449) (lf 8117306059743079727116) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302679) (lf 3375485) (lf 1302679) (lf 1302679)) (node (lf 68723839311917) (lf 7896071249239915102252) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010280481) (lf 98418102566960) (lf 70925010280481) (lf 70925010280481)) (node (lf 2023655) (lf 6493992585651732906004) (lf 2023655) (lf 2023655))) (node (node (lf 15503515811) (lf 8265006119719660945432) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728417) (lf 8855392024062220468288) (lf 141300197728417) (lf 141300197728417)) (node (lf 57731273498697) (lf 76971719622664) (lf 57731273498697) (lf 57731273498697)) (node (lf 70927023825007) (lf 990906277566316624) (lf 70927023825007) (lf 70927023825007)))))) (node (node (node (node (node (lf 155653) (lf 17249067259) (lf 120956614574168) (lf 155653)) (node (lf 1384489) (lf 8265042148516679974936) (lf 1384489) (lf 1384489)) (node (lf 7121298999747529801888) (lf 9150593972437638709312) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500755017) (lf 1152998479010824200) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1204243) (lf 3293449) (lf 8781713116566119088160) (lf 1204243)) (node (lf 1062952877763625100) (lf 8412616103305648078876) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7583965261) (lf 98417296834568) (lf 7583965261) (lf 7583965261)) (node (lf 139104396091565) (lf 1044943972181000200) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 101165808427156) (lf 3293515) (lf 1044938474623008828) (lf 101165808427156)) (node (lf 1515699) (lf 7822284270745919422504) (lf 1515699) (lf 1515699)) (node (lf 16846135515) (lf 98417297801252) (lf 16846135515) (lf 16846135515)) (node (lf 141303419347177) (lf 6936768482219049484300) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6509830175) (lf 3473791) (lf 6509830175) (lf 6509830175)) (node (lf 68723570745373) (lf 9150449846254446313516) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101305041) (lf 1112516663121346608) (lf 15101305041) (lf 15101305041)) (node (lf 113643749955258445950943288) (lf 792714904183635988) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1409359877) (lf 70927023611969) (lf 7674584212968361459744) (lf 1409359877)) (node (lf 128104984289445) (lf 8412724187497681911832) (lf 128104984289445) (lf 128104984289445)) (node (lf 47834058006599) (lf 9150593976835685220424) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751488355205487591464) (lf 108861986488328) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 83417800140907063963435012) (lf 3293461) (lf 7674737337554715590692) (lf 83417800140907063963435012)) (node (lf 4362477615) (lf 9372062967922403770396) (lf 4362477615) (lf 4362477615)) (node (lf 14430134419) (lf 120958292295688) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735787) (lf 1062970465587003400) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 51131384602653) (lf 3277149) (lf 8781587036667273412678) (lf 51131384602653)) (node (lf 4362543157) (lf 8486457129393218813992) (lf 4362543157) (lf 4362543157)) (node (lf 105181121531399715726983244) (lf 806234503990509600) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 111830139851395718072385586) (lf 9445579719443640451084) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1008911880453079196) (lf 9150287705672744402968) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139100905971885) (lf 8855446056262632734764) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772475619) (lf 1044938479656304700) (lf 15772475619) (lf 15772475619)) (node (lf 17114833147) (lf 738678310154043424) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1630343) (lf 141304358969585) (lf 7674692299359418548256) (lf 1630343)) (node (lf 3288702989) (lf 7084261378811794538524) (lf 3288702989) (lf 3288702989)) (node (lf 48933166964745) (lf 8855473100950141190230) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789159081) (lf 1062937480237678600) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 6641530511650192507012) (lf 3309867) (lf 8117459201921619902512) (lf 6641530511650192507012)) (node (lf 864788446912544936) (lf 8486276985408123666472) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 48934106587207) (lf 806234502648332300) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926084202605) (lf 8781316788803793485836) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 103914654638229) (lf 3260781) (lf 9445723872015111913552) (lf 103914654638229)) (node (lf 1531963) (lf 9150611973642008690728) (lf 1531963) (lf 1531963)) (node (lf 1008927827197329564) (lf 1112510064977739808) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9224480056518695862450) (lf 1062926485121859596) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88255274414894044026257412) (lf 8486258962213521129496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575611) (lf 9298023799943902789678) (lf 12953575611) (lf 12953575611)) (node (lf 15906709733) (lf 1044949474772582480) (lf 15906709733) (lf 15906709733)) (node (lf 70926889361469) (lf 990882088310505508) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1294470) (lf 9482770506746634698944) (lf 8560226086891635212320) (lf 1294470)) (node (lf 59926403915789) (lf 7084324429206577840156) (lf 59926403915789) (lf 59926403915789)) (node (lf 876635) (lf 9150666050922397696102) (lf 876635) (lf 876635)) (node (lf 68727060930637) (lf 990888681219162120) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1253401) (lf 3309885) (lf 9445777897618454413360) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 7379508369780556333096) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332425) (lf 1062947927746248716) (lf 53332287332425) (lf 53332287332425)) (node (lf 70926084153393) (lf 7305631306099873546252) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 88521357615255) (lf 3506547) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311931) (lf 7084360466799689891884) (lf 68723839311931) (lf 68723839311931)) (node (lf 139653010866334) (lf 990890335318802468) (lf 139653010866334) (lf 139653010866334)) (node (lf 16980549845) (lf 84672328171540) (lf 16980549845) (lf 16980549845))) (node (node (lf 8412526037914533249156) (lf 7822203197156533583896) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241712) (lf 9298023806540972556346) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407277777063) (lf 1112519965682810988) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224522429) (lf 103364428496956) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 286739) (lf 17114816751) (lf 1044956070164627548) (lf 286739)) (node (lf 31339370061861) (lf 9150485864056349065240) (lf 31339370061861) (lf 31339370061861)) (node (lf 9445602264933327044768) (lf 8855473088855513284672) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 62129454227529) (lf 792714901499052040) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10134659219) (lf 3244301) (lf 792723700276658212) (lf 10134659219)) (node (lf 7449468967) (lf 8855392004271011168284) (lf 7449468967) (lf 7449468967)) (node (lf 15034097864) (lf 103366105989128) (lf 15034097864) (lf 15034097864)) (node (lf 1135039063399415980) (lf 114355115524104) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 102814874558611) (lf 3244369) (lf 8707854098070271393852) (lf 102814874558611)) (node (lf 2023609) (lf 8486367057400671240232) (lf 2023609) (lf 2023609)) (node (lf 1794203) (lf 135802303758396) (lf 1794203) (lf 1794203)) (node (lf 141303419347121) (lf 8117360102938608271372) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6510092321) (lf 1134999473396146216) (lf 6510092321) (lf 6510092321)) (node (lf 106115557187741) (lf 8486403088396713525292) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101206689) (lf 1112519961656279088) (lf 15101206689) (lf 15101206689)) (node (lf 141303956185273) (lf 9445525680646158417940) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 2483200005) (lf 70926889525345) (lf 8707601881097975398432) (lf 2483200005)) (node (lf 8560118009301034123428) (lf 9298167903037351002136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98530627489893313900199942) (lf 8855473093253559795784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608659657) (lf 127553684439048) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 83418980840616371656237060) (lf 3178789) (lf 1044925280483475492) (lf 83418980840616371656237060)) (node (lf 7583703081) (lf 9297996769550045495326) (lf 7583703081) (lf 7583703081)) (node (lf 64327672078421) (lf 135805256138760) (lf 64327672078421) (lf 64327672078421)) (node (lf 140203907735727) (lf 1071984262045827080) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 51131384569869) (lf 3375457) (lf 8781641079862801956934) (lf 51131384569869)) (node (lf 8120639513) (lf 8265105207707556298792) (lf 8120639513) (lf 8120639513)) (node (lf 105181121517887267174711324) (lf 846775146974248992) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2007251) (lf 8560181039900245147660) (lf 2007251) (lf 2007251))) (node (node (lf 303139) (lf 6346391613663047041048) (lf 303139) (lf 303139)) (node (lf 9298023808194401697964) (lf 9150611975841031946284) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1876069) (lf 1112503470458011718) (lf 1876069) (lf 1876069)) (node (lf 17114816747) (lf 936836693758705696) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 79791760605869319544422404) (lf 141304358904001) (lf 8707709967489032486944) (lf 79791760605869319544422404)) (node (lf 7315234853) (lf 7084306414808068325404) (lf 7315234853) (lf 7315234853)) (node (lf 57729796874249) (lf 9150621011627589025888) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 846766893925957640) (lf 1925227) (lf 1925227))) (node (node (lf 7822230220957683957892) (lf 3178801) (lf 8560226095687728234544) (lf 7822230220957683957892)) (node (lf 1080969475564863656) (lf 9371720700947792756776) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14430134423) (lf 891811141905858572) (lf 14430134423) (lf 14430134423)) (node (lf 62129856913489) (lf 846761401736724492) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 121508719763613) (lf 3211631) (lf 9445795929609149972560) (lf 121508719763613)) (node (lf 105016045559963) (lf 9150620980841263448104) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114603739) (lf 1112518861070893088) (lf 17114603739) (lf 17114603739)) (node (lf 8121131093) (lf 8781641047976964751372) (lf 8121131093) (lf 8121131093))) (node (node (lf 99517413499043) (lf 9371702677753190219800) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325103) (lf 7084387492795500675124) (lf 12819325103) (lf 12819325103)) (node (lf 16443613413) (lf 1112519963803762768) (lf 16443613413) (lf 16443613413)) (node (lf 114852675792889672658419804) (lf 1153011674896138276) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2214699017) (lf 3195139) (lf 990879885126467616) (lf 2214699017)) (node (lf 130304007577765) (lf 6862999529118679597084) (lf 130304007577765) (lf 130304007577765)) (node (lf 6241787981) (lf 9372081028500401651824) (lf 6241787981) (lf 6241787981)) (node (lf 110016382146554406048989228) (lf 1153018270220419080) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 48929945329673) (lf 3408193) (lf 891816086218522684) (lf 48929945329673)) (node (lf 101716973625493) (lf 9150395800859894513704) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769417) (lf 1153057303689166860) (lf 66526963769417) (lf 66526963769417)) (node (lf 111225898279995991730552880) (lf 8560009903114404757516) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12819112095) (lf 3408249) (lf 12819112095) (lf 12819112095)) (node (lf 33539064438813) (lf 9297969755648862617644) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010313305) (lf 1071955128611618852) (lf 70925010313305) (lf 70925010313305)) (node (lf 16443416757) (lf 6493974571253223391252) (lf 16443416757) (lf 16443416757))) (node (node (lf 6912548903) (lf 8486313005409049673752) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744817) (lf 9298194943326812946490) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266394278) (lf 84671790678024) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9445872513900345131228) (lf 1071960075742855228) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1204357) (lf 70927023841401) (lf 1062977065743908968) (lf 1204357)) (node (lf 57728185999397) (lf 8855392002071987912728) (lf 57728185999397) (lf 57728185999397)) (node (lf 14295834757) (lf 9298239982621621616704) (lf 14295834757) (lf 14295834757)) (node (lf 57731139051561) (lf 990873288056143880) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14161207443) (lf 3440913) (lf 9445525689442251440164) (lf 14161207443)) (node (lf 12819243183) (lf 8855464061865049227292) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 135802974158856) (lf 1728595) (lf 1728595)) (node (lf 69826572574823) (lf 1071971067906097160) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 981886983818403986) (lf 3211609) (lf 9445777904215524180028) (lf 981886983818403986)) (node (lf 1564839) (lf 9371810772940340330536) (lf 1564839) (lf 1564839)) (node (lf 68725987057755) (lf 114359545028688) (lf 68725987057755) (lf 68725987057755)) (node (lf 132506789224625) (lf 9445525676248111906828) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 123705863954585) (lf 7084252369413516525592) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100906021021) (lf 9371846803936382615596) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345474209) (lf 936852081955274803) (lf 141302345474209) (lf 141302345474209)) (node (lf 1121531563521933496) (lf 7674737328758622568468) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11074183301) (lf 70926621089857) (lf 7674638256163890004000) (lf 11074183301)) (node (lf 1044936280432255140) (lf 9298185917435860516888) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 117661167575174) (lf 9298276015816687157320) (lf 117661167575174) (lf 117661167575174)) (node (lf 136904835915977) (lf 738678302235164680) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 99516339626131) (lf 3309861) (lf 9445777891021384646692) (lf 99516339626131)) (node (lf 106114751783085) (lf 6641602578033813061672) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330785941) (lf 140749501890568) (lf 121510330785941) (lf 121510330785941)) (node (lf 140203773452463) (lf 1153052355081388040) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121506840682651) (lf 3375461) (lf 9445795924111591833670) (lf 121506840682651)) (node (lf 16711622837) (lf 8412724196293774934056) (lf 16711622837) (lf 16711622837)) (node (lf 139103053766869) (lf 1112497970349654048) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023635) (lf 936825694213242892) (lf 2023635) (lf 2023635))) (node (node (lf 15235080355) (lf 6641584554839210524696) (lf 15235080355) (lf 15235080355)) (node (lf 9298023808193998979228) (lf 9150620983040286703660) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13134604255219359170596) (lf 1044943977214443590) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 16846119099) (lf 1062937483325308960) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 95118293049477) (lf 141304224686273) (lf 891800693055733792) (lf 95118293049477)) (node (lf 33538393350181) (lf 8412471988117571960860) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035271) (lf 9298276029010826690656) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 990882084149297160) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893331) (lf 3424567) (lf 1044931877553242160) (lf 10268893331)) (node (lf 417811) (lf 8412499016312405999656) (lf 417811) (lf 417811)) (node (lf 66526426882133) (lf 936825696293617676) (lf 66526426882133) (lf 66526426882133)) (node (lf 62129856716849) (lf 990876589812842508) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 121508719730829) (lf 3342703) (lf 8781713149551467921500) (lf 121508719730829)) (node (lf 1126004373065261234) (lf 9298239969427482083368) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 17114603679) (lf 1153057305031344160) (lf 17114603679) (lf 17114603679)) (node (lf 8389566517) (lf 9445777877827245113356) (lf 8389566517) (lf 8389566517))) (node (node (lf 125905692598437) (lf 7822194189957278826520) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 9298023803242437673012) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 130853897093208) (lf 1892455) (lf 1892455)) (node (lf 141304224768189) (lf 96767358730288) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 5436088333) (lf 3318163) (lf 1153009474127724576) (lf 5436088333)) (node (lf 103915460010125) (lf 7084387479601361141788) (lf 103915460010125) (lf 103915460010125)) (node (lf 6241755149) (lf 76973799997448) (lf 6241755149) (lf 6241755149)) (node (lf 132507057873125) (lf 990895278289027080) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 84628054252200188107210772) (lf 3211591) (lf 9445624781828193304636) (lf 84628054252200188107210772)) (node (lf 134702859460773) (lf 7379535391378320605224) (lf 134702859460773) (lf 134702859460773)) (node (lf 103971162662587912732344344) (lf 891811142442729492) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 132507192107217) (lf 6493992581253686394892) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12819095707) (lf 3506553) (lf 12819095707) (lf 12819095707)) (node (lf 35738221977629) (lf 8264979109117012951084) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010313249) (lf 1112497971423395888) (lf 70925010313249) (lf 70925010313249)) (node (lf 974935) (lf 720657310145576980) (lf 974935) (lf 974935))) (node (node (lf 11342766215) (lf 8855274908481676066840) (lf 11342766215) (lf 11342766215)) (node (lf 141300197728441) (lf 8486403099391829803072) (lf 141300197728441) (lf 141300197728441)) (node (lf 1908841) (lf 846753699786227720) (lf 1908841) (lf 1908841)) (node (lf 9335178535360133824700) (lf 990900780008177734) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335443) (lf 70927023808625) (lf 1153051257314738284) (lf 1335443)) (node (lf 97318121824421) (lf 8265105198911463276568) (lf 97318121824421) (lf 97318121824421)) (node (lf 15302459524) (lf 9372081002112122585152) (lf 15302459524) (lf 15302459524)) (node (lf 66527500509225) (lf 87971265249288) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 29138736029715) (lf 3178773) (lf 8117414159328276348964) (lf 29138736029715)) (node (lf 1071961176731410598) (lf 9150666010240467468316) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6107586579) (lf 135803645329416) (lf 6107586579) (lf 6107586579)) (node (lf 110621361578709332567834702) (lf 129749620555784) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 33537319477269) (lf 3539291) (lf 936857580050448454) (lf 33537319477269)) (node (lf 2023591) (lf 9150485872852442087464) (lf 2023591) (lf 2023591)) (node (lf 68725987057749) (lf 120956614795356) (lf 68725987057749) (lf 68725987057749)) (node (lf 8892402629997261095088) (lf 8117414146134136815628) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 123708011454621) (lf 8264843990133075312664) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557073053) (lf 9150539918246993887276) (lf 106115557073053) (lf 106115557073053)) (node (lf 6913040483) (lf 103366106218556) (lf 6913040483) (lf 6913040483)) (node (lf 8389615707) (lf 8707800032884510294036) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4764803079) (lf 116061638501487749844697152) (lf 8707655924293503942688) (lf 4764803079)) (node (lf 1342130966965354530) (lf 9298239960631389061144) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 48933703852103) (lf 9150593983432754987092) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789388457) (lf 936836688792256520) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 117108525703317) (lf 3162411) (lf 8117414165925346115632) (lf 117108525703317)) (node (lf 106114751766697) (lf 7822194198753371848744) (lf 106114751766697) (lf 106114751766697)) (node (lf 134705007206549) (lf 720652909616037900) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144046262788341934) (lf 7305577262904345001996) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 103914386186381) (lf 3309929) (lf 1071971067906162768) (lf 103914386186381)) (node (lf 12416524441) (lf 9298167911833444024360) (lf 12416524441) (lf 12416524441)) (node (lf 123709890928797) (lf 1112503467907874848) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056371) (lf 8781587004781436207116) (lf 2056371) (lf 2056371))) (node (node (lf 55528894341157) (lf 7822176175558769311768) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341883) (lf 9298239971626505338924) (lf 8523341883) (lf 8523341883)) (node (lf 15906676963) (lf 1153030368271532102) (lf 15906676963) (lf 15906676963)) (node (lf 68727732019293) (lf 846766900234387492) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 11544002701) (lf 141303419248833) (lf 8781541979780278698016) (lf 11544002701)) (node (lf 59927477755949) (lf 9297915703657241051164) (lf 59927477755949) (lf 59927477755949)) (node (lf 745549) (lf 9150621013826612281444) (lf 745549) (lf 745549)) (node (lf 16846282987) (lf 846773490995822600) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546515) (lf 3522875) (lf 8781641067768174051376) (lf 10671546515)) (node (lf 1466515) (lf 9297942731852075089960) (lf 1466515) (lf 1466515)) (node (lf 53332287348761) (lf 990890333708189708) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926084186193) (lf 1153006176398475276) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 8117414157133615939724) (lf 3457393) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548349) (lf 9372080988917983051816) (lf 1548349) (lf 1548349)) (node (lf 17114521759) (lf 891811143516471332) (lf 17114521759) (lf 17114521759)) (node (lf 16712114405) (lf 720660612706992148) (lf 16712114405) (lf 16712114405))) (node (node (lf 125906229502117) (lf 9150359763266782461976) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862567473) (lf 9150666023434607001652) (lf 70922862567473) (lf 70922862567473)) (node (lf 108203214782563847118798886) (lf 1071984266676387944) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224719069) (lf 1071953478673088560) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 5436219401) (lf 3178761) (lf 9445723845626832846880) (lf 5436219401)) (node (lf 846773498580074636) (lf 8265006121918684200988) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731143) (lf 16577150984) (lf 7449731143) (lf 7449731143)) (node (lf 130307900350637) (lf 1153024867290284040) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 87971199107220) (lf 3162443) (lf 8707800054874742849596) (lf 87971199107220)) (node (lf 9002857885867424759956) (lf 9150422822457658785832) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8255152219) (lf 87971265404960) (lf 8255152219) (lf 8255152219)) (node (lf 132507192074417) (lf 8560027917512914272268) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1564831) (lf 3391869) (lf 1564831) (lf 1564831)) (node (lf 68723839311901) (lf 8265006130714777223212) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010214945) (lf 135801497911344) (lf 70925010214945) (lf 70925010214945)) (node (lf 2023639) (lf 7674584206371291693076) (lf 2023639) (lf 2023639))) (node (node (lf 11745419399) (lf 8855301930079440338968) (lf 11745419399) (lf 11745419399)) (node (lf 106115288670369) (lf 8855401031261475225664) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273498665) (lf 990868890009567240) (lf 57731273498665) (lf 57731273498665)) (node (lf 70927023726655) (lf 1044949473094860880) (lf 70927023726655) (lf 70927023726655)))))) (node (node (node (node (node (lf 286725) (lf 17249067247) (lf 127553684439128) (lf 286725)) (node (lf 26940786663461) (lf 8412616101106624823320) (lf 26940786663461) (lf 26940786663461)) (node (lf 9445602264933595545776) (lf 9298167925027583557696) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500754985) (lf 84672327614472) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1543675923) (lf 3326217) (lf 9445795903220870905888) (lf 1543675923)) (node (lf 8707709976289488437388) (lf 8486403079600620503068) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901350691461298487368) (lf 98418102239240) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 139104127590573) (lf 1062958370958917640) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 87421711769747) (lf 3342667) (lf 1062952873400926268) (lf 87421711769747)) (node (lf 1564857) (lf 7896071247040891846696) (lf 1564857) (lf 1564857)) (node (lf 14832853147) (lf 98418103107632) (lf 14832853147) (lf 14832853147)) (node (lf 132507057856721) (lf 7305703363693911605260) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6509830173) (lf 3211649) (lf 6509830173) (lf 6509830173)) (node (lf 95509714830349899919687724) (lf 9298023798844391161900) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 17248821469) (lf 1062947930162167856) (lf 17248821469) (lf 17248821469)) (node (lf 113643749955258445950812216) (lf 8117360107336654782484) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 2483101701) (lf 70926889590897) (lf 738678305724858400) (lf 2483101701)) (node (lf 128105521160357) (lf 8486511163792654336024) (lf 128105521160357) (lf 128105521160357)) (node (lf 56630687899719) (lf 8486529204579442917448) (lf 56630687899719) (lf 56630687899719)) (node (lf 108807751488355205353373736) (lf 114359544709128) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 83418980732527781374738436) (lf 3326229) (lf 8707755005684329529380) (lf 83418980732527781374738436)) (node (lf 7583703087) (lf 9372080982320913285148) (lf 7583703087) (lf 7583703087)) (node (lf 981902380739747986) (lf 120954265763848) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 132507192090799) (lf 1071977664975962120) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 33537050976269) (lf 3293533) (lf 9445669823322025230406) (lf 33537050976269)) (node (lf 8120639541) (lf 8855392010868080934952) (lf 8120639541) (lf 8120639541)) (node (lf 105180088500219139439820828) (lf 806241101060374560) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2023669) (lf 7674737324360576057356) (lf 2023669) (lf 2023669))) (node (node (lf 1008911880453079192) (lf 9297861658262689251352) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139100905971869) (lf 9150593961442522431532) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504007331) (lf 1071960077420576828) (lf 15504007331) (lf 15504007331)) (node (lf 16980599019) (lf 792721505682587680) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2751668233) (lf 141304358969569) (lf 846764696781946912) (lf 2751668233)) (node (lf 7315267629) (lf 6346436651858344083484) (lf 7315267629) (lf 7315267629)) (node (lf 57729259986953) (lf 8486529217773582450784) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835670185) (lf 1071944679626637320) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7822122132367603810436) (lf 3326251) (lf 9445624775231123537968) (lf 7822122132367603810436)) (node (lf 1080961229026328744) (lf 8855211866882985787432) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48934106488855) (lf 806241099718197260) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856946257) (lf 720660612170121228) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 121506840682645) (lf 3309933) (lf 8707908152260916215888) (lf 121506840682645)) (node (lf 4228358203) (lf 9298185926231953539112) (lf 4228358203) (lf 4228358203)) (node (lf 1135030266232520860) (lf 1044933530578911264) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2007157) (lf 1071933684510818316) (lf 2007157) (lf 2007157))) (node (node (lf 88255274414894044227608580) (lf 8855193843688383250456) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575599) (lf 8486529190285791756334) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132901) (lf 1062963873282097232) (lf 130307766132901) (lf 130307766132901)) (node (lf 68727329366109) (lf 1044925283839049764) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1425542) (lf 9482770504547611443392) (lf 8707800039481580060704) (lf 1425542)) (node (lf 59927477723149) (lf 8412490002516081475612) (lf 59927477723149) (lf 59927477723149)) (node (lf 12175328519692063703106) (lf 9298240003512342544486) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 68726792429645) (lf 1044931877552914440) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 48929945346057) (lf 3326269) (lf 9445795912016963928112) (lf 48929945346057)) (node (lf 93091568025198314593337364) (lf 8264952085320225423400) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769429) (lf 1071955127001006092) (lf 66526963769429) (lf 66526963769429)) (node (lf 62129454063665) (lf 7674566187574735667212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805829787) (lf 3539315) (lf 10805829787) (lf 10805829787)) (node (lf 33539064504365) (lf 7379508371979579588652) (lf 33539064504365) (lf 33539064504365)) (node (lf 139652608213150) (lf 1044933530847346724) (lf 139652608213150) (lf 139652608213150)) (node (lf 16980549813) (lf 990876590349713428) (lf 16980549813) (lf 16980549813))) (node (node (lf 8412526040113556504708) (lf 7379508360984463310872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268288241696) (lf 9298113878533520130106) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407143526599) (lf 1153051258992459884) (lf 131407143526599) (lf 131407143526599)) (node (lf 139104664527069) (lf 990895282450038844) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 548899) (lf 17114718399) (lf 1062970468674142300) (lf 548899)) (node (lf 26940786647049) (lf 7896161310237346398232) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602263833815416992) (lf 9150620994035402981440) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129454227497) (lf 846758097832804360) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403094675) (lf 3260685) (lf 8117360116132747804708) (lf 10403094675)) (node (lf 7449600047) (lf 9150539909450900865052) (lf 7449600047) (lf 7449600047)) (node (lf 16107839688) (lf 103362079457288) (lf 16107839688) (lf 16107839688)) (node (lf 1135037413930598572) (lf 990906273405468680) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 837756402579759250) (lf 3293521) (lf 8781641074365243818044) (lf 837756402579759250)) (node (lf 1564851) (lf 8855301938875533361192) (lf 1564851) (lf 1564851)) (node (lf 14698569883) (lf 108863664898118) (lf 14698569883) (lf 14698569883)) (node (lf 132507057660081) (lf 8560081960708442816524) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 87046201075363972919820312) (lf 6198808653873847435288) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 103916399665309) (lf 8855337969871575646252) (lf 103916399665309) (lf 103916399665309)) (node (lf 17248821409) (lf 1153019922709741616) (lf 17248821409) (lf 17248821409)) (node (lf 1153058410315284712) (lf 7305757411287486660628) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 10000375941) (lf 70926889525313) (lf 8781388857392947822624) (lf 10000375941)) (node (lf 1044931881915957412) (lf 8486529178191163850776) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 98531217785703672605851654) (lf 9150620998433449492552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659625) (lf 129752707727368) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 86321931657363) (lf 3195173) (lf 8560280132286187012132) (lf 86321931657363)) (node (lf 7583834161) (lf 9298023791147809767454) (lf 7583834161) (lf 7583834161)) (node (lf 51133264076821) (lf 129754385448968) (lf 51133264076821) (lf 51133264076821)) (node (lf 140203773485287) (lf 1153049056546455560) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 88521223397525) (lf 3440993) (lf 9445723866517553774662) (lf 88521223397525)) (node (lf 12953526453) (lf 8486466136592473571368) (lf 12953526453) (lf 12953526453)) (node (lf 105181121531399715324264476) (lf 846764698862321696) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2007219) (lf 8707754992490189996044) (lf 2007219) (lf 2007219))) (node (node (lf 811043) (lf 9297870665461944008728) (lf 811043) (lf 811043)) (node (lf 9298023808194401697948) (lf 9298185928430976794668) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 59930162520101) (lf 135802974306374) (lf 59930162520101) (lf 59930162520101)) (node (lf 17114816731) (lf 87971265708064) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1155085) (lf 141304224751857) (lf 8781496943784004911136) (lf 1155085)) (node (lf 4094009357) (lf 7379454319987958022172) (lf 4094009357) (lf 4094009357)) (node (lf 57730333745161) (lf 9298194964217533874272) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 891802890870751240) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230220957885309060) (lf 3211569) (lf 8707800048277673082928) (lf 7822230220957885309060)) (node (lf 434227) (lf 6641611585233067819048) (lf 434227) (lf 434227)) (node (lf 1108003719927611542) (lf 1112497969007476748) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 62129856913457) (lf 891797398010511372) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 103914386137229) (lf 3244399) (lf 9445804936808404729936) (lf 103914386137229)) (node (lf 138001528627387) (lf 9298194933431208296488) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101288607) (lf 1071955128343183392) (lf 15101288607) (lf 15101288607)) (node (lf 8121131061) (lf 9445723834631716569100) (lf 8121131061) (lf 8121131061))) (node (node (lf 125905692565667) (lf 6641602569237720039448) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325087) (lf 8264979113515059462196) (lf 12819325087) (lf 12819325087)) (node (lf 15906676901) (lf 1153035865829670992) (lf 15906676901) (lf 15906676901)) (node (lf 114852675792889672658419772) (lf 846773497304154160) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 3288440841) (lf 3227907) (lf 1044923081460219936) (lf 3288440841)) (node (lf 103915728511117) (lf 7084360458003596869660) (lf 103915728511117) (lf 103915728511117)) (node (lf 7315529805) (lf 9372081032898448162936) (lf 7315529805) (lf 7315529805)) (node (lf 110016824881924623630434348) (lf 891816085010481160) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 48932092846101) (lf 3440961) (lf 8117459208518689669180) (lf 48932092846101)) (node (lf 134702591025317) (lf 9297969753449839362088) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287234073) (lf 98416626663444) (lf 53332287234073) (lf 53332287234073)) (node (lf 111225898279994892218925104) (lf 8707583855704349605900) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1319071) (lf 3424633) (lf 1319071) (lf 1319071)) (node (lf 68723570860077) (lf 9371756731943835041836) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555800609) (lf 1153019921904435236) (lf 53332555800609) (lf 53332555800609)) (node (lf 991351) (lf 6936696429023057936404) (lf 991351) (lf 991351))) (node (node (lf 6912598055) (lf 8855247886883911794712) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744801) (lf 9298239979323086733370) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076843046387410583718) (lf 720652908340805640) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9445872513900345131196) (lf 1153024869035671612) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1335429) (lf 70927023841393) (lf 1071984264998666344) (lf 1335429)) (node (lf 57727112224777) (lf 9150539907251877609496) (lf 57727112224777) (lf 57727112224777)) (node (lf 15369576581) (lf 9372026958916594040896) (lf 15369576581) (lf 15369576581)) (node (lf 66528037642313) (lf 1044916484389896200) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161240211) (lf 3522833) (lf 7305757420083579682852) (lf 14161240211)) (node (lf 16040468655) (lf 9150611967044938924060) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 114354578415624) (lf 5839167571) (lf 5839167571)) (node (lf 62129856897071) (lf 1153035862406725640) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 981886983952621714) (lf 3227993) (lf 8781713131959281877052) (lf 981886983952621714)) (node (lf 1564823) (lf 8412616109902717845544) (lf 1564823) (lf 1564823)) (node (lf 53332555816989) (lf 135803645935696) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303419117745) (lf 7305757406889440149516) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 123708011454623) (lf 7379400274593406222360) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557138605) (lf 7896161321232462676012) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345375905) (lf 936852088599216188) (lf 141302345375905) (lf 141302345375905)) (node (lf 1153058410315186360) (lf 936830092259754004) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1220741) (lf 70926620958785) (lf 792721501253402656) (lf 1220741)) (node (lf 1342104577880981538) (lf 8855473066865280729112) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 126457260597382) (lf 8265105231896812109908) (lf 126457260597382) (lf 126457260597382)) (node (lf 128108608430249) (lf 792721498568917000) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117108525670547) (lf 3326245) (lf 7305757426680649449520) (lf 117108525670547)) (node (lf 132503030849709) (lf 6862963506918730334248) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916693) (lf 140754065293320) (lf 14295916693) (lf 14295916693)) (node (lf 1144046262788374758) (lf 693635715870916620) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 86322065875085) (lf 3359079) (lf 990906273405534288) (lf 86322065875085)) (node (lf 12953526441) (lf 8486511172588747358248) (lf 12953526441) (lf 12953526441)) (node (lf 121510733455517) (lf 936836688792412192) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023603) (lf 8117504218126684389388) (lf 2023603) (lf 2023603))) (node (node (lf 1017911383462019235) (lf 6862945483724127797272) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4362592315) (lf 9298194935630231552044) (lf 4362592315) (lf 4362592315)) (node (lf 130307766132963) (lf 1062958375723958342) (lf 130307766132963) (lf 130307766132963)) (node (lf 9372081034554964132026) (lf 1071944682580066336) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 94568470126724) (lf 141303956250849) (lf 8117459193125526880288) (lf 94568470126724)) (node (lf 26941055082509) (lf 8486258964412544385052) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638077641) (lf 9372063005305799114848) (lf 15638077641) (lf 15638077641)) (node (lf 15906726115) (lf 1044925280483049480) (lf 15906726115) (lf 15906726115))) (node (node (lf 10671562903) (lf 3522871) (lf 1153018270220746800) (lf 10671562903)) (node (lf 1482931) (lf 8486285992607378423848) (lf 1482931) (lf 1482931)) (node (lf 48934106603545) (lf 1112503466565697548) (lf 48934106603545) (lf 48934106603545)) (node (lf 70926084186217) (lf 1044919785341386764) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 6936696433977169445004) (lf 3375473) (lf 9445804943405474496604) (lf 6936696433977169445004)) (node (lf 9224227824150620029082) (lf 9372026945722454507560) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114554583) (lf 806241101328810020) (lf 17114554583) (lf 17114554583)) (node (lf 7852564565) (lf 8781713105571002810380) (lf 7852564565) (lf 7852564565))) (node (node (lf 125906229469349) (lf 7895981166252251250712) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 9298122882434240004148) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616135) (lf 1071977669606621276) (lf 61029942616135) (lf 61029942616135)) (node (lf 139105067180221) (lf 990888685380272176) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 5436219405) (lf 3326211) (lf 8560280130087163756576) (lf 5436219405)) (node (lf 130304812884133) (lf 9297996768450533867548) (lf 130304812884133) (lf 130304812884133)) (node (lf 7315496973) (lf 135799081369608) (lf 7315496973) (lf 7315496973)) (node (lf 139104396091627) (lf 1044938474622779400) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 88520954929301) (lf 3227975) (lf 936852082492309564) (lf 88520954929301)) (node (lf 134702859460757) (lf 8264979106917989695528) (lf 134702859460757) (lf 134702859460757)) (node (lf 103972048137830297449857048) (lf 936847138716516372) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 132507192107185) (lf 7305649320498383061004) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302683) (lf 3187075) (lf 1302683) (lf 1302683)) (node (lf 68723839311925) (lf 9297996777246626889772) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010280529) (lf 936847140595564592) (lf 70925010280529) (lf 70925010280529)) (node (lf 2040055) (lf 8707583860102396117012) (lf 2040055) (lf 2040055))) (node (node (lf 15503532199) (lf 9297996766251510611992) (lf 15503532199) (lf 15503532199)) (node (lf 106115557105825) (lf 9150485886046581620800) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129454243941) (lf 891789696731021320) (lf 62129454243941) (lf 62129454243941)) (node (lf 9445872510601273245884) (lf 1062958374046236742) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 89070240841860) (lf 70927023808609) (lf 6493992592248802672672) (lf 89070240841860)) (node (lf 128104447402149) (lf 8486466127796380549144) (lf 128104447402149) (lf 128104447402149)) (node (lf 125358554284164) (lf 8265105225299742343240) (lf 125358554284164) (lf 125358554284164)) (node (lf 108807751488355205487820872) (lf 90170288537608) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 29139004497941) (lf 3195157) (lf 8560136017098110894116) (lf 29139004497941)) (node (lf 1450033) (lf 9298239962830412316700) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 12013207560) (lf 14430150867) (lf 14430150867)) (node (lf 110620845065368920025317422) (lf 130849266401288) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 51129505521685) (lf 3178845) (lf 8117504250012521594950) (lf 51129505521685)) (node (lf 2023575) (lf 9298059825442386935848) (lf 2023575) (lf 2023575)) (node (lf 53332555767837) (lf 129754385825900) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445818464107209818288) (lf 8560136003903971360780) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 123708011454617) (lf 8412417942723020161048) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472877) (lf 9150548925446248644652) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504023779) (lf 135802303217724) (lf 15504023779) (lf 15504023779)) (node (lf 8389615675) (lf 9445669795834234535956) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4764917767) (lf 141304359002361) (lf 8781442900588476366880) (lf 4764917767)) (node (lf 1417261) (lf 9372026936926361485336) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 9298167936022699835476) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899593) (lf 87966836064264) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 99516071190661) (lf 3195179) (lf 8707709976285125509168) (lf 99516071190661)) (node (lf 132503030833321) (lf 7895981175048344272936) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443416725) (lf 806232303625043980) (lf 16443416725) (lf 16443416725)) (node (lf 1144045712696983726) (lf 7674512144379207122956) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 121506572230797) (lf 3178861) (lf 1153035862406791248) (lf 121506572230797)) (node (lf 16711622825) (lf 9371954888128416448552) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218653) (lf 98417028825120) (lf 139103322218653) (lf 139103322218653)) (node (lf 1859795) (lf 9445669791436188024844) (lf 1859795) (lf 1859795))) (node (node (lf 88253503491431971867082756) (lf 7895963151853741735960) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228243487) (lf 9298276000423524368428) (lf 4228243487) (lf 4228243487)) (node (lf 130307497681061) (lf 114361222496336) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889558125) (lf 891802896508174372) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 94568470126724) (lf 9482770506747171700960) (lf 9445624766435030515744) (lf 94568470126724)) (node (lf 59926672416781) (lf 9371702679952213475356) (lf 59926672416781) (lf 59926672416781)) (node (lf 876621) (lf 9150666049822886068324) (lf 876621) (lf 876621)) (node (lf 1126030764565946594) (lf 891809487940616200) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14429642899) (lf 3178813) (lf 9445723854422925869104) (lf 14429642899)) (node (lf 1482805) (lf 9371729708147047514152) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 1112510063635562508) (lf 66526426882121) (lf 66526426882121)) (node (lf 70926084186161) (lf 6051252709085342334988) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 8117414155484147122316) (lf 3482023) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738222026805) (lf 8264925065921484406828) (lf 35738222026805) (lf 35738222026805)) (node (lf 139653010899158) (lf 936847139790258212) (lf 139653010899158) (lf 139653010899158)) (node (lf 16712114389) (lf 792718206745051156) (lf 16712114389) (lf 16712114389))) (node (node (lf 6641602578041397330052) (lf 9297933715856727310360) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862567457) (lf 9298239976024551850036) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407277777123) (lf 1153049059969204328) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224719037) (lf 1153018271965904944) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 5436219425) (lf 3211529) (lf 8707908125872637149216) (lf 5436219425)) (node (lf 1062952877965025444) (lf 8486367050803601473564) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1712209) (lf 87964353036296) (lf 1712209) (lf 1712209)) (node (lf 139104127639725) (lf 936857579513495560) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 828750302635278484) (lf 3195211) (lf 8781587031169715273788) (lf 828750302635278484)) (node (lf 9002839869819446395028) (lf 9297996775047603634216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558312547454246994) (lf 98417029365792) (lf 1558312547454246994) (lf 1558312547454246994)) (node (lf 141303419363537) (lf 8707601870102859120652) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1318945) (lf 3416479) (lf 1318945) (lf 1318945)) (node (lf 33538661785629) (lf 8412580083304722071596) (lf 33538661785629) (lf 33538661785629)) (node (lf 12987084341976316444704) (lf 990890336124108848) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 2039929) (lf 8560027921910960783380) (lf 2039929) (lf 2039929))) (node (node (lf 15503581351) (lf 9150449835259330035736) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695665) (lf 9150548936441364922432) (lf 141300197695665) (lf 141300197695665)) (node (lf 66528037642343) (lf 1044912086343319560) (lf 66528037642343) (lf 66528037642343)) (node (lf 115457138711704186634747966) (lf 1062963871604375632) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))))) (node (node (node (node (node (lf 155655) (lf 141304358887615) (lf 129752707727448) (lf 155655)) (node (lf 22542605918217) (lf 8486403077401597247512) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445602264933595545760) (lf 9371954901322555981888) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731273269289) (lf 720657306387382280) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5570207763) (lf 3178765) (lf 9445804910420125663264) (lf 5570207763)) (node (lf 1433647) (lf 9150485866255372320796) (lf 1433647) (lf 1433647)) (node (lf 132506252353737) (lf 135801497583624) (lf 132506252353737) (lf 132506252353737)) (node (lf 1135039063399416036) (lf 1071965570347876360) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 102815008792731) (lf 3178833) (lf 1071960072789884988) (lf 102815008792731)) (node (lf 1515687) (lf 8265006128515753967656) (lf 1515687) (lf 1515687)) (node (lf 1794259) (lf 103364428267571) (lf 1794259) (lf 1794259)) (node (lf 132507057856689) (lf 7674638245168773726220) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 4362346521) (lf 3277185) (lf 4362346521) (lf 4362346521)) (node (lf 95509714830349899919622172) (lf 9371810775139363586092) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15101304993) (lf 1112518862144634928) (lf 15101304993) (lf 15101304993)) (node (lf 113643491687329514818043960) (lf 8560081965106489327636) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1409392645) (lf 70926889590881) (lf 8117306070738196004896) (lf 1409392645)) (node (lf 128105521225897) (lf 8855446045267516456984) (lf 128105521225897) (lf 128105521225897)) (node (lf 56630687948871) (lf 8855464086054305038408) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404901) (lf 10335485960) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 83418980840616371656237074) (lf 3490073) (lf 936838888352776228) (lf 83418980840616371656237074)) (node (lf 3288703017) (lf 6641584558137745408030) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 135804450734088) (lf 1744981) (lf 1744981)) (node (lf 140203907735783) (lf 1153042459476590600) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 51129237020685) (lf 3342685) (lf 8560280150977884684358) (lf 51129237020685)) (node (lf 8120705081) (lf 9150539916047970631720) (lf 8120705081) (lf 8120705081)) (node (lf 105181121531399715726983196) (lf 1112485875721568288) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2056437) (lf 891789697939456012) (lf 2056437) (lf 2056437))) (node (node (lf 1008911880453062808) (lf 9371648634557661675544) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139100905906333) (lf 9298167914032467279916) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772442787) (lf 1112519962461585468) (lf 15772442787) (lf 15772442787)) (node (lf 16980599003) (lf 846764701211131936) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4899151881) (lf 141304358969537) (lf 8117414157129253093408) (lf 4899151881)) (node (lf 4094009381) (lf 6641584557038233780252) (lf 4094009381) (lf 4094009381)) (node (lf 57730333810761) (lf 9150612004428334268512) (lf 57730333810761) (lf 57730333810761)) (node (lf 9150666052579048063144) (lf 1153009474127265800) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7822230220957885309074) (lf 3440943) (lf 936845485422542896) (lf 7822230220957885309074)) (node (lf 1080969475564880044) (lf 9150359772062875484200) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12618104419557713788950) (lf 1112485874379390988) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 62129856946225) (lf 738675010679635980) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 103914654638221) (lf 3342701) (lf 8781695128555888640080) (lf 103914654638221)) (node (lf 8254890043) (lf 9371972902526925963304) (lf 8254890043) (lf 8254890043)) (node (lf 1135028616763703452) (lf 1112516662047604768) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8389599349) (lf 1152998479011446796) (lf 8389599349) (lf 8389599349))) (node (node (lf 95119098552483) (lf 9150341748868272947224) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575583) (lf 9150611976940543574062) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 1112518864292118608) (lf 16443580645) (lf 16443580645)) (node (lf 68727329366077) (lf 1062939682348564516) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1425566) (lf 9482761497348356702400) (lf 8781587015776552484896) (lf 1425566)) (node (lf 103915728511141) (lf 8855211860285916020764) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925339) (lf 9298276037806919712880) (lf 1925339) (lf 1925339)) (node (lf 110016824881924623630630988) (lf 1062946276330831880) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 18143619751945) (lf 3350935) (lf 9445804919216218685488) (lf 18143619751945)) (node (lf 103916265447589) (lf 8412526037910170271784) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287332377) (lf 1112519959240359948) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926083956785) (lf 720652912099065868) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10805829787) (lf 3252619) (lf 10805829787) (lf 10805829787)) (node (lf 33539064504349) (lf 8264952087519248678956) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 1112516662316040228) (lf 1843297) (lf 1843297)) (node (lf 16443547861) (lf 1062934184387772436) (lf 16443547861) (lf 16443547861))) (node (node (lf 8412526040113757855876) (lf 8264952076524132401176) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691421873) (lf 9298167921729048674362) (lf 106115691421873) (lf 106115691421873)) (node (lf 127008828350631) (lf 1153052358504087662) (lf 127008828350631) (lf 127008828350631)) (node (lf 139104664527037) (lf 1044938477978583100) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 9518817198302440767492) (lf 9445881521099734106302) (lf 1071977667928899676) (lf 9518817198302440767492)) (node (lf 57727649128485) (lf 8265096191712208519192) (lf 57727649128485) (lf 57727649128485)) (node (lf 581699) (lf 9298194946625347829824) (lf 581699) (lf 581699)) (node (lf 66527500738633) (lf 891794094777597960) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161191059) (lf 3293453) (lf 8560081973902582349860) (lf 14161191059)) (node (lf 11142328850567662002214) (lf 8855446047466539712540) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16107962577) (lf 135802302988296) (lf 16107962577) (lf 16107962577)) (node (lf 1135039063399366828) (lf 1044949469739221000) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 981871590655615122) (lf 3342673) (lf 9445723861019995635772) (lf 981871590655615122)) (node (lf 1466535) (lf 9150449844055423057960) (lf 1466535) (lf 1466535)) (node (lf 16846119067) (lf 114359544709171) (lf 16846119067) (lf 16846119067)) (node (lf 141303419314385) (lf 8707655913298387664908) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 106113677910173) (lf 6346382606463792283672) (lf 106113677910173) (lf 106113677910173)) (node (lf 103916399599773) (lf 9150485875051465343020) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345474257) (lf 1153057306105086000) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445854497302812360888) (lf 7674692292762348781588) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 11074117765) (lf 70926889394241) (lf 6936768493214165762080) (lf 11074117765)) (node (lf 1044936279962468516) (lf 8855464059666025971736) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127008023060679) (lf 9298194951023394340936) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803303) (lf 130852219371528) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 99516071190675) (lf 3227941) (lf 8707908128071660404772) (lf 99516071190675)) (node (lf 91882494649641645491191848) (lf 9298185920734395400222) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 64327403610133) (lf 130853897093128) (lf 64327403610133) (lf 64327403610133)) (node (lf 131407411994799) (lf 1071986461069115400) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 88521223397517) (lf 3514795) (lf 8707908146763358076998) (lf 88521223397517)) (node (lf 12416622761) (lf 8855401018067335692328) (lf 12416622761) (lf 12416622761)) (node (lf 123709890978005) (lf 1112492472791433248) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056439) (lf 8781541968785162420236) (lf 2056439) (lf 2056439))) (node (node (lf 11208532131) (lf 6346436649659320827928) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401632412) (lf 9371972904725949218860) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 59930430971941) (lf 990900781685899334) (lf 59930430971941) (lf 59930430971941)) (node (lf 17114816699) (lf 990879889287249952) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 3020136461) (lf 141304224751809) (lf 9445579730438756728864) (lf 3020136461)) (node (lf 7315365933) (lf 7822176177757792567324) (lf 7315365933) (lf 7315365933)) (node (lf 14027399367) (lf 9150666047623862812768) (lf 14027399367) (lf 14027399367)) (node (lf 893035) (lf 936838887815544840) (lf 893035) (lf 893035))) (node (node (lf 5838659603) (lf 3391797) (lf 8781587024572645507120) (lf 5838659603)) (node (lf 483379) (lf 7084333443002902364200) (lf 483379) (lf 483379)) (node (lf 53332287348821) (lf 936825693676134412) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926084202577) (lf 936833394284298252) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 121506572181645) (lf 3285391) (lf 1062970465587003480) (lf 121506572181645)) (node (lf 138001394393243) (lf 9371981909726180720680) (lf 138001394393243) (lf 138001394393243)) (node (lf 17114603735) (lf 1112519960582537248) (lf 17114603735) (lf 17114603735)) (node (lf 8389566565) (lf 8707908114877520871436) (lf 8389566565) (lf 8389566565))) (node (node (lf 99517413531813) (lf 7084324427007554584600) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 9297996781644673400884) (lf 17114325179) (lf 17114325179)) (node (lf 16443547813) (lf 1153057308252569680) (lf 16443547813) (lf 16443547813)) (node (lf 114852675792889672658288700) (lf 891809493577941040) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 5435924489) (lf 3260675) (lf 1062937480238137376) (lf 5435924489)) (node (lf 130304812916909) (lf 8855247889082935050268) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436448781) (lf 76969236594696) (lf 5436448781) (lf 5436448781)) (node (lf 110016824868412175078228012) (lf 936852081955274760) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 48930482233353) (lf 3547567) (lf 8707755018878469062716) (lf 48930482233353)) (node (lf 134702591025301) (lf 9371756729744811786280) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769369) (lf 806232304161914900) (lf 66526963769369) (lf 66526963769369)) (node (lf 132507192107241) (lf 8781370831999322030092) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12819112095) (lf 3449251) (lf 12819112095) (lf 12819112095)) (node (lf 68723570860061) (lf 7084387488397454164012) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313297) (lf 846775148047990832) (lf 70925010313297) (lf 70925010313297)) (node (lf 1040503) (lf 7305631310497920057364) (lf 1040503) (lf 1040503))) (node (node (lf 11342766243) (lf 9297969744653746339864) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171377) (lf 9298276008120105762874) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870068535266164902) (lf 738667307118723080) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9445872513900345000124) (lf 936857584479633478) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1204359) (lf 70927023841377) (lf 1153049058291482728) (lf 1204359)) (node (lf 57727649128457) (lf 9298113859841822457880) (lf 57727649128457) (lf 57727649128457)) (node (lf 15302557896) (lf 9298276011418640646208) (lf 15302557896) (lf 15302557896)) (node (lf 66528037642281) (lf 1062930883167813640) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7748434236364146507923) (lf 3391763) (lf 7674692301558441803812) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 8855473069064303984668) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 114361222430728) (lf 6107619411) (lf 6107619411)) (node (lf 69826572574767) (lf 120952453791752) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1286173) (lf 3277145) (lf 9445795918614033694780) (lf 1286173)) (node (lf 2023615) (lf 8486403086197690269736) (lf 2023615) (lf 2023615)) (node (lf 51133398294557) (lf 120956614574131) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445818464107210014928) (lf 7674692288364302270476) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 106113677893785) (lf 7822122132363240767512) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557138589) (lf 8265096202707324796972) (lf 106115557138589) (lf 106115557138589)) (node (lf 1153045214430625952) (lf 936852084572684348) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 2056315) (lf 8117504222524730900500) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1351813) (lf 70926084087873) (lf 8117360113933724549152) (lf 1351813)) (node (lf 1342130966160048162) (lf 9150620972045170425880) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 126458200121478) (lf 9150548947436481200212) (lf 126458200121478) (lf 126458200121478)) (node (lf 136905372803301) (lf 846764694902669320) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 117110136283283) (lf 3424553) (lf 7674692308155511570480) (lf 117110136283283)) (node (lf 132503030849705) (lf 7084324435803647606824) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443482325) (lf 98416626597900) (lf 16443482325) (lf 16443482325)) (node (lf 1080995317913796782) (lf 5903624713299868942348) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 103914386186389) (lf 3211625) (lf 1044949469739286608) (lf 103914386186389)) (node (lf 12953526425) (lf 8855446054063609479208) (lf 12953526425) (lf 12953526425)) (node (lf 139103053766813) (lf 936847139521822752) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056419) (lf 8560226075896518934540) (lf 2056419) (lf 2056419))) (node (node (lf 1351717) (lf 7084306412609045069848) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 9371981911925203976236) (lf 8523358271) (lf 8523358271)) (node (lf 15638241507) (lf 1112518863621029958) (lf 15638241507) (lf 15638241507)) (node (lf 2072701) (lf 1153009475872882720) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10470137988) (lf 141303956250817) (lf 8560181050895361425440) (lf 10470137988)) (node (lf 59926672416805) (lf 8855193845887406506012) (lf 59926672416805) (lf 59926672416805)) (node (lf 127557309112518) (lf 9372081019704308629600) (lf 127557309112518) (lf 127557309112518)) (node (lf 16846266603) (lf 1071946878649925640) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893319) (lf 3359035) (lf 8560280138883256778800) (lf 10268893319)) (node (lf 1532083) (lf 8855220874082240544808) (lf 1532083) (lf 1532083)) (node (lf 53332287348809) (lf 98415686647820) (lf 53332287348809) (lf 53332287348809)) (node (lf 62129722695761) (lf 1062934183850901516) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8117288054694580748428) (lf 3408241) (lf 9445795942803289505896) (lf 8117288054694580748428)) (node (lf 1126003273486450842) (lf 9298275998224501112872) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14698602655) (lf 1112485875990003748) (lf 14698602655) (lf 14698602655)) (node (lf 7852564533) (lf 9445795892225754628108) (lf 7852564533) (lf 7852564533))) (node (node (lf 125905424130181) (lf 8264916047727113371672) (lf 125905424130181) (lf 125905424130181)) (node (lf 1581121) (lf 9298167918430513791028) (lf 1581121) (lf 1581121)) (node (lf 61029808365639) (lf 1112519964609069148) (lf 61029808365639) (lf 61029808365639)) (node (lf 139105067049149) (lf 1044931880908816432) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 3288604681) (lf 3514795) (lf 8707854082677108604960) (lf 3288604681)) (node (lf 130303739076749) (lf 7379562406379015110684) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 10335182856) (lf 5436465223) (lf 5436465223)) (node (lf 132507057873069) (lf 1062952873400696840) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 101715631349909) (lf 3293511) (lf 8117504244514963456060) (lf 101715631349909)) (node (lf 6936804533563976614036) (lf 8412553059507934543912) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1794139) (lf 990890334245060628) (lf 1794139) (lf 1794139)) (node (lf 141303419363561) (lf 7674584201973245181964) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12819095707) (lf 3219847) (lf 12819095707) (lf 12819095707)) (node (lf 35738221912093) (lf 7379562415175108132908) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332287299617) (lf 1112503468981616688) (lf 53332287299617) (lf 53332287299617)) (node (lf 2089207) (lf 9445453623052120358932) (lf 2089207) (lf 2089207))) (node (node (lf 11745419427) (lf 7896071238244798824472) (lf 11745419427) (lf 11745419427)) (node (lf 141300197728433) (lf 9298059838636526469184) (lf 141300197728433) (lf 141300197728433)) (node (lf 66527500755045) (lf 936825693675814920) (lf 66527500755045) (lf 66527500755045)) (node (lf 2089087) (lf 114359544774736) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1089541) (lf 70927023808577) (lf 6936714450018637217824) (lf 1089541)) (node (lf 128104984289447) (lf 8855401009271242670104) (lf 128104984289447) (lf 128104984289447)) (node (lf 15302557828) (lf 8486466154184659615816) (lf 15302557828) (lf 15302557828)) (node (lf 108807456308923179341512744) (lf 96767358402568) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46732801155093) (lf 3227925) (lf 8707709969688055742500) (lf 46732801155093)) (node (lf 3288719405) (lf 9372026939125384740892) (lf 3288719405) (lf 3288719405)) (node (lf 14698586323) (lf 16576610312) (lf 14698586323) (lf 14698586323)) (node (lf 110621361578709332567638062) (lf 140746079010824) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 33537319477261) (lf 3195229) (lf 8560226107782356140102) (lf 33537319477261)) (node (lf 9076653869361316282518) (lf 7896161319033439420456) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057693) (lf 130853897453678) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445818464106941382832) (lf 8707709956493916209164) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 864779649745649816) (lf 8486204919017992585240) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139101174472861) (lf 8412724198492798189612) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772459235) (lf 990895284127760444) (lf 15772459235) (lf 15772459235)) (node (lf 8523833403) (lf 1062930883168370708) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1237127) (lf 141304359002353) (lf 9445525687243228184608) (lf 1237127)) (node (lf 3288703013) (lf 9298275989428408090648) (lf 3288703013) (lf 3288703013)) (node (lf 44535120453641) (lf 9150593984532266614870) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835899561) (lf 990879885126008840) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117110136316053) (lf 3244331) (lf 9445579739234849751088) (lf 117110136316053)) (node (lf 132504104607917) (lf 8264916056523206393896) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098999269653364884) (lf 720652914179440652) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1974385) (lf 666609716570521612) (lf 1974385) (lf 1974385))) (node (node (lf 121508719730843) (lf 3195245) (lf 8707854109065387671632) (lf 121508719730843)) (node (lf 16711622809) (lf 8486529186987256873000) (lf 16711622809) (lf 16711622809)) (node (lf 139103053717661) (lf 135800424169504) (lf 139103053717661) (lf 139103053717661)) (node (lf 1859763) (lf 990868890010189836) (lf 1859763) (lf 1859763))) (node (node (lf 88255274378863047984037892) (lf 8264898033328603856920) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 9297996778346138517550) (lf 8523341871) (lf 8523341871)) (node (lf 15369789605) (lf 135803645395024) (lf 15369789605) (lf 15369789605)) (node (lf 70926889492573) (lf 936838892781961252) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 11745353863) (lf 9482770506747171700928) (lf 936836689329520672) (lf 11745353863)) (node (lf 33538124849165) (lf 6641602571436743295004) (lf 33538124849165) (lf 33538124849165)) (node (lf 745551) (lf 9298240002412830916708) (lf 745551) (lf 745551)) (node (lf 1941613) (lf 936845484885409800) (lf 1941613) (lf 1941613))) (node (node (lf 14429708439) (lf 3244349) (lf 8707908134668730171440) (lf 14429708439)) (node (lf 31339638464533) (lf 6862999535715749363752) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106505241) (lf 1044933529236733964) (lf 48934106505241) (lf 48934106505241)) (node (lf 62129722499121) (lf 6493974566855176880140) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 8117414157133615890572) (lf 3359091) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738222026797) (lf 8855220876281263800364) (lf 35738222026797) (lf 35738222026797)) (node (lf 123159933796510) (lf 1112503468176310308) (lf 123159933796510) (lf 123159933796510)) (node (lf 16712114357) (lf 891797398547382292) (lf 16712114357) (lf 16712114357))) (node (node (lf 8412526040113757855906) (lf 9371720692151699734552) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35737953509409) (lf 9298276004821570879540) (lf 35737953509409) (lf 35737953509409)) (node (lf 128108608643271) (lf 1153057309863182440) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224653533) (lf 891816090647707708) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1225005489071423496) (lf 3227913) (lf 8781695102167609573408) (lf 1225005489071423496)) (node (lf 1062946280693858444) (lf 8855301932278463594524) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510223439) (lf 98417028366344) (lf 6510223439) (lf 6510223439)) (node (lf 139104396091621) (lf 108857557303304) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 101165338640532) (lf 3244363) (lf 9445669817824467091516) (lf 101165338640532)) (node (lf 9002857884217955877012) (lf 9371783751342576058408) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810651) (lf 87971265962016) (lf 1810651) (lf 1810651)) (node (lf 141303419363505) (lf 8781388846397831544844) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2214846489) (lf 3359103) (lf 2214846489) (lf 2214846489)) (node (lf 68723570810925) (lf 8486367059599694495788) (lf 68723570810925) (lf 68723570810925)) (node (lf 12987084341976047943712) (lf 1112510066051481648) (lf 12987084341976047943712) (lf 12987084341976047943712)) (node (lf 70926621024345) (lf 7305703368091958116372) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 15503515783) (lf 9298023787849274884120) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695649) (lf 9298122889031309770816) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129454243913) (lf 1062926485121237000) (lf 62129454243913) (lf 62129454243913)) (node (lf 14093889002893577470014) (lf 1071971070859133008) (lf 14093889002893577470014) (lf 14093889002893577470014)))))))
set_option maxRecDepth 524288 in
private def p35787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49563528468a46748cc912807702ea388a919c47f214a018c03380172466250c4a788e124aa34c47d4850b24ae045292ac3d900ee0e1c711834324a948ce23084590cda48cc93cc0771d0949ce82880771cf911fe23f8f1524df01b4736447fa4d605b423f811700c6019c00b926f19963b34087810d0a1e0f2c1a9526f822e01b40958e810fea388a23fd26b08fe0594766806d1c4549364ba8929050e49ba23fd26b249a11fc0318067002e49cc7928ecd1996162c2858561022a0f4c93bc7af06a549d61e9829aa4e7019c143846108b201b4742866d127a25144ba892924df22ec447926ea4e3463c49e526f80a249b60028236a4d749ac771806d1c7149ae03880771be949a682880711e49499e08b925ca4cb05947ef5263822e4962930c595091d497e07b831f0e82133292ec05724b7016c017827ca4b3018c0088056a14b08f4129825b2346429292bc46907961ec41a952558a160452929c589091d49464a18387249f253c470524d84b60964796524b91ce224223fc47f02da492603d807d1c7122a64a788a8a47322ec4ba88ca923f25dc48f447f88f248e423f5247807e1332922d2350022018a921c943231214a2920c4ff0ac148fe27f88050b0a158291cc241048a43ba23fc46108b248e43368943129e248c23f807500f601f471c845f08b2018c03380170022010401f8df51d0e32447368c93246a0a64740831f0a4614a409484a7022e383c07b80c4a47b00c42e4841aa47702343fa523980f63a1291bc08d0a16043a91ac14900ad48ce230845920b2410412d866ca4631a8c38e522f8ef61ddc2b2522d8ef61ddc2ae522b861e1cfc2f552298df61ada913c29500c948960b681751f51488e37f86b88fbb20142b047d38fa61f743a1522184ce0b0a90fd21112490fb61f683ff063d487616d82d90039486e8b0866c8bc317842288434a43305b42af5217806a12e420c521582d205ac18f521388ea009c02891610cd54846494894486770cec080520f88ce157a351c6a308d10cf619e823086a30b5c1a8520d8dfa123a905c14b028612fa904c4870835481e25a8742a40b25d443d52038e1e123a900c5870a8924164828464879b2244473890e86a30f341a847918eea1e428cdc775233521fe4b3887ea3ff1dd432088d28f2b1dd43ca497f894e150245cc8b912fd45de4bb893e91d71dd48bb42e591d60b928fec0bb01f947ee0908fd486930b3c1a451f991d226064c0897ea3ef0c5420551f591e224f28cdc645233547ce06f88d7893a1332353c98111ad18c63bb86310d4e08ca8f8d1e105c9476e3ba91daa3c71d8433f87ea92231ce43f747878ec2478a0ebc76d0e96075c3c388b9122147be3b282fca3db04940948ed285cb0b3417251eb85aa0e64196876505f522e64c0896886530ca43b688b8a3d30b5c3d78358a3cf0cb420249738d061fc24b7c8ed12db25bc4b6495d8ec21fba43bc87712e50bfe16a82fe8f471e8c3f648b984321e1c45c895d12e1479616a832d05f5478e33f87eca3c3233c4b5495f8eea1d7c199878e90f321e44af8722a3bf16742f648eb91d6233e4be88ce916f25bc45b4935930224d28eec1fd0d5217ba8edc7590f1d256e4ae895aa3b304847ad51d79c8a01cc70048a78ed20bf243bc877114d0be616a82f885fb0b5417e51d58492092c7875091a122094477951d388ea0944327866ca3a31e8c40740d381a603fa8e7c9db09ca274a8e6c0d901fd08060d78200a397253c45047f58a0a043a17bc2d505ed1fc63fa87270fe147265258ae106ce2bc28e3c7750eb646628e2c7370ba1470e16b8350a3731dd48dc51c18ec61fca8dfcb0f160613945834b2b8eea2caa8dec77903f216942f5440d961e2c142698b0282071c9c39c84be81f7040c18480fa881310341828408a3772c4c583881d161d46e619e875d0f2546de19d8101063208ba634cc1118ce206463451b5811a043a8d9c149236300c402b51af867608c28d6c10101fe46ae0a091a6a35302ec8d3c02d00ad24ee1fe83eb063d21ce439893aa34b09dc8d1c02f00b14686016814f00ad234e19c8794918f00c420d428f851e0c04463896f11a5467e3ba919aa33b00c402c519b867a1e524c1c335067606922aac6a30aaa11a2464c26900b120063b783bf10020a3c4c1895d119108ce0fa85ee845b08b41838232a3330cf43c95197a32e285451084cf14512cc619f879496570cfc3c94b1f963e2cc459c84cf164d2c7e58f8b2b09a62c8258fc4d909ca2c7a8cbca0d1436134c5074a0d89b2139450651958b16158a8c9c1fd0b3a17aa8c8c75b0f19463e4ba88baa31b0cb4203518b911a46264a78922a30f1d843a148c390e6230a8c2c65308d1460e386848e916724a445951818a0e1d0a8bfc6f30ca61a2245ec977117945f62858468a2f71be424651798ca20a2411b51778eb21e428bac97d12c145ce45588f192ea23c28b8c8ad12ee21f28b7c6c70cd545b6327866aa2d722ec4ba8886a2d31bcc24651678baa2e2a8b2c70d0919458e2e68688a2c32514494888e915f222c3a8c967115d131e2d7866a892b146c3a887ce83af125426340b9815a02e400e41c98392075c00e515f83fa17c28aed15d18c618345a5515d8bea17ec5a8515b83ea17aa1f1c227043e0c7a0e8c32306ba0f8a0e3c1c703a200723c0c76d0f01) (ReplayFast.packedGroup 6 0x490e031801124f63ffa91bc09d02da11fc04e924308ee493494f811724de3cd40948ecf246e3af2937c117024a04ac937529f822e0a742c384ff247e499c94ec1a303420cdc202524d813a11fc23b92430482118422c929d253e37dc74892a31d1a1f24336893d128a493403352a39936118422c858709fe48fc2af92671d2a1f043368943128a253c49488e1111e0e2402882dd003e009c0318e11002e010401f814524be030a94fc47f08ee4a7c23f809d254611dc120846108b201b403180671e6a005c14387c90cda24f476789750a16045445d8343047129f60088a7ca547490c2c392aea53b027423f847724860f5c1ed929d25523a5464d858d100a4a2c2b1850b25454aa623f9243253a0f6c1eb809d08fe11dc0368f3d0b1a201494585630a161dec951c06300ce06940d18041007e0a6492f815ca53f01b479c529d87b611dc94e923f1d294a761ed8477247e01b479e524388f611dc4b0cf3b00da3a4a42fc6f710bd027623f809d12c148c6921866c90bf1e2c42f496188ee0e167378077208502864b08722813b11fc04e8477070a419204ec09d08fe028495c84772462045c08d812324df3fe491b8f96a4630f6412d846108b24ad428592310cda250c4a788e1070e0d0c7ce523188ee1f2403b8e8ca29b00640f04a7d80320772050c25b013a11fc23b846108b241843e4866d1286253c4708923253e11fc23b809d20c229f4050838706863eac2858f9d822a2ab600b806294fb045c0948fab246e3dc2050c47f08ee11ec83383db20d2201404e906108be116429485670ac2142c23b8faa813b49bc23f92b1253a0274050883988ee0e1603b8e90814311fc958929d24de02742b3847701420e140ba92b6870b046c08b825b07b213fc23f847708c2116491783850f8219b449f8977130a20e43fb856523424a8c3fa8913812a024426643859f3a48ec80040a188fe4ac494e926f053a102404e83d909fe11ec23b914d014205d42a8838514fe29e423484270d4229f21c2c4770a7a40043e08c1317fe11a421386a1181d02861ec84ff053a102491780a114fe11a491886a50cb61594034803f099a1cac24e87ed0a8d02861ec814f0a7a03ec05087c102ff2ab40bf89fe814301dc74a409d8ace11dc230845920ca41a412d87c107b619b449f894312ee253c489898511c220e43fb92a9070e0e1494f905f09fe159471d84c1088646847b880a1013a13ca954c4ff06863eac0ba92b2a53b11dc95392a908ee11ec2c292a707b213fc14e825b253a102403392bb022e047c08d8ecf24763af295dd14d050249545c0514da29a1c743e08a7f0a7a304a958d2b108fd4ace09e8110a56313fc23d847725624acc95cc17525694ade8d092a2a56b11dc95252b38ac2019c03b92ab1d254ac623d847720ce4a7c957c4ff0ac24ab603392ab8d6211a2954c0711e714a760ba929ca54f3b94950c06d1c7549be23f847b08ee4a84937923f02ea4a9603b8e24a547046c7b052a188f611dc833923f253f05d47d5529d80e23b3a94dc5ab0cd549e6833926f80ee3a4a852c80524f111fe23f90a524de3c547efc16d00c6004493d8fdea257164427f912b0a81429623f90a4a533149494bc91f12114a560ba9236a50b24fc4bb8908a4f3218c42e8339080605ec14c856108ce1ae24fbc589241911fe23f89f724f24a1401880571d0a01dc82c812f1fe94a4e43e889d92ee2272943c87d00954a163e4803100ae3a0403b9055025e3fca93cc47f13ee4a1c93c9284a51305d40ad528788fe27dc3e4928500da3a0293cc06d1d0949269248540a4e712dc258928ca4d707c414d5269806a107a924c4b7248f12c494851f3900a15743bd91f2a44b1be4244512d8aba1dec6d8c0df099927f64b3889e925b25b449649f788fe1edc6d8858309fe1504895912d13ee49e482c49f78b0613fc3db85411b6e05e42478545029e44ac3e0922507b201dc25880fb1cfe324c7078e8901d213342ae8843109627dc4fc84d913f948962c184ff0a8248946db512d9b6211fc3db858309fe1504935912b89fe160c0b68db7a45e157c031849d248d36c623f87b724d236c489092870f82449427f85850a8a05249394db188fe11e49248db100fa4a4a6d8d2890f6e05b40338063008200fc6d887c91b6e36d48989295226536c60b68daf1b6244ac896929587da0a642c6880510c2069419f831ea52741643e49054a49349a414e924924b7052492d9234a40313fc9005291a51a11a2947c55d11af1dec46b528d8cb619643a1526988fe49a49428075250d4a2e0b687dca5131f043e19128a50f44843e4911ca50b3cb43e48f28a4d311fc93487b709fe161c2a281331fde01d403d8df4a5070fb418f878b10cd49a6934807500fa3b8a940c1e305d60c7a93fc28114c549f61408b808f4713fc91f87a30ac11f762c687dca4cf20342b052658a6e11a2919c8630ac221943d38f8d8eb21fca7afc7a906a511fe14e847f24ce3d7c23f923321de49948d58f8d08c2117c22c924500c643b40088059047a19b44a1894f124614ac25690eaa4673d7c852d04100ee39b27f8c00b046d3d7e23f8f5f022e0a7492e4f5f88fe4294919816d08c2117c22c924500c6004493d8ff51fe619b44a191ab129e3d7c491852b095a3fc293dc12f00ad495e57e835d15d9481602592051175)) (q (ReplayFast.packedGroup 6 0x4ac7774427823e048c7a54183822e13fc2a285430ec6109c3d191f30fda1cbc39c880b0305290e405928e884f045c521811f023613fc2138dc7234205d47b444279db2109c7614a43a2aa371a213c1752369108e2208bf6830736c42ae409d96f601240c1809d08fe0a744fb84090fe2109c521855108460f6491b92c116612df6230845f08b21f24918442393ee1fc414e840916fa421483b83db0f86108c5e1829f181d2df64fb87f1053a102412d8c0e948727dc3f8829d0812019c031801100b208f460783d90846290c598cb3116f9290e3e08a428847304c92a84870a92108a521c3d913ee2e1c24386a508d2152452187c908472fdc2118bfe970f0f645c38c12981f3d5c842907720de390c1ed87c3181d3d5e2b3846108be1164958866d1286253c491852920f638fc83583db181f110c609848717ed109e5bd8049013a27dc3f8829d08123d5c1ec926302ea109c80d8c0f180a01dc2b98ea2981f1f0c8064b318f8601dc7514427853a012404e818316f6498c0bc817502f63d5c1ec848f0df227dc3f8840924fa119c2ac8557084e1f046028c1b031220744ff8c170d7b1dd4598442787b2012424786f90fe20a74204847f084e019435e8011003201043bc91df0bda016402b873f02b20c7c521827d0f920bac60281e3031246bc4ff442787b21aa452187c9181e109c5ff527d87b227dc93f87c124f949fe1ec8a430f92301403b856d1d3d498e931848e9eaf012404e8b7b13ee1fc414e840908fe3d5c1ed927f20ee1f0c602856b20dd49fe1ed848f0df20a744fb840925623014931927d0ab2155c60d8bff103a109c60b8c0f0d5201945e1804105420cf4588527d980a123c37c829d24aa1a8c0328bc318360104150881d16220cf460b526380ce29dc03186ab0a0e00fc8a585629eaf123c4fb8f5702ea3eda7abca770a163eda7a6c7370cb617b435e4b7d80ee3ac25bdc09d09fe01242c1848f14f329dc0bc86fd08d21a8c32d855d0ef6235c2a087ed0e56133253bc0670d5615820c1ca79030602745bd83d90482012423f829d14ee05d40ad92b9081249fa53bc29d256e10245be8a7724fa2dfe92a806696fb0a7495b840916fe142c0ad927e96f73bb40368e4294f3090414e8049013a060c53c9263258610240bc817507b2160c27f927d258a1a8c0388b7b1ead0d5616b835494f301242c184ff0306027414e923f0ac2102453c83d9053a090495f4a79853a1024776908504b20f6c95f4183813a012495a8b7d03060f6412d829d02ea056c95c84090fe22a043e087c900e23d320c1c3d904b60a740c1858908124b1a53bc50b0a92056c53c8a7f0846121c53b52c78fe20f6412d829d25664b063e08b878f92290e03b8ea683074aec2048b7f0a16056c521818314f52dfe95f856096f711a432d82810fda2dec5c38759103a2e0a5bed2c10092160c27f92b507b2096c04e829d02ea05e4961840924fa1be4962807105022dec23486a30cb61a845c387ed0f0e2dfc3ac8b7d170620742fb8f52a58b13fc2a2854102aa12cc351914b0ab94b0e2c1920ca58301242c184ff256a0f6412d809d053a48fc2b08409257f1a8c93e52bd85ae0d4a95ac25b013a012414e9263256a05d40ad92b908121fc49588a8107b63eda95cc6fd25714ad612d829d256a4ade2c492baa56b096c14e84090fe24ac495b92b51c8d4aee40286fd0ac2142c0ad92b98502299a95bc25b053a10243f892b100da3bc495ac3db25670a045c252b18f821f2483d5263813a01249318175255f386c954c06d1d89498e2c184ff0ac2019c355848ea46f304c5ff848708462fda8aac1751f69450e16e80c8813b11fc23d809d02ea450c03b8e2ea28711ec7da513f80e2380204ec04908fe44fc04e847b00c600448a1908300ee3aba8a1c059047a118422f8459246e159c2c491550cda250c4a789230a52450a8aac7c10f92455291bc059047a118422f8459091e122c91b866d1286253c49192631c8a3a94294856d1d39498e22c84610cda250c4a7892308be01dc83c92630a521c3c843856b20e1498e22c84610cda250c4a78923127e25dc49b843908be41fc83c82170a5214ac253841f20e216ac921c4e50c4948de3e49143a0f201dc752513f8092371e27f922f0b06158424780671b6e0f4c2a08a3f907e474204ec47f08f6027477780771c01027603680711c89012623f8477013a01240b68dc7022e28fc92c8f169b8f11fc23b8049013a11ec87e90fb053a118422f8459147e3c5c92d90f7048a290487f87bf0cda250c4a789230a5215ac87a4a4182da4a8a51fc477147701b47374049813a05b491b92630091238608b8056809302740b6809d246e11fc23b8063002249ec712809d246e11fc23b847b24860904031801124f6491423084591b8e01243368ffc809311fc23b809d246e019c1438063002249ec23d924304824aa49228dc70532006414e845f08b224fc4a18977129e23344708923055e0e24101804500920b747fc852925461fc4800913f080a0cdc19c8a3f147620743558a40a27f2e145fb8c1304fa1c8431c81e29b8f450c89f87c31b8d450e3e087c92546450a954d237013a018c008927b08fe11dc1ed90012547018c01f929f8b1a2014945926f8ac64936283914b8ef613326e3c063007e371c8a5858d100a4a2c2b185070999) (ReplayFast.packedGroup 6 0x1872442c8e71109244e87a8d9921f24644220877f150e14ec611448189fe159c240919108821dfc6188a870e2e222629f92488903440c2ba90f888b31d843f643858b1e123a0c1c45f08b21f2429440818102060c24090e921f611ec36e90fd21fe29040c18481070920e6180872322ea23423c4c5c903c1120604084770dbe43ba0f3c225063d077e0f3801503bd11fe020829700c911860b8831e884714043a14183810211840b680630022060c2118477090201b423f927b20021b747fe44819d2a1b74748418388c205b4031803f0082019c04084810f124a8c2c680810d7e060c23d8dc92292372c1f686d9228e48cc2c683ed034a2024401831f2506260c19f87f30e521d848af86468f1305b491f9245030611ec4b0446181021e24211847708c211dc03b88390dba3a523c4c9310902222408b857f0f112226240888902ea24fa45dd21f0cdd22265bd80810d7e24dc4028481048224c414e845f08b2018c00b89130ace0ab444480771d1a3a443e485291c4a2494285811512520d0c47183869113222445d491380c6004400b80670532201485285610a16142402b8913238205642018337065a03225bdc48116f601c403b8df696f7120495349378902020449b818294873eac08f8ece926324c491f8175090224fe9528faa926324c4240893691ab0c0447788d4926f11ec93c4931890202040c1923f02ea3fba240c4810101244e4318f8d10c922ee22f84591a76418429489251252238c1c383431f56142c08a89130ac9222683287c920c11e267fc81231f5513363c4886688ff3ce436e8f3c88c3419436e90688847108c89086e72265108e36e86df2249060e0c1912108f244c20c1c6c70dbe448a040c183022e0204024847f08f60a7445d925d022e15fc21184cd08c115fe28581751261133627f85830a8627dc2a2848f0ec62dfc3f681791485108e08b842309fe160c2a18feb02ea36da230cecb1f4e04847f244239e424434090904c86a725dc44441838102012423f835303061334211858b02da123c033806314ee1aac01f857e884701241a9847f0102060c49f8b7b048a24dc2438567099a1be414e89f708121fc42118460928b367c6d0831e8847251403b8e7b1cea39c41f087bf08452e1e0e9822c928b01dc739493f809211fc04083530306133414e89f70fe24974931817502b200b402c823d16f624fc14e840900ee39ec73983e10ae61efc602493fa08e413c230856b208924de26689f70fe22dec122848f0ace0a742048461126e123c2b3807708c124de73d8b871ce51e8e05d80fa88c3118422f84591289133623d829d127e24dc2c5816d0916019c0318041007e13348d5858b1b4e369414e83ed0f4524fe8869115053a123c2c58589209a102488c87f1170d060e024835301020a740c1925d027a24fa5bdd04b166301dc73b493f9f4e01dc710493788f6413403b8e7886a70204024847f053a24dc2c5835308f63c840368e78926f24fc040804908fe0a7449b8b7b1dc23c6c78f8245166210243f88f2307c21efc9594b318b122cc25c3c3e10f7e304a5bdc08116f52516823894524612dee038806d1c6d2cc695c9289257528fe01b841a928b413c3df9046927f24fc024818301023b8403b8df2927f13fc024858308fe02040c18937091e29dc0ba80711f4d24de23d904d00e23c8204ac4ff0a85020604a8049053a020408b88ba92632ab4087492382ca48ea45dc58b02da019c03181a103460f14020803f066e4a74247884b232a1dec92f91cc912b1f243364081809202542c5816d00ce018c01f848f010229dc355857f8a0e452c8ca409d96ae2cec40e8b5a8103012404a858b013a122c0b680630022123c93d8183007e0104033829d0102133622a8718810311fc23d9019009202542c5848f0e1e204402c823d23560134143817d08fe11ec23b846108be116426687c916fa19b449f894312ee253c46689230a5622ec15789370102386444a84ad11de24c42bf4937842e405245dc049012a162c8d5829d07ae1e8e0d2829b060a03fa266c29d1baa375c1f681a5235a0c1414d409d809202542c5829d013a0d4e247858b02da019c14c89f7253a060c031803f0082004400b8a770d56142c8ca815d0ef6235c92f81a523ce032204ec47f08f6133404e8049012a060c23f847b04b60d4c5be87a30ad63d140368e9c8f473d640368eb2813b11fc23d809d099b3d540368eae813b012404a818302da018c0088067050e162c23f847b08c2117c22c825b099a1c3c24583530f922df4336893f128625dc4a788cd124614ac3d182af013a380410b8f50813b1164230866d128a24a4447893d12ea22ec04e47a3894e1164230825b0f9219b449f8977126e10e420f85ab0f4638047a28f5109ca085c31247a388b2118412d87c90cda24fc4bb893700da0aa474e92431d5513360248095084f162c24743539e9601b4752418382da019c2c584ff2256123c2b0922f14ee0f4c51f409d80a20a1c9364095809211fc23d829d013a045c0c18583084e497408b87a30a1605d4917810f0222005c16d8095012201a426682990aca202c1a94183853a060c2138117166249743d1c7a3023e048c7694b318a1605d408781110ac2499c16d92768f473ebc0958ec4884f045c21387a302ea49623d1cfb50246403a213c42720f2))) (q (q (ReplayFast.packedGroup 6 0x366404d86530caa43f487b90f90bd211142ea919588ae2e2a87bc70721ee089c10f921500c6019c01f8293063d43de16582c507d2063c1fd82911f1f018c01f831e813743a48ca9097035600347378021239a045c8cc90f9042a026c7c78145006a43dc2398051111e22cc0df85ab12c1026e22282150076103c01091cd001a48ac0df81bd0b561a2437a90fd08f6175421688f311f221ac442809b009548ae8e681170ea2222c02892199fc211cc09990f6a32b371c7378975001a173401b841b083e465432b84570e0e088c34782cb0a7e1d8c9155195801a465490c52338ca648c637a8688a39b02048e651d18ca61bbc34451cd9e2e47440068f17239a08f412190b71b8e486601b800d0b9a106c90c865708ae1c1c111868f0596077c3b2922b88021fba90cd1e70d121a3438587ef0f4f1e9c23451ff8e0e171434451cd847a47348ca51f387960d528f3c5cb0d1a1d8c20f51df81820bea8eec7630fdd47461249096a39b36546cc86570caa092484b80371b4e17343a184b1083d471e478887aa3331c1c2e18688a32b00dc2e6868d0a7e107a8c9c02d019546462508096a2eb20142ae515fa42221c28adc02d00a945560d58236a2931eb43a150ff8ece17420e2c02b038a02a42d584a7083d2dfe4818920801b003478b8b7f236143ee2bf8fe096ff003478b897b825e3f82240c481046d24be08b91b0890323144824081847a4672006c16d21f60034240892f21fa25dc85b86d90102178487c492f8d8e24bc85b448196fe25ec24045b9836216e26c9c12d2369120687d848121ee003412884751b2a366487e86c30c9a1b1c87f90b7080245248958f8f1b26014408b819f00c6019c0208293113d452644788871186019c0318287002e010c8748239081e0d0c44b84f7022a3f82899c73922952836391821111a924e634a842c801b05b4506816d21f6120487b893908ea25dc87e8251001a44ac7c78d9300a2045c7f0808d236a04346cbc7b300ce0a4c95e4d93804239ba006c64d1b26365c447924b24222544461866d0cd61eec3e28067050e1a7c34e859b046e08e400683bb120a13e439188db069144c620086ff059144ae093802700a144962df85cf0e851f7628587dc8c531d6c314859d0ba1448e28c866ca24317542164f5f885a3d3634e895111ed12060b68480947700d425c841e89031204506c92f1271261e1f182c8890305b4240497d88a2485a4bdce6f12ee25d603690b6913f03d407b831e8903120487d889f0b2643fc36186dd21fa25dc85b489f9476227a2dcc5b90bba16a244fc481113e43ec85b897512ef0a540334975a16e43f436190ff0802068a240ca3b0901259e021806892cb023406245e1808617824b1c04300c5253e11182ca9293002411b4939947642da497c06700c60a5402190fd08f643a2494c72f1e99075e26981d6924708fc8ea478589de28322edc7710bb51db63b687848f071db43c147ff8ede1ffa3fec76f0ff910a62078428885b103c21642e3859a0b8a215c40f085507461da81d091df04b449148e785ae3d7a044c8ef0111236e47788da90eb239c43a48e591ce2392462c8e7118922d647388b4914b239c45248d192ee2342435c97710d522b64bb88ac91fb24bc47e40a192fa0282437c97d10dd246e4be897a91b325f446c48e39252238a48cc94f130d245e4a7891690db259c436491592ce24e2481c967122923d64b388f4912f25d444b486992ea21a2480c97512911c8e4b2872291ff258c39144fd923613f247ec91909f91196480846491f723fc23248d191fa119244cc90308c9225e47d846486032344180408991320222437c8970111003e437800e90d721ac007487590ea003a438c871001d21b6436800e90d321a400750f590ae47fa852c77723a141ee3bc91dca0f31de48ef50158eea4642469c77511a53e363ba91989eaf1de48c942338ef208ca1acc2d706b10d5e16b8356901f1ddc40747938eea1e4a3c7c7750f1d1e363ba878c812f0b6c04b42fb85aa0bea2f6c7790bd93b0e3bc915e8be31de42f845e98ef217a26ebc77922b517ae3bc85ea8bdf1de42f741b585b206d239ac735245518fe31f91c6890312048748dc7808636c60b680629b4f00dc25b8da18b9e107a211c5030845120624090b69b3f0a441004c0f82ca1fd40d1801701220fa41fd8061155b0a4418f495192522542240caad09012dfe0b28fe096f716dc2e38742955b164c200889f151705b40d14a4188ae485a4b0c457083522463278251242512067378481088643d2240c481022e3f8431ec165155a1fd2240d0fb23663c5c7378021007611d420784810c7a00dc84b826300a2224447388f908562286260878989fe161c90c463d913e43d43c48f8f242e12e420f863d0c722a2c54d84e50b0e2a3a3c4c89f21ea03ac3c480831fc205943fa489f82663f823c4c02108ea258425380a5113e22844b3894f1116220443780510096003c11e8263040606a43c4909692c3106420f85ab0b9218ac31c909704c6484c325864d21fa244e14a86b6890343fc87d91b31e2e10846cc90f90902244c87a84570efe106c8c88a86922700d44b08f8e890343e487f90fb23663c5c2108d991b2a05147c7896121ea115c20c841b0902244a4b0c011006e425c13185af2426193491390fc926f193434f49318baa) (ReplayFast.packedGroup 6 0x4d4e18380fea6a33df408b8127024a04648568fc5213a40a49a8908f00da39529a8c16507ea068c2c8934fa1524d360378e54a697193c11d5349807610aa9a3c6451f191d263a487808ffb142c08847a7803a48740fb831e8f4b1e943d343bf877e1ff29a2c011003207929a1c29902d6019a9a0c28904714cfe021806490ef41f484087bf20e91db641f83d30d564292079c74b09d203cc43b876c876f0edc1f2531f8d46203a612cc2516362c5c2fb8b14984b4c7c308860518494c7e61685fb18514c6e3828488a5e300dc98d51cd8dea1ada8bac40f263d442e2ea90b4a177201435d50b58c3e21cc47b504d8ade1b3c242502f912e24f4336501fa41e15741ea880e9fbf194c3434ecb8df6473272dc4ff0abd232623386888ee700343b988c900e637cc72d91b1026a388249dc03f1275396e72d80731be605f47658f6da60246c2765c0731be646c4696c13d1c4134a62c291749a17195c32a8d07897a481a46dc707006209c42e188da9193003403c87739d961dcc71b91b1025e38823b9cecb08ae00343b9846b08da2322506c149253923264648031205e411c82582710b861c1c46dc05d083e14fc34748c9919246cc85d48c9a366442a3b9cecb0ee646ac8d881351f4d1dce76587731fbe41023b9cecb001a42d422b803b081e10e401891b1233a08f43b9902f1a5234b47b69045119209c401180eb203e412c0d5864f11b6341c2428909120e242c8bb88bd10d62344478887f0cd619b411d8237010e0214216804b0b3616c43cd81ed07722832683c569208e04f47d348db9a5634bc35f86c50db64134827863588fe0a544bb8065007e24ec16483e30c6a0f5435d4773a3624cf48d9812f26824cfc48489071fca3f3401d88f10856130c3b9842d236204bc8ce823d0062103c4ba88c91a163fa445e91770c9e19ac33688d10b361d3c3cd8fbb1a0e236c9785341a36204bc8d985691fc94cfe8d8812f090a3f34685d1b1025e25d47f486bf0d8a342468591cd1fd54cf68d8812f1fc54cee0969294a67349f499bc6870f6e4b94232c4652312148a99ac7750c8d4cc638392798d1e1a243d292789d973b2c72d92df1c4147ae38385c30d1e088c99891eb03bd4cce01c8db0a663088c13582caa65f09240d5805110da222a8e8c5c323a13b2e0068ecb00de3c0a765c00d00de4b7c765532d8e7a1972995c0370b92107a994c28700cd4c9e32b8655096e12c43a1532581d60292991c24b2645442e4ba910aa64711b436b864f0b5e4c8633590f1116b22d44a3531fa242193447d486f90de0c028a1c8050ac50706456886b0382020c8a1531d8fbe150298dc5cd12c143c60d581bea16b11dc23c904121e2026c85a45138a26121298cc5850a894c5e32986b8a62b151c3d2865c9e2f022c18f400d9e2e00348d853138422081c1dc828ea4bb11ec92e4fe1955a05e60bc8062801b3c5c00681351fc14c46284850725fd4c3e284846891f723d447d530d8c9e2342985c13523614c263278245046d4c1e3278236a60b04f402b53038f7e15cc29652fb864a1e0a85bc5450a861d8c3d287428f5f1ec497643cf8f5e0f3c4074e6f84e20162006c00d1cdd410e287850d25fd0036006904325f63c5c018807700ae42dc980c15925bf05d4285806300ce11a400b829325be045297fc5bb0b961d0a97ec8050ac94bee78b8fe1027a46c297cc5c903c54bde01888c8a5eb13dc44b516f8c9a45ba979c17500c54bc60d5864f047608dc44b83b909f60d22977c4b7096249f492a4aad80c62ab403252ed87964af214bc29705320c7a975c4b324f94ba60bc817b063d2ab61e88aaca5cf128c8a552e589ee11a2971c00701494ac609c808d02253c5e78b800d208601ac7374171819605c495852e188d2044c96fc7b125794b7627f8540a5b74ac406544cb8996129296cc08f0992129296bc2510cd54b5641689a491b7236c39152d38532019a968c651046d4b3e01f8041063d4b3601b850f0a1a449420f512188f64482230c17308c14b2e04691b50a8e044c0b988e6a59349f423452c7822a4b161e787af25794b0625a9124a57f00640f152bb8e22203a95cc8050b2d4ade25692b692cb04e44b252b781d2029295ac65322f943f62e690fca567173451d52b186620402953c5c3118d4a964618870a54709dc017805ca53b09c402d52458ebe4912947d2150345307e2ea8c1e9b2b49f40d88d94a4ff17545d8442988f61754214527d8cae49e632a8742a4ef1da417f526d8f6e148a931c4230e86195c23452378dde194c2e29236a4bf183c52c525d8ca2234292cc65324ab13fc234524586661e42921c08f094948fe00d81e0819b173451f40c7819a004c06352378b724662918c5bb0b9610442118547245719e423452198a1a1d0a8e6c977052a11fc0b58169242a0f8c1fd82c8a3331a1c3f28d949b2705946c950fb8796239a006c00d21f543f6329826b246143e62778b9ca1ef1a744a5894d117a23d48bc90e9801210b24bdc7df0d0d00364bd800ca12f0cbc3b582fa92eb09c48ce400d801a43f44ba8e6e9b3300dc2e6841e92eb3c5c4ba809b82da25da006ce6f1e2e25d408b91cd1cde3c5c328809b00420034135909703564864028888f118608dc1438fe102ca019a04dcf171b8e026a6cac42308d1026e7378975001a47348748e6f1b2a)) (q (ReplayFast.packedGroup 6 0x4284889517b88aa45ea9efc4a724454f762a986baa7b711148ba53d9801a01bc03c8f23209e4f5601893d4a2330854991510fa21e00340379118a7af00d44b0510fa21e3c8c0188975217e01dc82793d5a4f63fb298dc45526354f4622a93218b86106a88ccf2300f6467413890be8223044408a808d02bd443e88c910f209d44660358e7aa21f39ec03690bf21e71c3421350a1a2324c8485086c10c9a11d473d802100d6413c12893d1127a221c335866d00a216ac3db8117147e10e422790f308f600ec8ba84f70a32443c9e9c5910a894f468c788f127a208dc143933f00ca43cc01c93cca7a323c4004938f0872113c89090f2a643446499082151cf54c862d78263005211d432686c126414f3e21e9120a79b111489053c58c9a1b043354391872243ea8f0d3c523c242729e5c08d02194f2609381251ce54f1e3ce87cea7630eec9d853c58e9a0b8a475c84f067223aa9e1c6a706914f061258eeca2bf193c0d5915f0cd54efe3ac878ca77b1e643ff53bb875a4ee61e58358a76f0f2c35c494f8e22253a9dac7cf123625aa9d9c7e30a894ec63cf87fea74f1d7c9d353af878e101a9d6c33305f54eae060853f2753040c8e053a786661e4a17cc3330ebe0be2457c8af037947963b580c123c910c6128847500a10386070843111ad4e9641e88ea82df20240b78560a7470e6c20453a1835645e29cac4ff27294e7e283855ca73b010c00e539b8cb211a29ccc05f00394e5e173822503b94e562c1856080bb00bc02e5393805e09cc02c405d84e601729c8c33508154d063289340a71f162c245538d8ca206ac124869d12a608da94bd2970a514e2e14a933ea713097c02853878baa2c5a9c2c23d05854e0e07589b8a29b00448a65381803246f421a537f88f64d927a6c47b1e9a4d92606cc0d1046312a9bec69d12a723144a9537b8b3a17a28e3d1c70095058e0088058812302440b1810ea6f30cbc17b537785e207729bac13725294dce0a183f907654dc63e4864d24354dbe19880bf01fd48a614a9228a6db1c1424642f383c2077c0d882f30e854dae13c805aa6d34a14335536788ce19d42a35365807610b29b1c44f09194d862c1848a87db018c0d2803f00820fb29afc6271ead4d760b28962a6af113c20c53558ec612fa9a6c7e10d1d4c761f7822105954bee27f858526394afe0ba811490730d1c41c52238062107a8cbc47b0855464e07390b385c22642858c043086542be19b8406a15b03648a550ab862a0c1408050a980224afa781c01b03c530fe32e84689847190c1164c2182a2031a60ec5390ec61faa5c2c15300b92dd6321845696df44945b0c037083d0dde1bb837d06d62f2a531cb6116c6297c1ae8a6296c72d841b0836716c5185630a8b1b0bfa2c5a5b0ca6116c20dcc5b74b6b99e20b846aa44f185ae0b5427847db84a2093c78144cd8fb6133258ac671162a09341238efc962b093c338c671170a2dac1ae8b748ce319c45b7836916c519c61b1837516c119a610b82151aad0bf605f82fc88bb19a422e86709443051425c80350195286e354843494030b5416d919289e3052c1fc87e30759137e2da842289bb179421b42fd8ed60bf226bc4d709ba137c50184d91415137e27084db1845137626b8c1d140213bc61044d789ae137450d84eb1441137627884ed187d135e26b84dd09be28a2495c9811255299e18187928c17182c58a4a6594ce29943308a68a13b1d3497d495992da256230cc605152d185630b8601185917fe2ff86150c322d2a847c7790eee1ad27e2c03301853c5e04580c29cab10ec21f8e98987730ec72a8441088a3a2a72acc3b2236113473e4c3b887a112c2238e7e986f465c3c28c35986a136c26a8c3a986b30dc2738c3e8f0b13a43c284e1186930a63159078984f00cc06380c505aa3c5a305cc27185218643058b429853309c5a8861318b9309e30a861b0c1e2d0258acb151852309c3088c309853183430b8c28962b2c6458d86091629359e37e8488981f193423c8896925f201491143e9981e40a41f4908f00ee39521f4c92f1ace303c1f48f7d80623bee02c805704da4c026b3cc0f1ace40a2497cc0f205224bc6b3d3551df524be49790aa9acb054c136805a925f35948548d67091e303c8148e5500ee423c38a90b307d23df4073892f0af203ec4cd919d02a60afc84e83dd13f135966078d652051359e60790290b0642a46b2c0791ca9303e9a690a926be42b42c8935f215a4d5c77d8e5500da423c9a690a926ba1c348578715216642c435f83e91efa009c4978d671aca094490d87c1213a052c6078fc4a6bf4d5c77d8e5500da423c9a690a926ba1c54859870d215e42c435f83e91efa009c49787bf04a2486e23a921b00a14d769a690a9091e4d342c590a8a6b70fd4163535982661fd2858c70d0e0242bc32690b0a69b4d5c9a68efaa6af00c402b812f1f890fa61f491a7026a3f129a7c3f9034d0fa677d93571df60fa40968fc487d34d3c1f49357a0524d560358e5487d305b42c58d671aca068c0d08e5500da423c033829107d2227a497c92f26ae40a49aa908f26b23bec7e281171ace35944778165215a018c033812b00820a4c84e889f07ea067a9aace55125e045c0369354a6af4d5c72a5359925e045c8d35357925e045c0359355a34e3bea9a8c16500c524be9a8892f1df5) (q (ReplayFast.packedGroup 6 0x54763d381fb063d54461269510aa37540c0928e36aa3313a42738ba49d871c1c347868924660b2c162865511d63b0c32355178aee15d4723551584de1a3c3f39278a7e713fc0a293f2aa27160c8c1534d84de4d3204ac583012954461248e4aaa1f0924719550d8492408a815c2492055542e2e294d48fa31f443a155098fd21a32a14c70728514d9e3f49366a4cf53b4942943482ef05dc9335455a8aa0032a83c11900a146d609b91b4aa0b1624248494f85aa0b640ee43f787ee253aa81c119023e3832a7cc03f078e53e2a80c1210232384aa7fc3e3058953f610a90f0a9f34cd4a7c52818066521400c803f250153ee1f782c8a9f352d40f154f7819252d616a94b48bc701042f154f58f820f741c454f382ca0452a78c06f195d53be0958ff8a9db1f04a46540d84ce5032a75c06f190548861fa9220a9d31efca4654e7a31214aaa72c7610fd532a66558ca9063d538e32686c10ccd53863bb86ba8037121c38b40158036005406554df85aa0b5c1d454dd8d861934a6dc7c1024a486aa6cc5750db612121e6c3cd09095236361948ca9af049402854d584ce47faa69c90922ee533aa68c3cd00a121963ba877710c951061339440a99f1934362866ca99b1934362866aa433486408a48e791ce4b144314db7825636daa65c4790d8a12123b7c76f0ee21a6aa64c505027e1512a2fc2f128bd4b2e09c850525954b762c192dca98f142ca2354c582724a52a61c06b1cbd5306143947ca97f06a411b54bd824e52ee3df921aa54301c49504a9383620072495c61115251f2e3e5891b06011ffe0fe85ee8afb1ffc495857ca973021c47e54b780de01cc71a4a7782ea29daa5ac32d063d52ce0218435267e07f49f354b1a58a1582359c6ab0d66191aa57d21f08b952b626088f5283952ae031801701860cb40cf54a985d6031aa53d285090952963bd87770ac5528e1439412a943175430f4841908242929acc16526b1527e07780e71f2952762b3855ea937193423d8896a92f193423d88d091ff1b742b9949691fb23f447f52fd82ea4bf2a4cc7b106ad525e1f087bf107552560d885a8a927193c122866ca9234c2c70d525187b6494298cc4ff2631523e3e4948d8c9a19b23dac80b0f69522e0a78546a91321e44b4548782ea258aa32d4650909521616a82d903c5520e16d82d5019233c2a40c15304f9515e2ea945680ab053402a4113826e044aa3fc1510a8551f6327824b22a951ee1e5829aa8af1944a2b547987a60f14430547784b622527cec1751f3951d6122916ca8e7193c8789471916a19baa37c2890d3d40be32686c7205d494612d86dd0f824944336546d91ca251aa35c64f0356225c45581c2a8d3079416e80a8a8cf01dc82854658656241aa31c2e703b9079e10e81e6a8c304f428285468bc7178c10048d991b20c02a2fc08d026e3f12a05c50b2815517603e8e42a8b742dc23453e792c64f9c99f5459850e4cfaa2bc2890d394ac628292b0a8ab047c0928f70a8a70a4c03383c7058d47668ec8119024e3eba8ecd1d91ec948fe009923ea8a30b5416c81e4a89f155c21b44539d86114c2f5544d823e04ac830544b82be502c0ad4179807e05e2a24cc9700d634daa23c175288b01a400b8114a8871ddc3bd816d0ac951061788143287f0fd41d9543d80822ab2a1dc29300cd05a6021896302d22ab2a1cc7790ef6010c21b542d84d61c1c2e28223266a077c16a942ca6cf1a3c9b3868ca86f0494702543588f21b3c2ba848482d70a4c0b58060a86711e423b8e86a85b50b4a18c29105263e3ca17c3fb044e0b2aa16c06500ce0b1401f816b07c550ae13794298fd21a3aa13ce470ade38faa12ce450d9e391aa11c47908ee416aa10c779086d4b460d592d0a83f11e43658484a83b11ec9a4541b83be4d1415b8064a81b0884a06541985b60b5c089463d826618f290cc50f2431505e233868ca82b1dfc27a490f918a243aa09c16d00cd50462ea8f4ca81f452c2b2540d85ce077aa05c08d02293e3e90a8f8ea8131dec06f831ea80f0eac08383b2a66b1de499a54058286227c0cf53ab858a0b1c19a822ea6e31fa40a59200a65f0fbc1654235a2d608d28ffc2f103bd36de1329370981f00a49974b6392c636da1bbc37716c50cae2368c0e81e70cac079504d88f241328f0c32523c139561d293aa82df16340b74615887a39522ffc5ff0c291e160718784a3cb1c541c2512b84d647fa044c2d301111f76239912a8b73059c3ee4397872e4792198c03108310bf619882fc81b3036446b42d18cb216e2167c2cf05a2500e328823aa803141423453ff88a64db29fec32d08154fee363869ca7f3092424053f78b3a18b46eb53f589fe4fce2c38542a6ef00cc9bb400fa396003a452c8a5121d4fc60188054a47704e491d53ef8a064bfa9f6c477087e4d929f5c1670a1604c40874f2384f2016273dcf231cf54fa62c1848ea7cf0f4414d53e5895a14929f1c12f23614f863a888be815f02bc00e53d987c60b2a9eac13d0a0a015c00987f502e64b8288cc02522314e6e3ae878ca22f11c448f91770a4a118c3355113896214bc94850bf88aa413e2e48a3e9fdb1c042464f239e46413c03b90bf25be3fb2850c48f091a4f742a68455273617b2791d0a127aa3c8a887c881009542869ec910f222e01ac036904f217e05b49c7897708aa) (ReplayFast.packedGroup 6 0x1c1c08789908a4b02a4012949f238e03ec21086910f7601ac75e8f370b861c1ca148525001a046c3e2c2e113224b7c0aa47bba93e03ec0358f3305be3b3c09f857e868f108c2c2854110c612c4401874285bf110c01291c71e6e3af479c800d0236098417081d70d7e1c4479e94f50af20f743e088e511be23e44c489fd283a20ec26980aa83af0b8413084210d22043c14189cc821f0bfc3b485248153043c0eb82df1c0e37b471f812708de00ac05486911c7a10ec2b483470f763904a0f890906a6543c02847bb84de38fc71e85690b861c1c9a6950f284a165c5d1434782be0d1a2f4c47b081e194492e869b09ee1fdc6f581750ac90b7e05484210d2203ec0398de91bf637e408e8571087603a416f85e91bfa115c3658a0314121c2c2cb45e98b861c1c9a685971c06120e3678a2685bf37ec6f48df9095a03ec0af8df3133626544cb82e10b2e115c20889910e1614920ebc10f05be37a46f680a908421a4407d8df9087603a40eb826f0fd250a46fe84570baa281c9bd85e90caa1a320ebcde91bda37e4074843b01f602a421086911be60b84ac184570b861c1c0eb8525090627b2292c2f905fe0bdc19786470e520c1c2f841d79be61c1c2f98de91bda37e407d847b03ae1b3c70187df25be49fa0ebc2e1023603a42bb843b114a121451389a113da001c04289070a760be417b88f1142628e419081d708550b7e08780a900e610843488e3d08760b7c13794291c82115c2ea84ff08d21954a8785e917150b7e96f8e1a815302a463e8ded1bd237fc6378c731bf637e42b8811d08da1b14015847b087603a425684851212241c485891f113a23c4481852d0a4a029405584f50f8a1eec3df84f9000e0b7c21691210f06175ca444c7d865611bc23d86c504c601cc7038e3d1c7e10ec1e6c569079a1f72054c0a91bda37fc6fc824b08f611b4362843b0aee121448488bd1bd61414abe497f84c211b4362847b081e10ec2bb88a5090a24248bb9497299e53343cd87c70b5a52e2054c0a9065601cc71e897f0876098c362864d08de00a423d921b00a21edc1a98909090a159ca648e1a92ff045c1a3c57f1c3502a6054832b80e6390a054c4b308de00a423d840f0c9a1b14131921b00a21edc44788872422254419594cd0ede1e6c2d685b1015201cc70340a989ee00a4237805106a6242444589fd0a2201cc71e8c7d1c6e10ec17084852972159c4bf80a8821f10846fb95811d220d1c08752f5a5ea511a3e5c5c3082d043e6fb8e8d08e638ec708802901f63a2c07484ad021e09bc3e58e8f08ae30ec12489d08f9709bc7468e3b1d1615b42e18707269a09242cb89d6868f50ac7484345868a0d1c3e5542ba856384471d84210d2203ec74580e92b0e09bca148e8f08ae1754503937b0bd21954a84542984de170ca145587a5be3892a23d54325a20d0c14394471c4956162eb94b8ab07279417f85cb0ed6105aa15ce3b1c22046421084391c2238ec64b8c9b01f630ec7458e8f01d2170c3838417285612dc258800d05fe49f417089910a7e1a1aac0ce3b1bee3844207847504c6541c443949b09ee38446fb8e3b08ea098ca83888f118655fe712957d82ea55ee0d5947d26960a1c1a19444aaf30d0caa15577827a3892a25c6512a6a11ec207918f112e550c27b8ecf068605d4a259294aadf11ec20786510492014444788871186225caa184f7068655bc71255759e6e471c0778f32aae74dec5c5410f9bee38eca808e11001a057c1709389111627f405480831c4a028e2858175021d003e00780a2aae305d4a05556f811a044aab6c1ab0c9a484445988c30cde070cab5c3692a8555a649e866aaacf1a549b2556580824ba29edc03b08f64f6aa74c47129d1558e2ea86c1088a08542d7937fa16a4dfaab0c26d0276016a8e3c445007608548e39120a8db53d4a36845caabf44848fa866a90730b840d5802b1146226c45988c310d2070c0de947d2806021c04285ad0b62081c108828d10715576094955b8f9214b2aacc59f0cb943a63b282fe929b1c4c24648f58c9a11ec34e894b129a22f447a90e9260d555e93e9508aa0f009ca83462390e6188aaaac46d26d3092c9b448a58aee03a424288a501454da632785af0dae4da4242538980524e22aa9c6bd18954fe632881ab27f155462cf865d0e4e1742aa7cc0b030e28d2aa6c6cb0baa4df24a4c651111e221c46188f112914df6328937d25a1552e30681bc9293252489054a1887a5282aa4c5af1751551e39c87ecaa5716bca9540a38056046c051554596ce2afc0dc8b9e921f243c24240a385c2028aaa1c1ab2805550617081c2a65f09bc997405584da0152a9fc24b21e154f665c8cb7063d54ee1238f14aa731754a9bc77f0d92318aa9ac247001949fe0aa93189bc71b2c93f4ba997522b043028baa9bc337846f1831e92231cac4885533849235a26a4cd491a960c7aa98c657101d54be4a8869aaa5b0454087813125792fce5f98187140d54ae131864d0d82484aa94d16b25a1549e8b5947caa4b1f8ca645523822a043c1c5838f05955486394865caa3f0cdc07e551b8b12460aa81c14305e20ea2259d5032a36381a062c4b3011e0312a1bce1b024238a2618c5ff186230ac3028b18a82b50dc7104a8d8ad65052544ca4f1512181454651ef865e47ba110c22104360c7a8f5c26b23d5))))) (q (q (q (ReplayFast.packedGroup 6 0x12b42798267001a057c3e4899727522692279d14d25e63b3a1fbc0a9010e0fdc2798e3b1c220464747842125e212cc74885ab0d8222423a7c457083116ce360864d0baa11ec447888712a223c434e9121050e00e4712859b82ea01a2292c42125e113ce1fb80a9010e01ac266c42120c606ec479917725e2419432684750d8212cc2d592d68967115c51f43f7810e088c05483f71c76384401b85c923d604640138e910862222c4fe841f1d16129c07480ab05ba38940f1801925e50fde03580a907ee110c82f43f78152021c69b8d3b23d6419412885c9006e3dc401082230966369c07d905f01d60fdc83494dd001a099ca06914d1fc10fde23a8251004211ec1fb945500a2221c478936507ee1c4411185d30c8e1e2c26682870d2a1a6416488471479133623a825128aa0bec02881e3111e06a44619306896711d4128847b081e41843ee888f110e4844478949b29d24d94a0e84f720d2174c2608fab0e22191c0ba855f108a1592230c24f1dc10bce28581750abd02a604384210d2202a425982f300f237a46fe85d50d9610f497880fb1bf2115c2bb80e91406281c504823326f61c5c42a89b9140a184450542f3896602a404384cd05e610ec6fc42f3a3d637fc23686c50b9237a4111847b081e03ec6fc857701d21214484891f261a13dc1798dfb023a12b42968deb0f924bcc2bf8f9d08c237ca179c46d08f6103c362848512124c3427b890b120624344a891770ca2172401b8c7318e231bc63a82230be606dc20f84a7096213cc27a84c1098611a42d68e030a4a08f412781e11be606bca0682f325d21eac2b2452588da1b14a66866d0a4a204c2cd869a8b5b1c442c28a26899b01e4259c0a9010e10843488ded1d6e00dc21f84b31dd6175407d8ee708ae03ac20d937b140d12ce6f6843f006e330465d8cbf197a06dc23d840f084217cc11185c923d63bb4328846d01f63b9c0bc84b3083e12c427f846922961334484890722ee497447893ed283a175c2618525047a093c8a68ee1281a2ab2292c46d0d8a5334336879b0e9e144e43c89330b6513360bc8eb71bda03ac776846d0d8a330465e8691286a121477885670e222d8c2ae8a1f02ea200c26c80970cba28e4549878b2ac912ce23686c508f6103c7748569090a242492e84f71d8a15fc7ce92f302be11861c7914c815301cc05443cd8d8a1b2c75440a9810e1084348806f1902381c63f80370152390c36283cd1c82175421e84611c7e115c20d84190b564dec2588c2b224a1e9438b9319022e2242230c43d0d8a193423d840f04a2049c013846f0fba486c4438353112e242428943cd8d8a19347038027006e31fc640846f08f6103c21082230b92094471e843b068a38fc20f84b1079a545c723848524ce242471b835304ce503402881e1247e045c0d78e1b08c21fd21e6c223079a12cc1fbc26707ed0f367038251068a38fc0138c7f190211bc90d84310f6e221c1a98897121213dc24285670a8a05e45b188d702ea15740aa880304ce0bca1a2c46f079902a606691eb08ad021e04380a92046393c0358ef6815302a471980731bdd02a603780791db9021e0548345010d120e236904d250a53a21a3c50127dd0d1601280fb00f20d140378eb71dce03ac8e38eeb04963bb438385c3048e3b84a14934d1dd23bc42cb856909050d1607d802500de3adc77380eb238e3bac2928eed0e0e170c1a2826f269a27643678ef0868b009475b80eb238e3bac776870708421a44770810f05c20d140af8ee9025226421a2c0eb004a471c7758eed0e0e0b844f686cf1de2170c4f489cd035632ec65f803b081e14443ef89ef0d0e1d3c32a834711e622b445e886b037a550c042820704220d121a3c9ed0d9e3bc46608cbd27da1a544f08585056613341a34525804a3adc07591c71dd610fc01d847b08421b1423685250b5a3ba42568569090a24244859177113a21fca668ec5009606e42bf8117015516b601d843f0d8a11b401280eb197632fc23d87bb1de250d4484890d120e242c8bb895111e221fca6794cd27da507402587bd0f7216b42ec84c50986084439188d50ff60a3449b47bb8fc61614a648ec48a4b11b43628eb70d223b8417092671de2075e388810f13d906ee01d93cc810f06ec7728f710152009401d869120be110c07591c720c654340439061024e12b43ee8887111623c443f89fd283a012c05580a50982080c1708083001a3eac28581751f3a548c2b2834b069e4aea043c1bb015200947b8905f01d6471c83180fb1dca1084348808720ca50a4383800d28aa043c3e24087804a3dc4772803b08f6103c32681d70a4a41a436184750a2234e469a87bb002e21b40288c0f2436484c44380870f7a1ee42d688fd112d21b608b8fab02ea1fd23ddd2f31f5514963f19319027e3eaa0ebc65f004a3dc482f80eb238e418c07d8ee5001a075ca6e871120d10b7e08d82e104c21f04a3641bb8152009407d949f238e14940358ebd1e663cdc79a811d0ada0b7c3dd826f0e0e170c347934d0b2e266c4eb8a23074a06ec4f347bb9e663cd42b68ebd023a527c07d8f3904963cd401291c71e6e1eec38885971e7a266c4eb87bf074e28aa3ddcf330886009401d840f03563b3c28581752af622fc43f886d0096020c101952285bf3af479a811d004a471c79b84210d2200340af82df05c2) (ReplayFast.packedGroup 6 0x17242db85c700e631d46388df91bfe37bc21185770c9a1b142368485121245dc335866704c21edc6f981510a8d03b6044800f084237dc0768e8f035a3a3409082d31d22149472793d7049237dc74684730052014444788c3192e326c988944685a7094436084730b66193409085d508f60144000912111ee2544712869d02ea4ca20d6c421148103b60448df7192e326c007847b081e13ec7468473024203b47278029035a3a442bd95110ca20144447888711864bd20d6c02908e6103c1318051111e221c461949b09ee55fa076cc97193606dc1678e8b01da15b40d68e911b32342c89541ad801a048464a8c9908f61f24712808d0a1605d408a8343258a06b42b288f305a513ee044800f1476170c7488df70b92393c131802908ea16ac25c8c9719361a4425792cb001a290c26fd3892ada223a254d41f12122434483895111e210a426085e881db09441268e9101da0032119d3751bd5075e2e084de819f08cc9bd91bd03c102260eb800f005a39bc02a92f700f24c2c04484431fed022698591a101123ff42388ff881134c2c7df8ffd001a467411e91b1022e4c2c04c85b10f92009401d847b081e06ac6878ff71a2615b42ec852d0a52129c25484ab09f6488c2d5956d11ee21c4a0e842d019e02242eb87228bb3193423d8925123a484446188f10cda24e496845b1a61646847fc41d780f2075a2d6c24722a9126614392d087ef54bc47b41d780d6075c00783f719aa334477b8025093255d42bdc0350b861c1c20f84b52a29144e0a8921709fb48c451d4499801e075c1fb8ef7035600946688cd3199e335401a803b0132103c210800d2a6a13f451d841b27ae107c79a84390e0e129c25a84bd02463ccc93e80ef0ada1a1c3db851308b6149c492891d1242230c478886910fe4b44a0e804b05160a340678499042221ba289cf352896247429644fd804a16ac2e18f37037645cca7e43f7884201ac1fb44f98b9a4f5a1fbc26b19aa33442e68d99096a12f499893d683af01ac00783f703ad12be0a884b9147616dc2e38423262a11a21fbd3751d9d0b3e11185c929a9075e03581d71e723bdc3dc800d049e003c76781750a16502cabd92c5117e52b42b24219866e04020ebc00f03ae01ac0db800d199e334c79c8f35049e1f240918ecf02ea142ca058343258a15842b28567098206b447987b9283906b62388651081e247c8bb88bd24ba14b4336866f269613e427d87550d8206b428941d78842485c51d85c908ad043e016805481db088ca854087929e088c66f407f84461714761403d92ea390a007c087007a003c8ce82711f6609b496f400f807a0fdc007808703ae38cc0d5824b0b5a38cc703802b08da1b1402684210d220a7471b82e1059e16ac2d785b11c82231c21c80fb1c7a499c7238711021e27b403f80ed112625b445b878317b619143198ae917b2176410c41d7801e00f41fb808703ae12bcab1919d04da4b7c7d844af810e003c1fb803d03ae11b42109029037623cc8ce9177047a533424bc5ab0413115c46341d783ae46c48ce826d260246c409e8f5a83af4674104826d03ae3db2167c46d299a22d40e141d7a36209b411e813d01f63e9c21f846d0d8a108434882e11f5a03ac93381d71f6d08268d8919d04da4c048d8813d1f4500f60078087007a01e48ce827104da4b7c716403d895e0fdc007808708f611b403c8663007a38548d8843d26d215c42bd8e12807b021c00783f7095e01e43318f7d0c2a46c412581ab0a2200ac23686c50c9a11ec207813d1c5617542d7932326fa53341098209051a24f48c788f11202225ca0182cf224210a43b787a1007a125c46a84fc8cc701e47be91b1027a3872257c087095e3df22d6c26d233913ce23686c50ae21f24259d4d3090912be0078087095e10ec21f91b1027a389a257c087001e12bc236807909e512be04384af096646c42bdc13d1c0912ce2578087096613ce8d8813d11b638b2259c0872362021c00783f7095e1b143268d6508f604f42798909121a45dc4a8876f096614447108c7712fe389a259c6c51c9612cc72894ed0aee03a472c80fb0b5913ce3628d6508f6108434884850af615dc0c48e5101f639c474f82e103ad12ce1278e4a895f01e400742d3a5e6130401c842a801f021c1fb82d3001e12bc7088f991ef6558c4ba8f9a895f12cc04384af010e0b4c00783f70046039c8d8813d1f7e471c7fd42d3810e467413692df1f55003e0438f7d010e003c8d8813d1ec1003e043800f05a63df2259cf7d010d0b4e16984afaaee46c2169c443236204f47fb400f810e3df41fb80871aca46c48ce88db047a55dc09e800d08421a440738ffd001e13fc2348fbf05c20b4c29f84b701f60bfc4f289ef082219944f442d38662488c31c85b701f6043c32e89ed0f4a198c4f7400f8a2213fc2348fbf001a0b8407380230076046c23d840f08421a440d5800f05a6344c41c80ab094e0cc491186390c5616ac2db80fb1fee043ca35865d13d612bc3cb958487ef4bdc04340a982ea019a043c0a907ee37dc2798f37088a3af477280e70baa021c210869101f6115c503937b096513ce05483f7010e1e6c11185c9147e00dc20f84f304ce13fc767817525e6005c0708115258a15923dcc4431e651e6e05483f71e6a021c8f58f390b923b9475e811d044637dc07380fb1e66)) (q (ReplayFast.packedGroup 6 0xddc4c48a6b06be29b24c4c37106ca29ca153c03305e2079206ac0d501ae018a14fc2a7157e0a7c56842a785420a9c5ae497f8caa16a2082c31926a5036e06d8105016a46424b2c06507a2018a49cc54b08d124ce2e6803703c1128e25180dd012d1e463ae8790924f249c15682a5159d249e56b82a3161921c646a865f0f361cec39682d705aa0fd4438826702961fac1d5491d806e088c2f44915808610d2483c011244d2396325846891ab2354037879b11a231e246ac8d511ca1e6c48191b1025e341403d8c789207331403d8c7091cb25d447248fd81363392472c79b11a232da46ac79b19c646c40978d1c91a3142c45bc2d705b653ca452c215041e3212449c14726d522461218d8090f30b6416d939c90e30b5c16a83f504ce0ea23fac2d705aa09b43fa486d861e0c0c319884704d608c2423c2d905aa17340f148458e5a1d042e484bf24451fd61fa83a88f97090c1248d548f8b090c67147bd8b861a1a3ddc03704ea18ca2ecc2d70bb204ac6778d41256233f21b9c37315bd13ee25c84fa8f730da49a5479b8f360b5c1728c788f3701e467e879785ae0b923b7c03124391d560d587238056550234ec26d02b1199608080c28cc709ac319c2d905aa17340f245e985b20b5497c45d9822e049c6a084b319f916ce22887ca8b630a5432991cc8af704f425944fb829e2802172c50b1f390746191835d05ca074227cca8106d229ca279c13f0965137e678802d290513363a993c689671414a0c44af889611247a044a9a8b24e321a7c5bf0cb9044e046834f02251186091955a835b219c431878b10120c7a02ac00f00aa11840d6808888c3015402181ad00e64bcc6f5442982ea37aa20ec451209d06b603c8055801e015473e896302ea389202ac00f00aa01ac4b181751d9d04e62d185ea81db1e2c1a0408980e637d202ac06b1e49003e007808901da5244076800f005a39bc044930b1f6603b48ce823d001e4c2c0168055011211ec210829d0c9a3eac21f86c508da04e40d6866d0cd61f24119c5ab0ee6231a0d6c46d0d8a48444868fad02e315a42424139a61646847d740ed8112003c210869101da38ec6f68c8118fe04e472081ad046638cc01481711c86144c13793d71c7e4deca87843d0baa11bc5c58de308221c2c33f8b991c8e2ed4826852129a105c621e86cb0baa11bc23d82630b5e533449e8941242223c448a890d085218740b88484846704e40768089001e108420e80ed0112108400781ad0d2200d409c8267019e38ec7208ded04a210f42ea8421232906b604480ed1c7604e4720843d0d9617546f6846f001e11ec21086911c6e118471981ad1c7e04ac11993891c86221c1a988f112124f5c890848526f600e4a13870b25e6056c54b44619c76390421e86cb0baa10840d68e3f0466107627c8e42846711bc23d82651b6e1f2400094cf23ea10b20b8c4d91c7904e604480ed1bda38ec63f8c81001e1a4409c81711c7e11ec1678e33190231fc2bd8e4304c61b14326802908de103c1198909083a10ec71e441d8d8a1214169c5691c7908ce1a9917711a2448c21841718af612ba09cc08901da37b471d846f18fe32040078e370272390c38380350b8628ec20f8e3d1c7e129c25a84bd0ad204ac93e912b0d0e38cc3db9389231614b209cc08901da37b471d846f001e1b14132803502e2172471980291b6e38fc70d84b9027105c6362847b147638fc71e87c9087615a425940ed82e203b40378089001e08cc20e800c8467022483181bb11e622b4010800f084208cc83293d70b561734811821504be43c2119d0632ac6133481140ed82e2022400782d31dda03b411942d39dd606ec47b88731dca1b2c21092f127ae3b742d58215294108ce0448ee102e23bac0dd88f322ee3b94365800f0c9a11b4230866b0cda16ac3e48a3b1dd105c6119806f05a504e6046923b027205c44b242d3811208cc00782d3083b4dd47d542d38ca234ec69b8021006a11ec207800d049a0b4c83285c3083e28ec25a84bd20c2513493e847300a2221c972889685a700341268651004211ec207847505a64184a268db70862223c44388c311e2526c7d584f7011a05d408a905f0686110cab3823885a711d4006824d097228ec96585ab0b92290c26f902284670224772800f08f619441698eed01da08ca169ccc1197a00d420787070b86107c51d8ee7094e12d425e8ee90ad249f4235933684673b8421f847b081e1b14236846104663ba43e494cf127a4844478949b121a507476284f7090a13040ba949c846712e49658ec481db4dd47624089801e022407691a1005a01548ce930b047a38941198e2905a610ec71342d388f613cc7104233805a39bc9858e2c81db022400780ed046610ec0398df8846710e42108df7046630ec7474233806a08cc9908e908467094432692171d1a048423982330b561724727802900a2223c908866f0f9238949ba800c8467485c746812108e600d420e8e8b094e15b4119800d059e393c014956e846711cc64d87c90a5a249c712924b02ea4e24727806725e6088c1488293250103b6044800f01da08cc0398dfd0baa1b2c0d68dfb0ae211ac254423380e611ec1698035081e31d46388dfb0ae211ac1198dff0b861c1c20f84a7096a12f43289338846711ec1698dfb046637cc12784f285a712e451d85ab0b86) (q (ReplayFast.packedGroup 6 0x17f43048b3ea07f0094a394fdd8e2a123a7cdd1a1021e00b47378f9b0ec21d8c9114f9b8f4a1fca2d2c1f90b4a06d27c5c1b907d1169e02c92f7003a01940fb82b5036a123c2d38e6b8a9a11a26c7c14d22b536368e192bd011a143c9704c738ca21b347cd48b5aa7e22d4a3a4a89a6224b22539c4b5097a49e24acd31111911e1e4ac87871f164c2c7ee4a23a62219ec2344a0f8cea11a24accf1312b240fc5078a159b8e157e2c5816d02f2157c03341fb8b1605b49a181fb08fe227a507d1a721a125665078f128cf313fc51d84b914e64b7423487610f4a19e43f6489ba42e28ec0a7923089fb051427e41fb834a018c0338017002207ec01f8c7329ed1e1e735878711362562509c881118d226e44d938f0f0d226e735878711362566868806f14263c4a44dc787089e115450a8f131136437431e8fdc9137431401d90d501d6438c21c80230f0e049c2568fdd02ca019c0318017003207ec44d80ab05ba288c025887d10f60d4c47889589447438c6c68d8f04060854849803703ba078c20890150b9e16fc61492cd24322a2423487b1071e4bb244dc89b239623c4446895983761f7487392b512b128563c38a13806249ec7ee47878f0e3c4c81f8a0f80d639aa3c3d1d52362045c8ce93a3006240fc04c90d501d239ac07d878726c64314221803b27d243742568fdd0276284c8d28a0e942739ec81f90dd21ca1fc43e489ff030205d44d64a0f9cf6008c849827d05c24f4405590e32396443a4dcca131376185c50a4787813203ec735903f21aa03a48ea80311372106420f848714461e1c86e856d095a283a3c3d19d0d0246c46c68d8f02a609f46d385bf084611a4924865b0f0d26e6735903f21aa03a48ea8d8d1b1e26e425884b726c2473451149b9813239ac81f90d501d247548ce81031372288c46387670d0212fc39e91c7893e30fa511d0e7089e115486290e30e3246548e349b9a1aa40fc86e856d094e39ac011809901f603a48ea919d0df21bcc871939b21ca113423889b9118e113c24390c51452288c01d86110b5e012c849887d2726247c2308e7a937310443b38b87141612fc4dc849f0c0a11a43508a06a3ab434481f80791cd547369469254a38f4694849455f891e157c8a58382a2b709e48ad51a780de39aa8c8d1b1233a453e0a3827c92b30944872455f8e72141c63e85608707157c2b1850918f90dfe4ac86ea86fb0b54197831e86db0db427a87bf22010db63e087c3229d0dae1b5836506fe0df453a436b86d629ac1c18bce86d70db41b58a70a2eb0dfc1b68bcaa12308343698b1898d31d348f8909c92df25bc84e4c15903e20845a84371a3aa42421afc35f06f20dc45e74bdb98d631a45ed8c14a2e70c1c18c8100a25716ec93151238e12494a311c62311ed413e8279115841a085c1f4504f9cea083c7254d9f849a413a635c7f718d5303e40f8c0e97b3207c5ec4663806e198a436c03710d913361b484cc8bc7086c6cf421d843a178a888c46d2999441623694cea1df01d495050bd80ea52da85bc2672639114e0fe8452986b1e6ca244169a87205a23c2c7851869427e207925ca09708fc9d047f5828e1fd22f4c0370bd1211e01b88468c6700dc31945d9823e17627f4c50725b1037606e92e69a6f1e6c69b4dc591aa371278fc47b22e939de23390b691f7194447d81ba96631eac234491790e6220a440d33f122a333c24644f5910200c427a904b00ae04bc7f444f589ea2cc485e48819cee13d485e806d1e3d13d6882912b22e643bc8259123001a39dc077803b08864644888806b1e3e467497b823d213e085401291950356012c88a887d11021c044568917091e06fc2b385ab244627dc25384f4a32b00948e35191a24635040065173a24600348b8c44f13c144c625a8b7aa25744ac6e390eea257448c0068e77220a110c2c5941301364e3c2478287222a115435f91110ca2504260fc441183d443e10a910ea24739dc03c806f20963c7c9f18fe8a16311ac2b493e4a15b11fc9a18f8ea0d3103ca4d504f84a2090c85e504da5821062814d227007e0a5437d945329fd201e9138295267e24ec01f82c705921dcc11183e30506231c403862d0d7524ee913847f12753e7639e85d09f3717541448f4c9f3300c49e84f6d87c239ea6f1c025007603bc6b3c04b22e253f26a0c7131a7311542464d358e7a1ca425f4d1da02a4e6c9344cef88aa4892669c4b9006a4d5a667c6a926bd13d627a877f1cf532fe0d081a3066e03fa65dc5d518c53266095938890771b5441d4c95a15a157263ec6ab07a6203a63bc965053531ce1e283d1034931be5ed8c6918772f6c61d4c6b98d631a45ed8c0e98d7206c4108815182d30ee4168c6c97b720cc40f8bda981f206c4098c1297b720a46354bd99026207460246af8d5e07f409c41138a1e044a5d1c5ab2445151e91193f10d0a151a5ccd2230d0e129c9364b5d852a44c256bc59f0ba12b461a19340955b09e45c24a81a64e11a2539c58328fd298e25c93f2948704ec2bf4a41829a469a51ed2f302ea0b94020947b00cd289e32684710d8e51da50fc75d0f25286e1d387f0940b05d42b04a038e024d8a500c33113d749cc92a49e98b12359a4f2ca1b091927864b1848b0aa242c202ec13b00b926460fc85a50bd917ae317878d0f2a1ca418385ea931318dc80a437794c6) (ReplayFast.packedGroup 6 0x463c478875106fe08eca9f8287077207a41098065007244848af8085051d167635f848d08aa39d436086d51cf227dc73d43d1912e24f41e8859925ee392a2ccc97509ea003414e8c8f1916092c3b988c70b5644443358e790d7e1b6c36b8e7b100e39d21e8c89911864cfc143837fa33a4bdc11e91551c950cfe23c84771cf24e2c736432990120f442b041c1838249f43ec85c10d1d0706344868b0b8216d43e841879cd6123a056c0d7015a061c3e487c123424c2c8689010830f00b473791a1261602b406b900d0f86434480d40d7815a00b48d0810f1cde46ac27a80d7030e411a06bc10f2342035c0e08d4122110706087802d067e02b206bc1c1005a043c05691a122e239bc27a832906fe0db406b437f80b208f419f90ed1ce60d5e2208de2867f39bc0c384f486534bdc0c3909a838300b4737810f26164bdc19f802d1cde043c27a80ad0b56468446384552212061e3df80d7a1a239ea056d30b021e350406b8fe725ee043c05680d7005a39bc985833e81af02b46a0930b005a39bc97b91ab01ae3ecc7d185af1f61035e01680591f3602b42d580d700ce0acc2cc817e81af00b405685ab00ae035c2d380b52445035e6a0802d23564bdc087805926163e6c056832906ae153423485530aa216240e080d70b56015c14e847d0082017c0219223017234748d480c1096a1674185830306424a342f7818705760dfc2ed8c5922b9176e1f4901703722d4c5ab881b16b50dfe5ef89ef15da20ec5ea804509c23a620c3c37f13de061c5e9437f8eae0d745e18c13182e306c3048c0f0d2e0dfa2ced3af045e0b222ccd1a924450d5e24783298382035c05685ab1a823e6c0168057261601648d0810f1cde4bdc8d58715057e0af44639223090e46a40608329067e06341ab8e1b031606244ff435786ae3f0c7d185731f950d5e2d782151f66406c1ee8b10867f13d42d78fba8653405c1949049220639d42bc80ef14550ca60c68fb10af240120e0d30b021e05861ab87b3293211a206bc0ad0b5635047cd802d00b24c2c8d580d7244602e48d489f502c2231c5f684870e2a0af45f38d1d15fa2fbc02284ef1c7905867d886090c1a2fbc7c68afc81af02b42d58d411f3600b402c92f7244600b402b91a9018227d45e7818717c60afc15d8bed15fa18347c540b9897a488a056cd411f3600b402b930b00b2043c73792f7053a46ac23e90dd01ae05840c18357015a0afc15982bb17da2efc57e81e903821744392872d097a1d6c5f28bef0c2e0ca44fa90ab066e45cc18f85a1017107060f485990b3e16745f586950c02176c49a89550dd6204468e8bef1062206c5f3893917e102b6985802d021e4bdc7378d411f36437406b816103060d5c0568be283071c9c8e240ad9a8200b497b810f26163e6c86e80d702c2015c8d58181030e062c0c1835113ea2f9c8d480ad0832121c8db9173059216849cc4183821e4c2c7cd90dd01ae46ac555817f2156470a0b0cbe923860d441e189ac81af43746a08f9b005a01648d0810f1cde4bdc0b080d7067e4404884909b0356060c9ab841921da10e42078e7301de0854012803b03824a1a19fc0d7005a39bc08790dd1a823e6c02c930b25ee3f9c19f8183897a060a19fc10f005a4c2c02c823d1a8243747378fe725ee4d5c20c84391c423f8c3a58fba81af00b4737810f09ea43746a08f9b00ae016411e930b23424bdc8d580e3235202b49119357083246dc8b990790b42007406b8101066e0cfc45486bf0e2a1c04243845d1cf624f447889190ae62cec6268c530c0a3f9a48cce73221243b40dd910c91530b2414382951fce22a4739909b21da465488648a988e2193c337893d231e51f47dd45a18b4206d241dcbdf15da185c5ee418d97ae0d746024161a1c643746a08f9b005a015c08b8059047a4c2c73792f702c2129c8d484bd03064014809856d08e2193c45d852c8307060c20885d10b3e123415f817f1cd6122a0c1ca33030e302415f82bb18be2d1430b8c6106721e4a0b0c057022e016411e8e6f24464d5c20c843925ee060c1f48e2b200a404c0d5802501de15b4238864f0cde24f44a08943231e1d44454947d03860a1c1ae806702c206320c1d2f710763f1c7de8e1d1f8211c4327856d0cde24f44a188f1231206ec0c18fc926ca1c0414a89770ba64f74247483b9076401c7138471042a40fa41dc56d0e9638b4238864f0cde250c8c489190a5213dc234859f0ba21c9c32e89f71c620f743bf883a8e97085401280ef29fa22cc441804b00761d2c7fa50e3a1ba35040168059047a4c2c8d092f72016400c7e190e326ae10647f984391c52378e10a8de2a1c73e6c86e90e325ee4c2c8d08fc3005a39bc8068d412016016411e8411097a3fb42e8900f0b3e1b0422e893d231e51f414384690916153403350e3a616468480192231c5246a40778a32a1bb4c2c8d091ab1f5e46ac0168e6f261635047d98f9b00ae045c02c823d08e243947d88fad21c6437429688110efe1b542538d1d0832319c2438c52a1cb11c449292110c9e19ba871c56b21bb43447db50d5804a53f2868c71524a52abea738942935b30240c08aae8e9711c4a3940b981ae02e20bfc17f0302061c4d643298e9601142748328a18b07fc03250938c022d0a62cd09318b22d042fb8b4898b318443028c5886ff0dfc3c150938c2e)))) (q (q (ReplayFast.packedGroup 6 0x482c8fe4c0998121bfc37e8903181e35d43cd93e31a09303e607890300f601dc69b8c31a7c63442607c903192e1e6c9f18c789813303c14e8c09120630c46388071187231fa618c29d00ee01b461c8cbc98130c0c1878c09181e0a741188c31184a317c6308c8900ee323446a829d061a0c0c16a8405191e1bcc6e68d371aba00348d583db19ea0b845704c8f86060c34202873b0e5a0b5c16a87ed191e13d2646c303061e0c341888c8d17d23522646c6f3112634da644c8d5192e1bcc6564c619812303c181830f053a08c46188c2518be1cb43c7830d062231846598ca9190616bc6268b4298c3197c612829d18121cec396830d06060b5c16a807718c232243f68405191a323e13e8670991b197c6ac85af04fa2b02644cc0906061cb43c78c8917d23542644cc25191216bc5f48d2299132d0c3bf8be91a79318603b829d1bba35146308be91b45318632f873b0e5a0d6c3e087ed04fa2b2262fd115061e0c3418183111952083c6414c3186060c3c14e872d0f1e1cfc39d830d062231642e893930fda10146188cad191632cc65487c107b6305c626c77f193930c614e8303061a3164396873f0ba24e4c202873b0fda0c4403b8c31008a085c1548ddd1b4637643e091ad13fd30c614e8303061a0c3c1188c590e5a1cfc2e89393080a1cec3f68311186235246a88d2b0f820f6c5884c31853a0c0c187823118b246ac6188c4c98b31a048ce4c4d853a0c0c396878f0e7e0c343a083110ba237943b791b32726010c6e884bf080a13d48a583db081930c639687410cbe1c8401891b3097e4d5c2af4c25805e5212607cc0f184a3024181872d0f1e1cfc18782d705aa30c462687010dea489c97b8dc31b8a010c11785d11aba17b42d79549042a09b415f8ae715ee00341ae8b08989b309460483030e5a1e3c6c087871aea16d46b884450abe349418183111af246b43bf857901de282c2438a289863303c6128c31120633140358d251873157c2dac44f0b6930c66078701052a3344033816d1869309664b87011909303e60488d50cbe11f4390809b0f35302637d86ef0df2240c6048bf11ae930265f88c9700ee211469b4bf1908a1e6a5f7c025041a22d2422d1ab236646c48ce8845229d2fb616b82db09ee4afc6884903920633145f5cd7500de3212481cbeb00ea240a5f5ccd100da325a5f4c14723612f9621d848495132344682492d8b962a22290c92d0a423c2a5efc24921152b5e3398ad697af00dc20c4aa3902a2a8a5eacbd51df208fc7854bd5848609248464b29a3b22ca47694bcf9e261efc78747338e6612fa594cec5023a3ad21b8c24506e124b60268521206e01ac73147498e9216064968580949f013485e8aa521de530a290c52100ee01c46fd45219dd201b471f451d80de3c2a28dc51d0a42147c28d8a4e8a3b2ca459d851d14b514862908a5097874f0476e4bbf84860dc25a2d00b1daa04847d84aab863650f22becdf11e1a085477941f38f4e01920f8c1f103e601921e0c799078215f2552caa521de42f48194aa59dbe37b403d8ee4950701b47a3491989ca2074541461b93024ec2308cacb0c222eba309c9190c36184c92f461b952a186c5294aa189ea09047874a9f8be617b43074a838f0222e645c93b0923324645414a9983621d0a543c00d02523d82290cb210a422cea52ac607104a204c54f4a4d82d2115a519c1af03c128ae0078e3893eb4cfc4f2c9ad13ca01e402a91d693cb015479d49ad9dde003c771485d8eea1ddc42e4607953a2a8440d8aa48bff181c61885ff0c06186c5a44619935a186452a85fd14ad186630b8618935b296454d86011531181e61885ff18c6181c5a8419d833a04024aad14d00c524d64098b3c923329343088a868c1f30942fcc9190bf2184c3078b4a9233246430186071685246659f861b18b522a655f86111749226640b8b58907731648ae8c5d2126316a403c5210a3e30e205ec04100c50186020829100c102be05e80ae83df07cc0f743bf8f3e260414483be8fb311b4a3247d188aa122a3abc02f00ad1d2e22793570a76122a375c471260516d62da94b28c3b18747e646b18d560a6a34bc4670aca483c35883d30b12203a30ed2f302ea0b94285804100ce51ec1e592bd0bb7196c23445c1891612342c487188b0b1624901445989fe053c51d84b90a8e150ca4585850f4a11622dac04313ca4cfa2d3cda70fd9167e2c184ff02da4fa4a09939516c61db496e459d8ca60a5403385530d7116663c690150eb21a1a1e8c4d91e310dfe948871683df07bc00e40b18162034a19fc15126cd070638181c084271b04a7188130c39035e06b897509e9035e06b864f0cbe0a74006833f08da084c736840f07a213dc01891b125ee1dcc20d84191c961d9c2cc837f050e504c0078e790b3a11a432c85d08b3b0a746478c8b1d961bec2348807251a12c425a849d02b2165c1794599a31e24f42cc4213801a010c9138e790d8a4cfc143846d067e193c8ce92f706fe08f4725918f26fa24f42e9866b122a16bc2288e7481af035c73681e9889e284a06bd1b101ae11c46968e7281af16748ce823d25ee193c32f80d71fda123446383311cf21c4c2d587670ba219ac2cf893d08d213dc83440d78b3a103c97b8e4b01ae383401581ab233a08f4327829d1912323421c84551cea16bc335893d1282) (ReplayFast.packedGroup 6 0x1e1c3c7823104e635540c7948484e716ac30788a5089e05246bc877f1695065e07e81850e1e1e1c2d586bf190a008422a841b006a33c4a5e94db1afa18742798d04831f004414d8064830b16ac18783031b0216bc6aa823118c10536340894e829336242ea8d70828b00bc139945081fb03f41878303046203f40a2863b118e240a0a2c30f0606190c11840fd981203f446a865f0e36240c46a865f17e103f60a080fd192e085c1068dc30bd2357207ec0fd028335d4544879a81fb1c744088c090d7e1cec39682d501fa1e6c46a817d0cbe1c6c2f98145029a0d6c0c281b705c60a140a481410fe6323c1918ad50f92212c42b885b032e063c67b82e115de2bac57289b3154e13bc1e04323991e1e0431c8b1085c70b5c16a8ab515660d741b48ab70f0218e20c2c1850bd235aa0c2c8d508da1e6c3268075051206142f48cc2830b0d6c32f873b0e5a05243f98c8f055e23348bb94770cd6358c2d58c24829b053403d8c8a829b1e6c0a38902828b17cc46a814d0c9e05120a6c2d705aa0dcc8e488570c7205341b4836f148d053616b82d515be0e0452441458be6204416b82d5028a05345788adf1492212c42b885310b62bfc57d8afd15ea1e643a6909d0a3e4ed20a6c1450be61e6c4088c090d7e06141718323029a0ee41dd82af119a22f41938b0f10962d62193d15523c10b8e4088853107e21345898581161d05360a28c090f3606142f988d50cbe204416b82d506460b8c192909d23c225a44b588cf064e2adc58883ad02990c9e4088c090d7e0fe44258da5064e2d6c0a68aca864f0efc8259239055d0b8e4088b0f05c62d5c425897916b226049de432390220b5c16a885710860eb458983230c3625e2171cb0f10a60b8a191c81110ae21543c08d9b160e15a426642e390222c3c52c8b5710b6133428f8b38830b0b5457083f905c505163cd817d18120b5c16a83d7028a2b7c0c283ad05c73694187830d05aa0a2414d8acc830b0ed4408883f109a2bbc575832707be0f920a2c3d70be61e6c0be8811064605141da83e511da23a44b686a7130242740c2883f109a138a0c2c8d508da3024187830d06060c4416b82d5075a369423c8185128a12cc6844185830a1e741a441859316296c5ab902f10aa145459d414d8ea60b8c0db827c828b0f5c2f9879b02fa0c3c186830306220b5c16a8a49028a2bf41d68185029a25120c2c2d70f3605f42f981452401053616b879b0a3e163457a41458646204441f884d076d03f638e881118121afc16b82d51b921c0c6e2871b0c9a17cc0c283d7029a03f40be814506e600341d6883f109a125419184eb076f2bfc57d896f076d13ae19183b507ca23b4474896d13024274271d3b116b1125616b82d515be2bac5778327076e0f7e8fc93b086e70b5c16a83df06c20dca1efc2d705aa291c1ae8a48828b371439d872d022e12540068c8f0fe605140a483de892b045c0a3814307bd03f607e8dbc87bf334467a8027243503f60c28d3707b200341ef83d718121c0c38d85f30e3a204416b82d501fa0eb43f18851109a37042b68ae51672294408e8c68829b06141eb871d05ae0b543db8add001a0eb424a8dbd09d603f607e815309c503f669b872d06061d041888dc109c6053467a80fd097e03a425689ba89d71cb43a084f12416050c6e08cf5095a16345904495892a0612271ccd100e234da24ac3d705ae0b543db8add001a0eb424a81311a2112560c58d36830b3024381871b0be61c7439683030e820c4416b82d509d600343a487b7030a190442b88551b7a2c041d68b0709c613b45818c0f136d06162f98749001a2044396874105ae0b540c28ae115e22c3c3ce8325213a31a44b4896b0132246c26685110c362c4c4248b07092a12fc581418590220b541fc884b10b634dc3cf8ab315ca0e6c0c28a468f3f0b5c3cf8ac716720e6c0c28a588f3f1d4c192909d18d225a44b5898112361e7c55a8aff15ea0e6c3cc8a490a3e1f3a3cfc4cd023a1f1c1cd879f15951f1e52e879f87764ef23a4c81105ae0b543c087491096214c5ad8afd15da2d5c3cf83bb213a4f0c4b447498f02204416b82d515c22bc45888b0f107e427458989690f3e0eec9e144eb98121c0c38d8dc50e3a13ac3a4878190ae213458847498e3a1c0c6e28c090e3613ac1ad85f30e761cb416b82d50c7247245708af116222c3c42887f3107e1d34583853f16262464581463990220b5c16a884b10a62d6c57e8aed16ae160645c909c89d70d6c2f98811061a0c0c16b82d50f921f1c56a884b10ae216c201817d0e9218e42c0836907022bfc57a8afb15e62924275818f07822aa22c0cae515d62b8c27585810f011d260be82d705aa26d45738adf15ca2bac1b78749148e13bc0cb89b2936b05f41b4838115ee2bd457d8a490e92065c27789b495ab0b5c16a8ae106d22bc2381cc091b921c743818ad51b85323e16b82d524ae2b7616b82d506c60dd456f4ad598121c0c39a872d061e0c34181828905362ac456a868115a617dc3c98ad88e3b302439d830f061a0c0c407871d0cbe23546e48d751b9a0a6c1448adb1562357413a8405191e003256dcc090d7e0c3c186828920960a6c5588add231e1a0c4658adb10320aba647c3db159d32361ed83e11a5532262d5830f061a0c0c1888ca90b5e320c630c037290930e646a8d74981f)) (q (ReplayFast.packedGroup 6 0xc34654806b282635120cbc0fd18121cfc39d872d0e824bdc05691b10ba2197491184690a6a12fa0a6c30d0e76302407e83230e2a203c04382b5267e0af415f87350212193435f82d505b605346658c911b7600840cb82671b221f04a6d8db7243633cc6d78a210bb1065e32f873f0e5a17446ad85af042a065c59f8699168d053607e8087056a0c8c032803906061cb438a878f057a0afc60487350212193432f86bf0e7e11ec2ea814d0ba2183c2fc8487224223dc4a8869b0baa0dcc2d7956318b6313465943739ada35843bf8c0c829b04242ea847b01fa021c15a83230e2a4cfc326865f18121afc39f873b029a19742d5846909ee0dcc1df81bb088a23cc47b917712a221cc22e869b102624c2191c0fd010e0ad499f810907ca325c6e18da92ac60c8c6ae847525ee33421f2c0fd010e0ad4a09879a87bf112c21e8c9087770f0466543b780aa34da043d19d061e0c341818311076e021c654806f19bd021e1db879b1b8e03f48ce8109010e31c466581bb2ac623cc6619177029a16ac888408798121cd4084808707760f060378c90877710f48b34087810e115a1dbc0fd233a021c60487350e5a0c0c6e18cd108ea0c8c6d48879267e245401b82b7082a35743c99548864703f464b81090c9a1afc0dd956311e635748bb929b0299021e8ce8c090e6a0424326865f01fa1afc39f873b0e5a0c8c2d585d1006e0b8c4a782030582197423484f7077e0edc04383bb1b650efe3268c7119220eee23a840f293655a21dbc3b7199606ec2ea844521690ede32682d705aa11d4010866b27b6251c9258431022e0ddca6f8d9086e737746598dbb19d2103c23d847511f50c8e181872d01fa1c543c78c090e6a0c3c16a941b045e0dcc1918ddd2a9235b21b9cbab158e2da45d985fb1f150c8e07e830f06060b54a0d822f061a1cec6048715101e0c8c5d78b6d159618447c5432381fa0c3c18182d5283608bc39687150f1e302439a81090c9a197c35f8813103a0c8c64483730c1e121c454437385ae0b541f48cdf004a551490d82e50b16160c5a243238e5a1cec5d68b9f0b061faa0cbc3030e5a1e3c5698bc1178e2f245e2881f0c0a37720c7d1a51ab9061664b870d1959053601b8c61057a5142084cc09195e30240848dc9029a01bc672414d981204246e4879b27c6347a084cc0901fa1c546f3871306061cb43c7830d0e760c44187870d1bc2376c39a86bf0e7e0b6416a8caf0212006c0a6860f0ba24bdc01b8ce503ba106401082671b4a197432787c108d2486c297812b1ba9053660480fd0e1a1c54389810900361cec187830305ae0b5416082bd045e2f5c60e83ab0ce23692084cc09195e03f438a871306061cb43c7830d06220c3c3868de10e6a1afc16c874105aa042410182bd045e4bdc3278ce508ea008401b81e5243a16ac01c866b128221fc24582e308721044025914b0f0a374a084cc0901fa1c546f3830d06220c3c181870d1bc21c4c6ed86bf05b20b5416d8109042a35ac97b8ce5004200dc0ee82671b4a193ca6d87c1243633e409585d914423752084cc0901fa1c546f3871306061cb43c7830d0e76203c6ed870d02120afc55f8acb103a2b1a084cde7061a1cec4078311061e0c0c6f0872d23760ed43db87ed0fd635946728475004204241338d6b0b5e51ca084cabf106a2b1a07ec18f181205346dc80fd02121c146ed87091bce0c0c396878f061a1cec4078735030a0c3c6578231042e11140cb84871ba61dfc5638b5916721a0c40b809c832f183c3408ab8831f0edc99f414d861a3024187818f06060c3407e81090e120dcc20587050e7630244078735030a0c3c118814d18be0efc21c832300b23c8c14d83bb0d0632340cb427380e209ca1dfc18501fa04243828303061e08c40a68c5f061a1c241b9840b0e5a1e3c604873505ae0b541df83c10d0219fc5618ac715720eac33886031b450f0639f830f153e35140388cde877f03f4084870506061cb4384878f0e7e0c3c62c8a9f077e37721b9c0fd06e604221dfc30d0e76302407e81090e12203c382818515b60fa20a6c14d29090eee6ee8dbb18e632ca1dbc30f061a302414d43b5a376027440c8829105e31521b9c7090abd0c9e0368cac84e701dc638410998120614084830d061e0a6c033827306470c8c638807719790c8e036807118fd09ce187830d06060c440b28c7900da54f2084cc090e7e1cec32e8469061a3024187829b00ce01940088057021205b467e8c7900ee06120cbc2d705aa2b3c5788b0b15c22c4c588869906d236920c2c0fd18120dcc0cb8cc50d7e0c3c642818504e61c148d28d8127ce3554452832684e7321460480fd06e6065c66282731aaa36146c4873f061e1dbc8d88043022e17c41918d810e1e11543c383310916129c2b3853b1afa11c43df94e9243e14b2139c73f0e760c3c186802f0536197402b806708d2042468241858b5609cc6c288c708aa0612139c72d061e0c0c3828709234a1cd46c082310f0e1e3c1398d5486e719446c4419781fa32140cb806b1a4a0a1622a938e832f32140cb8c0901fa1afc18783030e6a360411882851aaa229417183279b1235c40a4844526fd0c8eab18d7105c7113c48a42859b12211c6c284750cd624f401b88f110f206ec6b8419781fa3024396830f061a0c0c2d581971b0a1c1438487351b02) (q (ReplayFast.packedGroup 6 0x35d43c3827f2a7e49844598d2511061dbc46380390872012c0778d7881fb06dc39f872d061e0c0c07e8d81045604246c285d10b5e22941258ac0828b1e4c2ff4109836e467466287cb0cbe23546ba8303061e03f41158d81005e1cfc452810915864d8c2f64109805e2b1439683030bfa1e4c56340fd821203f402689028213467466240fd805e34e2043cd2500d63212017c0fd030a063c6c2814d1b02021c11e81091aaa09441278cc50c3a00bc0a2863b129d04260c280fd031e04246c2418f81fa05340c28d810cbe1c1461c4185810e08fc0c7865f11aa06140a683e90e0a35720c7c087048a063c0c2814d01fa021c11e873b0e5a0c3418182d705aa37146ec8d6919c61c3c12984f500b6054c0a387eb08160eaa0c7c18501fa1f2c0434185810e061432f91a511aa063c382824319a1063e0a680fd010e224466f4185810e061412e8326830b0614043823d05b20b540dc863b031e07920dcc087047a0b6416a81dd031f00bc1228ce2830b03f4043823d061e0c0c0c7414d830a03f40a68087047a18cc3e54185829a03f4043818504a236120c2c14d009a021c12e87c4829b17cc0a68185037203f4043823d061e0c0c122818f1aa906e607e8087047a0c3c1818d69031f08c41914185829a021c0c28273048206e40c78cc884e703f466291a51aa906e60a68185031e1eec661418f8be60c0c39687090f1e0c3437980fd061e0a6c11891a51ad635b462f828915b21dfc6b041858cbe23540c78cd0829b03f4043814d0cbe23540dc8185047e35d20dcc0fd010e08fc1238d6e830b05340dc8893030906e607e8087047e33120c2c14d061a1bcc07e8087047a0c3c14d8065030a004402c8cbc830b053437980fd061e0c34043823d05360194008805904e633120a6c0fd010e042411f8d848213092c04340fd810e03f4386814d021206141258ce2830b021c07e870d021206dc13195328213053407e83030e2a0c343868087047a0c3c188818519c632b412684f5021201ac6a4418581fa1c54386873b0e5a06143f58185029a021c11e82bd06460b0407e81b9010e08f416b82d5075214dc07e870d0e021cec39f8c3e830b0534043823d05ae0b5415b832305820eac128818486470b6416a803703b90ade0a682bd010d03f6043873b0e5a0c3c1868303062203f415b865f0e0e1bd438588d50e6a3724407878f1b9a370c6ae8249048e334400687f51b1e325c1178d3719ea03e410a80e71386272c4e38699103e26c415c89b6856f021c04080fd1b8a021c15b82bd84a2330a15bc087049637120a6c081010d04261fa82b681fb24743318dc5029a03f408486ff10e2021c97b806f030b093c66441098e2e04240a6cdc5010e4bdc1288c708213371407e879b0802021c11e830f061a0c0c18882d705aa4bdc037824f19920ea4098953c81fb371404392f704a23342043c0fd010e05346e28663029a021c46a80fd1b8a1c2c6e6870706061cb43c7830d0e7630244078dc30e6a0c8c006826f030a0424187822f1aba08545618acb158e1a6440f8ab105722ada0a6c0fd18121c4c39a82bd05c6053215ec0fd0e260c0c39687150f1e0c3439d8c09101e0c8c043870d09ea37946ec873511aa0614084873f088a17541dd82bf057a099c2e88d690c1e085424391bb169e207c5a543bb97162edc5d98487103a2e82191c0fd010e23540c281090d7e0c3c186830306220c8c1dd814d25ee0efc389870d1bb2338c22285d500d6352432894a31e990efe1dd80fd010e198c6e243bb86b603f404388d5030a0424604873f061e0c0c19185f1029a0eec389870d037237641178d69042a17546478ac3169a0afc56a43bb81fa021c46a818502120c3c1818dc51aba003c3838dc3045e08542ea83bf15850c8e1ad808701fa1cec39682d705aa4cfc15c82b50ce20ddc0dc8dc50e1619d493287ee83731cec396870d0e2a1fb20a6c08711aa03f46d4870d1b69021e0dc832307ca120c1dd80fd010e1c4432f872d0e7612541ad87ed029a06e419183e505ae0b5499f82b9056a2c5224ac48306461e6c0a680fd010e1c4432f84951ab6356499f83f5056a0ada24ac48302120c8c23c81b908721afc24a8d91267e245414385d326f9125624180fd010e06e419183e50f361c4432f83f5056e0ad499f83ba890706e4191843f087632721f2c79b27c60dcc21f8c78864703f4043871302120c8c00783b71b5200c443c432381fa021c389814d1aba1c446e681090cbe1afc19183e500190c8e64b80250c9a0b5416d8c31092a33420dcc0fd0212021c389830d0e763024388880f03720c8c6d4800f090630c4668448381fa021c38986bf02121c44186873b1812203c0a681b90646325c6ae80251b52003c6e6864d05aa0b6c241800d092b536c6db8cf514423702241c0fd010e1c4c0848711061a1cec604880f03720c8c6d4800f0cbe0f961fa82b7077f0ad4a0942b78e761cb416b82d507560ea40a587ea837303f4043830d0e763024388880f0be60b5c16a8451267e245415b82b9056a18bc3138ab916e22d945bb8b93171e2e240dc835d103e47821b9c03127c621e468643238f360c8c659806f19d24f8c69043238f36120c1918ca300de336c9f18d1886471e6c0cbc58702da49020a6c0fd123a021e32f80870646065c0a68cdf01fa0ad4181830f0622) (ReplayFast.packedGroup 6 0xeec7d885af115a467411e90d51c350f0601d8e1a86cf02b41dd8fb106ce10e41a88fa922423ed4380848f0b060efe8ce869d23610eee22a836786ce386a1dbc64d0d821104aaf436786ce25347d84373896e444a1b3c3511f52084c7d180f11f66558c7f68fb486a30d4476280ad089e122c198919d236209b429d815886a3386c0788fb308ea4d8c3808fb50c9a084c7d187131f6216bc35f82630cd625043a890d48427084c7da835114063ea21a8c2131f6a1c0421090bf05c7123c14a847f00ce15349ee84690b4617b2109d0bf0d22084c7d4844f147e0b8c7ab933e842703c47d98fb10d82193434892f71d8a11d46808cfd084211ec2ea83511c3606ec2228f4d11e623dc143803722ee2544439806500ce0adc067869b00821c541b38fb71f4e084c2d5940d25d10d9e97b8ec501e23ecc1ad826517621c547db87c1176a1fc43d285a686a34bdc762823d04ce3e9c0788fb30d8211d470d8021037636dc4798faf22ee4794a768fb681e303c4146c9751d8903c61a88fa3035609241938fb50ca2013470d802522ca1c346808cfb19fe33f422a93631f623ea47d68215081e00ec0dd919511e623e407180f101d6039445688bd1eb600d48aa90d5037a21d4146828b0b560b74041886f1476030c249951502b50d4670d92f71d8a09ac8b291830ace0c9c7da870d1a0233f422a93630b9a36647d88fa90d1e1a24253876303761edc29c927d11e63ebc25a891f08e6476429643278e1a16748c1432388aa106a16cc035083e3fa449642c184a240aa15eca930e8501fe135807e843b0a5410e86fb0446489c03382c900220064a7c42b780ca00fc1629453044109ce13982ab055229fa139ca57055a292a117ca45008a263a115c3390f1d08a619c88590f2107763af93ac820f041c1a841b98f9244120c7c2412681061601893051f5905362538ba282934674a4091b08213054c9b540fd8ca211ec48240f9821203f404380f9005e0c3c18683030622123424784551952162c0358d44821303f404380f9061e0c341818311029204240378ca88213021c0a488d501f2013448e810904c60af2084c08701f224740a494eb010e03e40a4891d02121e6c46a846d029a0b5c16d8165021a019c08b82872a4e01420a4c7971a210516a51947c821300840148c8281fb021c07e809b02120a5407c933f0291042614a802f0e7e17cc18784210bda1aec07c814502120a54017873f0be60c3c21085ed06220c0c080874122961cb43c98067030a123c22b84d6830b00bc9ee41458f3600bc64b848f0aa6019a07ec5f3010e03e4017872d06061cd407e814526c6123c3c98149030a32bc64e85d50372318c364818e83731dfc0c7c5891965061639683030be61e4c08485f30e6a00bc0358d4d0baa1624a9b8d50829332440358d30828b1e6c07c804d076e372207ec0fd010e03e46e381450cbe23548798c971b5237246e081bb08e62fb484f88f2828b021c0a28dc701f200bc21384391b8a11d40a4818529e20f0423a93331e3d061627b88b7029b01bc63c414997da05220a2c5f31b8e1cd407c802f091a05143318dc5029a325c6d48dc9088a17543608c2a829b17cc39a802f0dae0f7c615806f192217546574149992e36a49ed8dc8828b17cc39a802f0e5a0c3c181822f028903f607e8086821301ac69e40fd81f200bc9f480fd1b8e30d207ec02f27d21d04188914b0f1230d207cc0fd01f20c0c187830d06220b5c172953c81f31cb43a0803101f225d405692f700ae04240a0853b097d0506017848e82131cfc396841f083211542e840f9806203e402b812f1a2103e6018919d25ee39bc1368d5d1a2200346e28c971a6e1cec396830306220b542bd930b1b821fcc67a80f90f92039c17089ee81fb03f408483730f35042607e879b1b8e332a07ec0fd002236c43cd40fd85ae03f408482e5196d04263cd919d27c648d48d587f502820424158941282831cec39688d50cbe1fcc01782d51a32340c6848ced05c21f245ee410991aa1e6c36286db1a3e2d7469040fda43a00e43cd92f7123a337c21e88d508da03f446a865f0f361cfc39d84f7013630fa07ecf1f11f9021e0a080fd198a00bc247858b010d03f607e8d55006e0c0c18790bf046252146428d81005e1cb4188848d082235e43c991ad09be03ac4dc84ad27d235f207ec0fd1b0204246ba879b11aa197c0a48845198905260848bea826b31ac6378c1a82130424017848c821303f422a8d8081fb0c3c0db8303045203f4017873f0e5a1d0418885f3114a04242e886850cbe19ec46a8d75026a113c61484111af21e4c8a58b1f0b121e1c3bf8b4b029224e435a41358be61cb439f85d10cbe235418783030452321401782d705aa04d42ff87350d2235e42268ae315e62c6458e8b1b0ea61e741b488250dd21f3448d8956826b1cb453341098be60c3c0db8303045200bc39681090b5e23546ba81350f26182a09ac5f3005e1cfc396830f0606113c3c985ed107504260848d85114a00bc18781b7060608a45a085f3190a03f411e90d51156463c09a827b029a1a1c3258653027245546c48695167d05360178b410e5a0c0c3f0839d0f1e1e1c5848833168504d616a8ae705ae2bdc07e81b704f235bc5b583671a0a04d45294109914a00bc18781b7060608a45a08c85004a03f432f86d70daa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80ca1482c329823ff2042cd151d963ffc689800d1a1e03ac013823d04de3ff423a81ab1b8e3fbc207803b088611ec0df88f311f202144428211009506fe22188a12839021645e930d10d64d2c98387a1010a0ee41a4828b11b1013e08c80f100de16040368fd1024a00341fa80f9084e009c08b804f1fde010c0b4933f02d6489c1438fff0ca2169c7df8249042a06ac8aa88bf0ea206fc0de85af05ba3ff413785988b4f0fd413382e70b31013e22685f300da01bc2c08fd1024a0034075842108ae169c7ff85d5232a3efc133804f2ae628fa2d3c58100da01bc7e88119013603c22cec7e90fc61c622ccc3a9287e1f5c1ac4581884e140e08c859f01e1109e093842700da3f52213c12700de3fe408c80f1084e1c5450a4427823203c4093806f084e3fe2280d3270f7910d6280850316f6105c25b84670846177c2d480190869157e62a8c571052301a2aac5e5292913ce01b84f19b4e1724168841f09db108c92344eb875619c430e44e3888e15a4a0f44dfa622461226bc4210baa4dec6314385865a0cd40f1436d8e120e121a9c275054d0bee3b282fa86270c4c1828230869b4b7c7dd432780220ad40324195832a00341a68e7080ff4ffc03f41959ce206548838d4122e243ac01d9103088a0c9c27a84d721324bdc78c84751e3e13dc360802106da23cc8bb83530862474c03581170f6e146482293d32201135e6a0917121d6440c0ca91072ac613d4193c9751e3201ac8799044832b1c040ca8327052a45ec7f69227091e3c6427a8067220610e40088039015a4bdc02c805703223e4484c823d208a008c10a85af01ce359a1b6d103037645c48754195864e1c04738917b22060db484c8d9d1b360a542478067032a01ac8224195a44e00fc14a9343032a0884164436d89ea11d4010821504c616bc035848f208a16542c88e7b06da51ca1a6c34d00de4cf478c43e7a64e25ea1a6c07920890b065528a4f1e0e01e46f8408b85822f0a00ac2f1006a005406582a726ee023c045912504420f9c1a683a8892b1dac8ef4493848602047764351a87234ca0f4c50708d103c60f480f11f4a090c122823f1d8a0d447d94367889e03320f4c0f11f4a07a49574213896244aa0f4c2131f6203c47d284931c3610e40f48fa906ce31cc7da436786ce3eac018805900ae084c24a8fb30de6194c7918fa724a63eb47d880f11f4a3edc9d185990dc61dfc1ed8c10892b0d9c7d5803100ae01642498fad04263ec40788fa51a0233f432f86d9092a488c1038faf09ae27dc2438fb727361dfc3df856b1436314a26bc3671f563eb40788fa504263ec436c865f091e494c7db939b0efe1efc266cc6709671e9460e449586ce3eac018805904263ec40788fa51c36085c5c3849524a63eb47d88fb7202a126e3bf8b50892b03c410983671f5600c402c8493170e104402b8fb11f4a386c10b8fad090e1bf47db93a3202a1dfc8df8b1f167215544118b58892707a47d4803106ce3eac1098fb1118e0cc42d584a709261afc70d84450076015c2458059022e159c29d86811f5e3ecc88b88f322423ed437e84948927084c7d880f11f4a124c10b8e1a8927231c0f48fa906ce3eac1098fb101e23e9470d844509261b643668fb322d23ed20f4c36703d23eaa24ace1b04263ec47d6844d01e23e9410b8fb727361dfc58d8b87171d124e5c68b871631120e235929909090f962ea828926f90d9e1b38e1a87bf175414488f486cf03c403d8fa4842703c47d282131f46386c85f83668783254c8bc43bb8ec60a3624f84be8427386c0788fa52552084c7d98f9901e20d9c7d2421381e23e941098ec5051a386c1b3843914263ea42218fac851b03c47d28e1b051a0d9e03d8faa851b0a347d48e1b01e23e9410682131d8a00c422a8323083216ac253917b233a46c47da81170d8e11ec245848d0ace14ec387863b0c6e3ebc7db93a316022c6c88b82a3103e252c49b428d9c36084c7628451118e17847da80f11f4a220448a8fab27ee189c848421381e23e940368e1a81e3386c1098ec525ee03c20c2c64f049e2252078c0f11f5606142248fac830b3e8c1098ec501e23eac0c2828d06ce1b143658fb311b63ec21b3c2131d8a00c41b38e6f1f650d9e1098ec5233a03c47d5846d051a084c762823d04da3e9c88c8fb11f5a499c7db8711001e46847d48f5b01f611440758a08851b03c47d582131d8a3ebc1468fb30c9a0d9c11e826d1f4e1f24882893d231e4554143933f001e3ea21b3c213233a3b12146c213051906167d18fb504263b1401880f11f56340467e919d052a39bc8d8826d267e3ecc3278fa71f5211b42078477030a16ac91184a71f5a081c7d781590f9215a405c84b508ca4a3497242078a7614d4444418581e23eac1098ec5006239bc7d98fb5052a4cfc7d48477081e11b48ce826d1f4e06ac3279227007208f48d88025053a33ec67f82071f5e06140a78f5b01d61c8c45588b3231e21a4441947d04760214989804a840f103c7d381ab0c9e009467d8cff0a221f240ac866f28e6026449e820704223eb48c788f110d2225ca3e823b2692126c1dc84c510dd0d468d28fa2842703c40378faa81e303c47d983511f520f041098fa306ce3b14131847507763ec42d78fad076e3ed4171c70105c50d9e1a88fa907820f7c479836687bf084c7d180f11f66) (ReplayFast.packedGroup 6 0x3baa2d3c84f0455167e41e91db060a42922c0c3a70a7915d62388331118e129c2d594af0a55151623d8f5e8a7b14fc8ee4523a39e139c2778b9a8a3f40dc81a85692065146e75c811d1e1514661228ede8927124c81d45178a16281228ac62b26f50f1e1e383c500cd140e1988d3521fd109e29e842688bb1a9499f442790a225ca1fcc53f2381041e1c78106839f073c9bc43ad89fe15121bfc75d04550dc6598931e86a73b440278f6286934b3c03443478d6a07f435c42cf807603ac025423b86e22efc4918efc83f70da452f418383ae4612076c06b01e1032e0b68b6281331f84178827526e500560278e05013238940768a63002a032c0c192611c61060e7168e271c5220442b581831c3a42fc7158d1d0efe1b542c58c4e830738a471687bf1c4e060c69c8e2a830706dc40885f30b5e1dfc36a8d1d18ba319c0c194e4819700540278e0501da298c714812b1c4231ec63c80cb0b9a0a9c0d3c2750d1d032e04c8e25009e381401a93d11c560054713811701da298c714812b1c4238740d391831c3e08b410781fb1c6234743bf80ca83f71f841fc886310ce146c9d3875d0f260eb418291e8834f0264712858b01d9032e14e86e3041e08b45a84015809e381404c8e251c4e00d40768a631c5204ac71080150e1a1c143848e1f1c5638c468e856b0efe032c70e822d04aa083c5638b390d024822065c7051c56389c3848e310efe34743868e1f019a09d424382431749005635f804f1c0a02647128e27006a045c0768a631c5204ac710847318f631e47168251034e387417890bf002a10649ab92690196031c2438e230b56173c2df823b011e0374595845d0e8624f43d282cf18a631042698c3c802b005470f90bf1c5638b412886bf1c4e298c71484bd0b1607ec71786fd1c6234743df856b0efe314c16ec7a50fd507ee85f8e2b05ba28fc21c844f07be388a00aca630e2a00520d3c0ed013238942c581fb036e38b404c8e25009e38140768a631c52069c28f87bf1c621c3c38a8e2b1c3e08b42d7820f05ba2cca0d3c04f1c0a07ec25a84bd094e045c07680991c4a298c714812b1c4238b412886bf1c4e00d423982dd0646106c715844f0b5e388c22e893d12860b3c8c48b9f0a4631241ce84f70f4a1fac0d3883f19290b76208848a83f706dc08b804f1c0a03b404c8e2514c638a40958e211c5a094435f8e27006a11cc20c935724d2121c22a8e230b56060c11d845d127a0b3c0fd87610fd60fe454542cf881e15ac28a8e3129361bf471741fb881e31ec63c8c3d0a2e526c0fd8e2e847738ac71187bf1c621bf4717937b0baa201a076c0991c4a013c08b80ed286d05ae13a955681db03b4702416980e2387a076c4b90129026604c807301e1026604c8e2902563884076816904de109a0b4c0ed013238a40958e21009e381408b816b08fa31ec63c80350b8605a43ea92ff096a023c03a84190196387c1748a4c82d305ac2e1803508fa31e416784190476023c06582e908ae05a421342cf82d612d411dcc7b0b9631e493e92ff08d21ecc1d783f5084d05ae63d8c7902d6505c2348d0b24d105ae93484270fc21f541fa809b0476387417893452a0605ac1ac423b9c5e194471886cf08f20fd42b7846f036e09240d5823b033f05b40cf423b87ea31e417e80f7075205a471383431c4608ec21d890e854f1f543f38d990b9a12d454c835281db31ec63c8e2d054e01d470f80ed0d8a3b2c71740ed813238a40958e2100ea387c153804f1c0a38b41678e1d01da38c42b787bf05ba389a076c0991c5204ac71080751c3e0a9c0278e0501da389c04c8e290256388403a8e1f054e013c7028e2d059e38742b482dd0a3231ec63c8ecb1c5e11e40b48e23081e10ec3ec40ed87ea0ba407b822701d90b762378c7b18f2474c49e9211231e2434765947d1c5e0a1ca65933f0a050a9e08b804f1c0a0264714812b1c4238b41288e2b05ba0a9c1a38e1d084e005663d8c7907ea099ca209503002a1ea425e87ea868f1b5c1a342a79c561b5c12882a71c3a0d1e2d7845d028b24f48c78144854f0a9c1338426854f109c178937307f2540c3d48c7b18f2005425a87d3224a06c415342dd813238a40958e21009e381408b87b70f7e38c416e823d04c64dcc1788e1c85bb1efc71887b71c560b742d78e1d2882109a16ec347127a25048c78751084e0fe4a208e1d0052193c0d5823b03860d0c16e83ac868f38ac36b846f22d902660278a631c09013e08b8099023203c40278349068e5054712837f084e48043db87e90fc638c471686db18f631e47658dc72866389c2ba8e2d08de474c90885808b33313c6288829180116064868dc7090a140e21d8e2286ff013c1a48099282a0d1c08c80f1022e4dc41bf442780ea387a1bfc4ff1c5a38949fa84b7096238ac71386d718f631e42138e31273615d43bf858706fe313a213c59327650fde484917723a50ee680a939b083d0d1e09383468693049c2818347809e38a2145c5ef20f64312027c11901e2109c2cf804e842317541fb81ba809f013c0378ff6837f108ca2d4085868e505a027c42700de04640788125022e01b407c85811a2a00347e8804f1ff602147df82670446488414982910b4e172490a8954810b34547658fff001a02140df8dc71fdd06fe1fa80eb004e00ec22181bf11e623e445e88850096)) (q (ReplayFast.packedGroup 6 0x2206137935a843f087c11387a090eb021423448718ed612fa437c419083612dc2db84ec901b156c27884568d73203435c486b8bba19642d4486989fe48b44f5461b8ae202020e2c02b0252094c170861b04a60b840e247698ed2488a433d4a9184d21963e48e7a8ffb1bfc85d47f584ea47fa3a3c0bd28f50176717805d1cf1075e0738ebe8307194c3778183230a423c3fe81d70fe902863a380a0907320e43c383dd0c39218e19682f690b7193c12788598f9200c4198841b094e16ac45d8460837309840dc4857852a1f1a427c56128121572425cb7b1093488c05c9206908f003c8a9484184e2058a41ec2e1095a20f241fc2e1000520f6074800290730f647b64829a11e460423447f58fd21a1a1fbc46f29b21f041fb408181021f543fa481fa57215920ffc2830f364ba2040c7f5010211f40ff42a784ea0a9c34647f58f961fd2263c64f28fa49c4263418582e24a140c2480784820a2432890f68ffb1bbc8c281d704f623223fac47d1549131e23686d7098d1d56aa58754894b193c12384a48fd712dc2e392228fcf0a2400293088faf10ec0b847cb81021f2c23e87d503fd1f2e8d887e70f9603c417281750bb64b4c95e47cba362467401887eb2846020471a8e451c721b7c3fa8e410fae38d436f865f01e204ec13e923d0f9610e40b88e3c8feb091421e83de8fd7467411e80312846020471a8e451c72390c36991a51c66412c1f288c31c8224342e1841b1c7a10e40b887d78f5238fa0b8c46b02e11f2e4849177030a03c402e8e368f37089ca7d408188fa0204552806f0fad156e6d3841b083216fc27644a5a8e21d52232c92107fb27f400143eb852a1bec2db85c724521aec211928d0ab61292040c7d30102197c8ce91b10fd61f2c03d808108fa46c408b919d047a349c1f5843f0f364e4c30e83fd20721b5c23282070a3f115c19844658c9e11f428f878087fb020403d87cb0c9e4e4c30e91b1022e467411e80311a4e11b41f58477087e103c3cd85c9083e129c103878107fa1f2433684650db613dc0bc878701e2235c97e47eb84fa1f9e09d80f08a3f147c336408180de11f40408aa51dda26b43f0c29500ce1bd414a87d9a62e194c2ac8468810302043e9c74101e1020604087d300f61e6c23e8d272076461401880f10a1a143c97f89608fa701bc23e87d3154a1f5e3ea89ac8fa701ec04087d30fab1c8c4bb47d3a0761bbc8c2865324b200c42e187bd083e127c3b187cf86a212fa040c7cb01021f364ba90828f9728f407847c78ef253820b1c163244d1f161368b848307194c38385b1211e17740c147b9848e1d5215dc2bb23d51e86974834884d309a414a82b68f3f13fc69446458b9a1a3a1fec47d0a3d0fae1f590570f3e19141fe902100de3b8c9138011223239bc82c466f89be48ca1f5c66f07d5060e3298183233119be3cf86451a661e6c3d09059205225dc913823d04da004432791b1022e414c224866f0f534c14078466fa0a6410423f829520b21bec699879b20aa15a433686db20ba24ec164822725d119b63e4846d0cda2df4a5341c38cde1ee40e147a18f3e1914699879b04e240a23cfc6450102416a391c17501e11a7e110946287fb0ff4322c07b20610ff697b83eb80de3b8a15dc26b0b9a4f5c1118ec2810311f4007879f01024bdc810408188fa003c04090570f3e44644ba9058810311f400780810f3e467497b827104da408482c9041004a0fac2d588c708720aea1f5c1ab222225043a887231ede0d4698580f0857711f4007919d04e24164362846d04da410497b902123621a7c23c88c72446414c385905d0e220d4410182bb0c8a0fac48484850ace15a4433853f20a90fae0d59177115a22f4882956b03790d4623e800f0e16417438883510f360b241fe83eb259e11f4007870b20ba1c4416483fd06a21e6c7f0408181021e7e348847d00de26b234fd19d08fa003c328829503fe508c143823d056a0acc03789ad04d209c4136902120b24104968846d0d8a463c45e893d129646c488894ed220a061434f85ab20ba1edc82a87f7244614ec43141ff94563912055c1e103be06c43b58742814f04b49e540038156000c05341f983f207fc00e479da3f603c23ccc47527891a5683780e71f3d0e5e1cb8860851f01dc82b41ed83da1a54147478f874e25ca201c30b062e100a3c2c24d0c391e0681b80791cc51d7e18483190461037e8a580df0ac11d4e63b80648e9b119c80f46b187a61ac2271c46b09c50616238818481fb103c07e4749888a31ca0cec33703390de61bc91748e07208438146a7804e1a9a3a0d56125bd109e1d384268bc701042f1473f832a42e22d3c7590b4d1cee1e488408e6b092c41c41ad90ca06b238ec24b2af51c6e07b94aa8e2f009ca5e470b88da499a382c04125011c0e35f8c3a8dd3047495b446188e2118202ac17d00a91a9e13294dc8d3b11c4a3b469b8c824e6a33fc64503c50e661cc918c8cc701dc778464380e201b4723463980e21e1a319c76b05fd18be03b87868c37002c0de44e789ce13a459c461180da1e1a2edc5090bb5076612594728397072c0ec801c8c170c248fb44f989f20d741ba8a748c0b14148c246038e56551a2ffc1310afd059e09881670ff917e638492608bd301dc77545df8dc21e1a2ecc06d21910d1e1a390790d69174603780791b62) (ReplayFast.packedGroup 6 0xb6e04d82b780e6020211ac0c71bea087403d8f04843b026c0cfc0790101060e79b8f330efe3cf2096c12d1dea093484a412d849254ea086c6e50bbd03d6329908f08d2137c37040c78ca6031c07a91a512f20a7437a826b052a03e484782b681eb496407a86530842060c063810d12f204b410e80771936325c8ce82792362067c0ac84df27ad067e64d8c97033d08760788d371a76067e018842105b504b67e88d77010e00c416d410d830611fc21085b1244e004483c896081eb031c210808100fa01e407a8e49018e25e48c284f70842020403e80790306399421e865f11aa11dc32991b1233a496408b82791cc618742b8819f0f0e1bc44058e6308d6187408b84f7190e197c46a8e0b02b2410c9118b99094e171207ac0c70842020403c807300fa197c46a847708fe060c32986f50b62489c420908f0ba641e42f68011007237f439e8729087a10b447988ad1bfa37bc23493d70836107c34395151bd21dcc29982ff02be046c170821d14dd00ce01982f1028603d478b40c7818e060c29240c7813611fc9a181830842194c234812d112604340a1822d27ae240c2dd9079046a3e3c44f83f105d20d040638d0727361eb445c4235846a15bc2878c86821b04b444986530136060c2108903021a08d42868ecf021a194c09688930306026c2108903046a14344a98fd0846b33546bb806d1935043604d812d112625a40868957112625b2086c09b025a224c48181830842194c30281650262019c0318287002e04341a1850d046a15be03d807518e908d611a850f80de331a286c16500c6004416dc91b12c108d66f88e631c9209243ee81ab046904b604d934305b646ac096895526860b6c096809b235625ba096c12d1b1a253216dc2db27c614347df809b03060b6c9f1850d001a38940128fd11ff611148d98ff911da00c4287891d10fa0b3c2b743db87b60aba2b7d3e31fed143e9f18f608a1b0b6c9f1809b0a1a01ec7dc809b0a1a01ec16d93e30306143c10a8fd68a1f143404d807b0c3a0b6c8ce823d2362045c8d9865308d213dc28782e1004a4f8c0d58fd5037a22c48c490b11fa5143e04d93e31eb9143632f88d508ee0b6c8d88117233a46cc04d8183045a194c23484f70a1a18744878e731cea10f4372850f1cf6219c2b7868127be120a287c18308421bc422b8b188a1b46cc01893e30a1a387470284771c5238ac21e820f0dca247448481711c4d14369f18e1e85b7026c0c189030a1a0b6c302895485b7060c476800d05b6143c844806d1ded143e006818311da0b6c2ec827b120608b43298469004a1d5403688db12a233541708ab30a1e3b3a3aac00d1e0e3e04124875485b737dc72f8e4f1c223a3412a82db0eab0b840d588af0fb914363aa850d0c0a25ba3aac61d00f601d46f9450d92d209ec116865308d2143403d806f198e3bcc2be82e1048e3b24559850fa0860bfc3b294168a1b14346f780751c9114364b4827b045a14348f6815d0a1e01d41298a450d1b23a46fe450f92d637c2286c65308d20594287850d00c6004434692ff18ea01d464346e18a0e107c9aa86868b8b120c49288b3043b06ac12382e100561d520cfc46b0f864a5c2b786e10909060e0cf91a50b8a060c10e89788307067c16891a50dde194ca16908f1206060c1dd45d98bb23cd21ddc9450775067e0cf87cb852a019c37787d8833f067c4bc87cb11fb00c479147cb833e25e437784210ca624fc3e5807d00f2461492c8e1f261623f249fc653033e25e449f930b0dde4f5447e9184927f3f440cf893e92f701dc0784979949e2a94160807700fa37da0cfc979235625e4377865312064d0c23f908f113e3e3c4bd83f10286067a4bcc97927c625e40b28063002e4fac4bdc27b23a125a64b4807b00ea37a24bcc6ef12f24614329925911f925e64aa896f92ae25b6764896b80de387a4b4ce0b00de3ae24abc07b00ea37aa4aacfd11d9e254e0368e2492a338440368ebc929f01f40404665806a248a16dc029004e3dea16ac2db05aa0c441818664830748dc0c14929925249a24a6c165014d25163de8d9912531e9468348298bb620a247ec5c32446127c2e187bd26aa488a1ddc4690f7a0eec6cc480ba7ae16ec01a8653211e0d1c4058d070e9d1a3632991e70d121a3437888fc9247341c20f492187c215cc60048cf8ebe0c4c46748e991d2083c6f7491d913a22b40e2491ba08611a2487d04f0c3923b6476890f1d1d219e329908f09be2412059c56d01de27e2057c1b100661c1454981e3015e02cc05b88669233295c529860914b1243e4768e5f041e393a482d2230d0e1d8c47ec7a50fdd23ee40285890ac123b688a90cb042a4222474d1150af919be2d887790cdd236e329823d11b61bcc8bf908f047e330c26f48db847e3bda46ccd352445233e1be81e489e31bec278480d806e203245dce0d0256384a278c29d01f200dc11185c9266a13c20d3c5cd034d1e161218784869354741a440bf817e078a0fcc1f90be10a9e6cc84bd096a49f42e682a6834f1fa40d344bb89764baa45cc6530de21ad245bc80b125122ae2588d988027004c78148a98cae4c3a452c65529292286328946e912f1e2446b92fa912313fc04d9413032e11a414995308f5713fc04d81790f12065c3d58468911316341f647aba2961eac9964883853a03e47ac8ceb1d95))) (q (q (ReplayFast.packedGroup 6 0x50140758eba80c301bc23e8061001e04b4302803125ee25d48d593e300ae13d408b9413050e19448038fc71ece16b425680eb05c20ff2302c12d08fa003c34885110c0a1c1c2e1816d00c6504c0bc88a9017a0044149841f11ae032c233850711921ef415891dd26aa4cd42c68903913e0fb2065c16d019615942c6880e8c0b11f4007941305263b5c224c16d00c6005c0bc850b05ca54b496287390c0904b623e800f17d204b438385c304de2324a29942f28861662096c47d001e05b4031801727d63b5a030c06f033e240c23588e91e5a3c9c383942d08923bd40968ecd02ca018447388c3121a50d479884010b1a504c0bc82e521f606b2481c19f17d23cb46668707110309bca18888091d325d49f18ff491cf194499491548a07140c46348bb9e4e3c54224818491073bd49f18fbc8f9b220c45d88e70f9a01bc03c8eef25ee16948168451223241fa3e6c06f00f21f322d2c915008600c497b833100ae169443889628f9b1f3477748e79106067a45dc29511064cfc0cf488381f2026c03788bb1b8e220c5f492f723564f8c8d881171f923fac7b4941305c20a1c804947d095a03ac1fec3fd117d220e6738f2f08ee10fca098db105263d1400b859907f623a479081851db21afc36b86db05ca3d44441858d11cd23a69f58ed891b70aec97848bb80de22ec80c89751db122ee9f181651eaa4bcca0988a90a16005c149952c895f12bc7a081851e3922e66cc85cd14e5119608e846508c122ce03c80f0916309c4737805b005a0562457c44b115b1b5c24248a78d8a36da3d9c7b308d1229612c825b1e71044628581109137083c2d7802b22aa4f84a9f487181b600722abc4ad0aad219e3e485690909217e3e087c321b11c8624e85408e3f1c8405b871e908345dca49448588da19b45be8463252e121235ac47717c9155e09387bf0fba1c5c446846329cd10ce21993810aad164e014825500a10ffe0978fd8844b46ac8d88be923224d0c23f85c924461ccc08191c1215a0c241ff878b044a217c35a86b30322019a0d0c0ef026740d473080e71f05034e2c988ef026605949ac81a103460ffc0694819804e535a405c6c11b6d201670b8e9b01d2390a3ecc0eb1ee91cce39287328f9746cc4a74483918e488c253843909051a3688a868c8f77488c3dac72b1f391eb623a84711e691df62ea8b488ee711a435784368edf14ec8d84755823642ca39bc0e9293e3a2a2aad28d0aa91ca69d391b903c51c0e21c91208ddf11041ef46e7806e1e943f991c11b411ae614e80f904d6369c2e688ab24f110d621a85b3950216ca322cbbb10262ee22f8c5cb0d0d16661878f8e86eb0dd4039806f1c890dd61ba8eee8abf102441c8c0086eb01e47004365961a30545aa410d821a0d941ba90ca8a47148c2cc45258caa17c21bac6d1228d0bee185837505f64d121ddc26b0c890d9636486e3219d0436373810d0d9e4382168c52508d1071e9cd8d9881eb0a6435c40c783ce00fc0e340b78abe1bbc07a82d10ca60d9432f80c7016e423c92c83ba8a1b526428646f5a79222ea378c6cd28ad084623d82108d5305b439143df848a0f7a1f2c23f07c916c680a85b0854f1eec15344c78496131a167c443059d0c3e18786a88763196c1d840938a0e024a372c5bd11491aae35186ab0dc3156403346b590ba4a0a26bc69109ad0f7e36383de87cb1b341f2443588a210d2167c023059d1aa618c8aaa89971df452a40938126132a338c7290e6e1fba337c30b063608c205bc8d51b51004e00980b710e1185e04090508c0b05b4a0745df80263f122afc36508ae157a2ecc439019917163bf8c168b63257c8cf81de8b33275ca8c8b968a6720ac299436581ea46941b2456f86ee1872092c12500190d961b283f08abf033407a455789460072299c831106e305a286d2c5276e470a27dc59909f6314c4198c0489f720b44158825180513e627c8a6b14e20d8c53644dd813a24d459c4369974e2d9c1b48b72876314243da43798abe2f64629881918050dd63bd9420831b0dd40c68be686eb0de41ba836917c10de65e6836317a10dae1b5800c824b049479a81291d79049609581251f2d0daea778ece86cb43f407a41fb86d629a40fd8a6086bf24641af861712550d7e54d860d152906f60de867106f22f4c1b28be2826b31ac09a8bdb0e06209460c41bd87ae0d7c33840f589ba031c07a8fef09ba031c07a81bd1082430473e93e328cd03d692c80f4875f0ec41d7832d114d10b627d889a81eb14340de91850ca6010ca1c876f01ea137c216890489bb496426e45258f664af207ad439037a461428385db0ca61bc440286b500624bfc2f2884901e9143647e81bc89bb13740de80c710824ad47e7807b1c4513760de91850cbe235432980432872258c216855709ba00c426f850d01e9143e2878b06885b010c99f852512c508d688a9038837b08d40de8ef71c9e10b40369088885b08d40de80c72716428a0dec42d046a031c7928e7d0a661f2c11a80c7085a39f479281bd0a6701b486041bd846a031c2168f25037a496488e41bd818e36a40de800d04de19ba0dec249035611cc73e911f042a00940958051111e22cc87881bd0b560b849eb8f928a4b1aa4a27450f9676206459e450d92521a1a11ac235085b010c91383f19b8e25e211ac23505b601bc06380751cb9) (ReplayFast.packedGroup 6 0x10a603c9027223241d217dd1b3033d0876322881510362ef2045c08b271608720a3c14b07ea161c545408b80c2022c0a382fb033e0ffe0bc889711210bee0cf87ab028d0b460b288e6828f01bc23e8f291e96003c6d89413002e0a4c1968ed2811701840a3808b01f20bec03784ff08d2371ca1c82d1078b4c9c32a84ff2872010c99f89630d5e10dc264855124c61f942a042fb80de50e421a8dc705a1022e0a380f9011601bc17d434582ea369c01b84ff1b8e50e402184c90aa210bc25183370bc62a4c20892e9037e50340aa42fb89fe11a46e3804308fa0bec21b86af13e90bee6e3847d05f600dc27f84692872010c26489f525e63f8410f86af122a0cdc25c84110946503454981551ced0cde5b787a50a810bee6e3804300f2174488c8edc8117371c228841d00de0dd448a85d30cbe11f423c80550d8a3b74045945926f9051e0378dc700f23ba2070d2b304d6173435c82fb0775018603080e1028e387c112c17505ca290c03383cb0465051e0708061028e387c23e8979268605944b18344828f01840708a3d1c3d0386030844b01c20f1419b843f00f202041ff91b1028e18743e4812f022e467411e847d016e144407c8fd30ad2219c45786bf0db63f5c112878687ff46c423e80b707fd0cde19b819e878b11f44bc806f1d924d0c0b2834580c6005c196d3eb089103fe46b8b6e81c3112c030832d00f246748d88081047a045c0a393e30c3a0cdc21f80e11fb63f4c7ec86c510cd038623b91b127c646ac08b919d01f23f6c7e98569282605e46d8816d00820a6c18b8305078a0f4c51180ff118e488c0d280e10b1a15943c384f70d9e120a19bd3e31f9d0cb60378ec908fa25e416dc16528261d1c17241b58062015c23f9393036a007404b80db0f750b4e5b79125097a155468341b5836a168446c42b78ec249a210fc963267e010c2a685510ee506860d0813301d63daa0a2c31324d5032e09a878680c3144423e80f900c20b4c065919d006225d411e826d00ae035c08b82b705b6003c30d8345052a25dc913847f002e00643a083bf02f6176c21486fb0f8e1e8410f82c9066e0cb406481450b6e21aa214c6151c5a1f244568e2a868b1d0471742db856e026c9f18477233a09b406b823d12ea11ac71685031c5d0ade0188057022e467413680d7047a25d42358c931d0a193c15b80810c36216c21c866d0d7e1b1436b86db1d0e3a0c31a8e88856f4f8c71140cb8196026c0408073052a10a403340cb856e11f4065800f06e9032e15b82db0bfe37ac71780f90196504c6d881790526004400c8039068a099c3de84f728861a7c2cc47bd88d6427c47993cf04ce31ec71593970b310d16a098293050e05b405e83f508ee1ef427b94431c3a389c716940504c610ec36283451c091ef623b840f08d64fe470e40cb88fa09bca098db11152236c143829300221ef42e18707083e106c46480e101951ef623b8e1d1c560924aa642db856e0b6c7108deb08ee11ac3de8e2f1c5a0944281c6c50a061f5c71347bd9bd611f4a09828711b638bc00a846b2a223874a9493888f6705946c98d9712990b6ea09829308910ade6fa82db1c4637d43d985ff056d1ece7438df508fa39b43d98e8500aa229c04080272676383a3d9cdf51cda04ac743846b08fa01cc04081650f62236c72647b1849a4e248b588e68d2b15a46fc44858d6a37e2169c06100861a548ce80310b4a25d4913823d04da015c21c84511b8e035c08b82d30e8238b43e48485079a1b5c7554695a716371ca4386948e4701546f6469586ea11f402a80f08c0b1444a8081271c0d111e7138e2b0dae111c4338e208ae311ac7108503921245dca478e2c85a715c4169406180c21f3227ac7b10f6501862258060895f1a5407787d8889701e41fec9631b8e1c8a1a6c3770cfa13e2168c0791dd908ce95e87b105a106e6081865c828b12d4425412d896a3fa2030c19f028a10fc09680f903720182096c23308fa03e403086c50c9a01bc23c8055010204b41a6843f0076504c14385450baa12ba1a6c6c508f222ea096c47d01f2018402a808104661b14326806f025a00ec21f816d00c6504c00b828727d615142ea8ed4825b11f402a808100de04b2119c47d01f20184119800f087e0ff40dcd19d047a4f8c5f492f70d8a11e4a09828703720d340c28fc083734b4493881b887fb08cc01d843f01f20184037844b07f9138e3df886487fb11f400786c50c9a11e4a098287052605b403185450892004400c85d307fa3b1c2e48223229a078c15a8647266a0ccc2cc444b846603e4030806f087e11f400786c508f205b40319413002e0a1c9f583fd1d8e1724111826722990ff6a3e88c3121a05c47684233833e051607c806f00c20ff48ce826d047a4bdc441814503731b14326846b08fa19ac0dc823287fb1b1423c88bb08fa0154040812d82da018c00b93eb1d990186288847d00c204b400783fd25ee25d48d584570a050ff6096806100de112c21f847d001e1944a098287052611241fe444b88fa003c21f865102da018ca098017050e4fac1feced50d965042096c12d11d2067a096c06100de3cb40cf806f1e5611f422b8f27019a138c77a8909117a04b478a8651294616b2096c06f1e56112c79384e3121621fc23e8457019a3bd410a802507ea33340b68063282602f401c82930096)) (q (ReplayFast.packedGroup 6 0x1ec9f58dea809301ec0e2803d0f96012403e80d70101012602e8053007a071403e80810092159c0b68db10082504c0bc865f17d2467414e94a504fa0a6c18683d301fd012601e81c500fa02048d8812f0f9601ec714804900bb071401e807d0102014c32f8be9236204bc08b919d047a1f2c03d829d02e2111a024c1c5007a01f404081e708fa014c36f865f17d201248d8812f233a08f43e5807b053a09f402e8e2881ff15842b1850701fd0176029807b0cbe00f436f846d1c4e1ad421d8571030a01720f3c1c5007a01f404091b1025e01ec71141c5807a01f41fe40ff8a1203fa0d6c91508663d5c2cd41038206471c25f4171a68605e40b680671b6246ac8c888450b92488c46b8733052e079c85483330ed61acc098c4bf093e1592029c07b026200f4029807d010201d46ff93e31c5904c603d8053007a11f405b9433026201f40408171234a07140d691b1025e38bc8d8812f007a38741f28e2a838b014c01e87cb02e106b6029803d00fa02040b8847d016e01ec8d885c3025e38a40d6803d0da638ba0d6c17100a600f403e80812362045c018841f00f611f405b9433053a504c0bc816d017a0a6c46b83d30ac615942b384f7090505c603d803d00a601f40b8808083131a045a44171807a0a7423e8075016e0b6c6f541318262469403d8053026200c401e847d016e3a1c3698c93053a39340b88e83045a083c0c48e81085a2ab41048e0f1cda10bc170825315d21a045594189807a014c03d81711d06083c098803108fa02dc743904b117e01f44fe87511e46020473691ab038a383a0b8c07b00a604c401e81710f963a020b8c07b00a604c473f92a7087200f423e80b71d0e1b4ca198171121222f4825413180f6014c0988df480a700f4029807b1b8e5172029c18911aa11f405b803d053a50e48d8919d1446014c911418988fa00f414e83f0826301d401e412d853a08ec13f9115045a2b1203dc07b0079014e021943900a64cfc4b193e712ca05e406d83070f4d041e37d8986811722a40ba8a4305ca4bb403340798e0e4f62037c21b1465018608b92951d9900f601e806f00c2398c03c8031260a387a03cc03d00de0184731847d12f218f470f406f80de00c4045923500f21ea2048c409107227ea045c06f007a01843c093e31fa901ce27f94132556065a037c47d007a01bc4bc80730c7a3b22044c4fd242d01ce01e80610a3900f6045806108fa03e401e809100e6022405b83eb04124bdc8d882070a3d02268d9803108fa4c14711800f1c5d01ce030808b007a024423e80f90112026c040810700e6489c63a801113d61d3a083c2950df61f1c278847d016e11fc03381ff20510226045803d08fa041c0408375001e0222083c061011600f404883ff0f55024604881070e8238a2083cdfb00e6026c71f40919d0211f47528091001e035e9f18e2881233a9407c8dfb08de01cc71f80911d46035c75086cb1d0217540398e3f08ee11f446d8e5329464e3206bcca7285a1c1c72988811ce638a40b287b30dea1ec2048ce811bf601cc71f8ea50d8a0244750843d0baa0944a5188f481233a946fd82510c9a1b1474080731c7e11bc23b80f91d2e10ec04880370b92088c06b83f7286a39cc4848267244222f40f08287297d035e71f8e81194e3a9c200871105920a1c14988f50ba6191c3c5859881233a5c21d8dfb04a21b140398e3f08de11dc2078e5301220fd471481650262239c06b88c3121a1ad206bc5671515024672981ab1bf60944326865f08de329c73982830e163a9c2008711058e50bc165828705220a4c1f18481242a38a427b87b1022e024201ed38b025a018404581ad043e4bdc01882d9007a25d49828e2c807b00f401887c5085e46cc07d919d2362035c2d2933f12c610e414382b50566041c19581891d56131c72b41898cbe11e41e6833701d2062474c95551ca10cde4f689fb06ba27ca195ce15098e382216cc4510b4900f601887c5236639147038e331c6e00f423682610b4a114472085af278a25043a887b8843f04b4030808b234206b69c592f71d4a394c6e38e3f08f23a5c2bb85a512ea10e42288ea32aaa3a82096d38b0259067ea06831e825b03e4030808b033e04b4a1c82d8825b087c6e3832b1b8e087c23e8337035a04b40398e44825b04b423e8055267e0a1c2638e33006e4cfc1488963008613fc9798469086604e41a28436866f371c10f837508a224542e9841d08fa11e43628055095238ca17dc26510310b6621a84ff078a11a210fce0108fa371c391412d825a298c10f84b9065650e416c421f897231d416c8dfe825b197c51d84b912fa13fc096821f28720cdcaa88468835b3aac02a8e40833f37ec6e380731c7d022e04581ad0852067c17d843e840f081c39890fe87d71bec0188295244e25dc3e38017236221bc10392230c560faa21fc43f00f24f8c040443f81360efa0cfd1ab033d0b4e09682d2835b022c030842908fa06b417d89752252211c9f1900c835b0bec0d6442f85fe12dc3b441ad833e4f8c97b8fc327c6467413680f91fca4f8c8d5919d047a46c408b8f65223211b41708ff31a36345c801900f2016103c21f803b01d61c2c39a80032022129c2008711244605e40b6858d0b5602f40d687b7094910a604580610e8210a48d988b288531694228897525ee371c214807920ed) (q (ReplayFast.packedGroup 6 0x88c48c825f028e09ac30d859b006e02242e68d991156369c6ca81e484bf088c48c8337028e24641488223141a19140108477001a097c6e38375081e00ec0d5863526b2059404192a511cd088e48d83371232088c97b86448447088c1f8c44b047301ac1484223923a246448d8337094a11dc491851f1252094414880210ca2202c0958db707e210c435f86c30446223c22488c3080218d41648287047224ae1a182e49247248c12689289247246448d8337285a0fc4252861b08ee248c00685cd019a5034526492388e60a44010812b00a2221c47881bb06ea4d7431a491b92320a4423b892312ea147c48d800f06ea4cfc143947d117e1d4443782d907e1248e48c84a508ee191402a844b124624a600685ff0c69248e124852d111e18d446182d0923b246c32249199232191448d844b0a0601dc148491ba7c618d248cc50300da0a421bfc3370896468423c80fb0dae1bb204ec09d16b62cec1bf8823162107660ec842882ef142c0bb4917816e147a486d1151d32083c728490b80e23992484c12101e11a3603882c68afb1a342be490587b21f241c348ed823603c2474c7bf0a4d02fe8d780be91b709d4a81467fa48a19fa46cd39b202a488a0ecc43b086611943e481d88b73314c548878f1749155e12e85b90aae1b741954527824e12b429387dc8aaf11d499d85b9090a155c195424b8b5e08541258d6691ab49cca0048c9966e467c62748bb893e452245cc06d206d22ce37e8ef0915f391c0758f76915b1efc77848a7858e45ec720489b9136056a452c6531cd5226e37986530e620e9c34345f1893e4d542f884be912f403c0908ed8912b34d4081489196f213845c148838af215b475348818b0613fc896939485eb091444d40c58972054461080c505ea4732437c5af04964352435c0e901de37a21dcc3b90af2219e3bf8a28889b487c3754081889a1b5404048658cb61964491484b895a0474074884a90bf0b74633485b806a115419191310831212e5468b7f0dd5211e97b80ad0062015c02c826d02b245f40dc922306621154aa84805900a3aa42208e84908b1be49f441b99a6a06e241fc6eb0f0d20f68d2821a903f110c2269056903311c48b748078e1e5412402c443089a44ba25dd1610f310cfea8484bb067d1f9693b82ff0ed6488a3ecd125147d1f5e18e830b02011f3628594b128151f2e2c48e7a8f8b09ac45c47bd83d224b23ddc5d508822a123dcc1290f591ec62388a270f922aba39ac735000507662d78025042a07621dec64d27f507b61de81ec865b521c196455f82fa157a3d6c02326491e86094883c80eb11c403a44af895e2012070c1a701c11bc623d86f08ee31cb43d0430f860e0c3a398d17f016d1bce37980b683db1dc40f644ed896e13b2055d485015502be39880ae8f5711ec403455b806e156a009c4a100251e86392872b0e4e12f45b7478ba73640545b041e583c2425c0f2426588e6193436082651129188e2ea86228f03172c25e92688ee717542208c1f185a1384503476f8ede113422191268edf3a842208e808ed34cec1ff4765a67610a2296c4731931149e8c5845b8a5a116c2934755824a20fc00642fb88ea0bea376c13d001a1d5417f87650ed6518236bc6d70dda12121f2c47b07c91d2e22a936c8e8f163ca9247378e6e37d42268f2a8e6f110c2208dfc8103009404047239bfa1b046ff43ad8b060eb2388c5d508822e2a385c6c912611c1e3b78330807b00f445246f5807a1eb2376c03d0e6d0dae01e836a824b00f409246df807a23b20c1c03d03051b6e01e8a868daf00f4a4f46d3807a344a367c03d1a1d1b2e01e8c968d8b00f464d46b9807a3452006c03d00191ad601e8cd08d2b00f479d466d807a3ce2322c03d1e6518d601e8ff68c4b00f4833461b807a36f230ac03d1bed178e01e8ee48ba700f476745d1807a3cf22d2c03d1b9d168601e8dca8b3700f46df4599807a34ea2c3c03d0dd915de01e91448ae300f47484569807a41922b0c03d2199147e01e91388a3b00f48674503807a431a27ec03d2191131e01e8d76895300f479a44a5807a44d2251c03d1f2d121601e8e10890700f475e4481807a3dc223ec03d1f0111e601e8f9488ef00f489d446f807a3a4a236c03d228111ae01e903288cb00f47fd4451807a4182225c03d20bd112601e913c888f00f47b0443f807a3ff221ec03d1ffd10ee01e8fbe886b00f46884433807a3fe2216c03d200110a601e8e24883b00f47f743ff807a3f421fec03d21950fde01e8e8e87e300f489b43eb807a418a1f1c03d1cf90f3601e8f24878b00f488e4375807a446a1a2c03d1b550cde01e90a6866700f4746432b807a3a52163c03d1c750a4601e8e8a843f00f472f421b807a4222104c03d1c9d081e01e902283ff00f477b41e7807a357a0e2c03d1e0d061601e8f3682e300f466a412f888a110471e40ff8e2a498206bc0310e9646c2040c77f042a16bc02589170c4901f6a1c8ccc80f7187442f878680eb12b4aae405d82ea207c1794053895a0b8407484648093054c8d8403d807a01d40e2807b009200f414e807d010205b4a0980bd00a637ec0cb807324e9014e024807b0d2a071401e807d0102012403d8df500ba37cc0299343089237aa029c07b00a600f436f846d1c02289c908890d090901760e2803d00fa02040248db1002e) (ReplayFast.packedGroup 6 0x3436d843f085210f436786d3088e107421d80eb095a103c01d82e10e6903de02a930b235603b620e800f087901563a0805502fa0efc087800d0e8225d497b82d9087e029e23881d880ab371c3e94033800600cc069405380aa11ba019c033014e010c9798052814f01e4046806b13c9014e02985d2811b11bc00783e280f31894007861680a710a40768033806601e402985ff28260a1c2e984290106111c2568021087e0944218888f1116230c4fe930700161eb203cc07500a600cc2148db100320044a09829302da02f40bc8dc7087a09bc1fa829d01f2111c07586b9083a3e3c03c8465232a1a7c21d4083824e111a029c05300eb504c6d88293002e0cb2029c033001a05742e9816d02f232fc2b3858d049a111c21687c30a4d00ce99d803300a600d40a1829d01f2504c0b68179061e1c6c14986b9063d014e3d9941302da05e418782930ba6003402980210851014e21e829d01f210fc35c8db7063e227c36183fb034a16342164033806a00cc03a933b00a501d60198143006a0a7407c8171282605b4187871b05263e3a029c47302860fd414e80f9282605b46e3817911520c3c38d828705264ee418f88db0b42510c1a281e709ee103c23d93f880671ecc2e9842908e60dac00680212826371c143824d00a210f420e888f0ca2110c4a488c308ca16b415d843a800700cc001845109fa01dc199403d8baa2cd2001c03301a6000c01e805308d6020c23e84ad023a03a416083ff027603ec03a408380062904160405381a600cc00189791486014a03ac997037245f2029c05300ee10a2029c00312f2290c078403d800623f44bc4003800600f42b0800d08d615b403a847d095a03a4029821b0f9203ec1ff850b0dce11a40dc8a1680eb293c053803d8006003401e8083001a03f4046856d144e250c8c4807500ee1212041c6250ad2020c24086c7127a250c256812911e224048c487b100ea117c2b380f10d52145c17987f7058e130449b828712ce185c2219348811b01dc2b8403d801a293c001808d01ee00f207ec07708dd03de03b8098807b048c3368695007a289c4a1924f120a0d0cab885d28007000c23580f708fa293c0e2851d001a20f43d0824711460ffc461892b2a8503de0018a4f014f071498583fe800703dc006800312f201dc8d2848508de082405387a081ef000c03b897901334c2c2144003949e178c3128099234a0034240820705c204a425682c701d6000c053c12b11450266527808d86a2178a041c625144e15a2019c1250066088c5f484a8806704940198be901f900ce04c812501a600cc0418571043e11bc242825d0fba223c461842915a2059a041c02100da158423e84ad024e0ffc218888b27d627f404187ac806700d40c48033014e1b14365808d0852029e0c48033006a01b404384c7031e02360b2945f011a029c1a580f70691063e03683fe83130624104821f08de4dd42398015031d0626036818881330494449809901fb17fc2e9409984b2049407e80990bfe0ffa04cc275013217346cc8037094e01b42428127004e194414482430fba223c44588c313fa08dc00581a928d1026613a80990b9a033415387f5062e50e42d28b7524d60a2412186d116bd03f609280fd0436062423e83ff04921f744478167118655e20c4d37507fd03f607e806d0412121412a81890fb903f6239806d0412070400a81651b2613dc82588c501fa258c1f141c18412063e2c98189911e04ae461904a824b034c0c4812504460702092c12b03ca04ac120818f051a097c0068a2712864624927894113fa24f4480918f0d8e096c3e4847105a24f8c0b28125090612b403a87b90a56159c041845f09ee145c08a87f7068624dc151838685a3111c25687b9001645e2146c66d27c610fa120d1ab05a104ae12c8473001a04ac1468241043e11f42b084ad05f609443e4888b111a149c4fe91890ace1ee4295816d07fe020c27b92c70a2d0a363b48241801a01b42b88a270d8e24f46db918f0fcd063e0e293e307fd062600680d3031246940c78695095218540e282db0906049407584ad004617340668d990872194414482411b8e0f3423d803b066e21f4479894b0096507410182ab098222846d8816d0fee42a42b2876b05190cde44e88bd1fe2029216dd1a505a34cec2e9418f8446063c12cc46f00da14720c7c473001a04ac16882db043e121412c802700a2223c461818f125610a216dc06d05b60ffa168c765047301b43b44189831211bc28e806d03cb1a549f1843c8313034c0f282390312070625493e3086506266e381890382097e30a93e30851070601281c127c6107422383ff088600ec075820d240a412a071c0e3111107060e28483079a083407584ad059e4a4c3aa41899b8e00348d586b50c2a05c40e283cd04a6083422187810312170c93484b524fa09ec825828903821a248c785d10d7e232c1ed4189879a07140c2822d08ae4f5c36685d515724dec0c4423983fe4f8c21d41e5801a0794111824d0a5a223c461904b05a20ffa111c4fd00da0cca0f2c21b00da08220a3c06d09f9034e23b89190446022428f80d30896015497b8d6503c9034e06981470019034e06991b30c89034e31a88ef01a611e435384488113088c48c808904724bdc1f88644847308e41f88d650c8908e622582390c8a07961bf86348113))))) (q (q (q (ReplayFast.packedGroup 6 0x19dc341868108d2231c24383b518fa1b82141c63b045909c604590f3116109861e9806684bf3a241f28e5884571374115850e84bb0284752425b8de6194c13c827721d249dc34342598f4a0574430424785ba091662984871865084e5b08a3f043e121c1098c52843f133462742138ec60b72105d39b277e4b72104c543073e15020d7c7bf0ae61b744908a8f073e31420d4c9a105f243a417f9277134626943a2899d06be1e0c330897112b6161a084c109023701dc0244109809203ec1ad847d0436046c3f29192818b012421d844701ce0b8403b8247139a09c41ff4093835e1d4a047c44d29d102162ea899e80a7090c128856080930214024802b001a002c6b2805302124e2c22b4085801605f4024802b001a359402986c50d9627ac2ed8085090a054451d803516f60314049808f25b502160058049010a15c4015800d1aca185402984f1041206ac14a825108ea541c44788c326960d0ca638428821300ac006800b0092359402986c50d9627ac4838418809305f44bc802b001a0124005408582fa00ac006800b010a04244bc408d8ece084a042c1a904121b14015800d001602dc0be808d008609bc23787e90d9650a42898975010a11a41fb8615264e09242a0820b06561b2404486d701f61dfc4ec89db12c617ac2a884368417002c015800d0fd209bc36586c5010a11a499392fa835300ac006826f00161fa436286cb1b324c9c43a40918d1e06a45c0402b86b6002c36586c5005608241228da7006e096420f85bf084611a4105825b09e60fdc05b8571043e1b6440680430cb605f426482d3086e1e7c36b80fb0d42024212dc6c50d96002c0158209048a20349c5824484b3156c6d384b109da10442aa880c848b00ac104824525ee014a122c02b041200dc0058245260a10a212ad439068900ae0058429298a141412a857104c20a440db835b02fa1b5c07d84850dda046c170802b0c2a0a0c21889cd111e0be431988c3040a148c2a8871c84ab05f405b842904aa521c0464255885205f412a91a112f109560db835b02fa1b5c07d84850dda25e2122c17d12f1088e2858175027611a417287af00cd082e2e79290840f0714122866c840b08144ea8b9d09d22e52102c20513a613845cd420589aa134c4ed41d98bb64492086c10d016e07642bb86dd07f9076637186d50ac1070e30b83eb040e0f9431241278c9e06ac0e140c38796019a052c0170022030a04cc0b70005002e0018099001646c40528067053210a4071c13b04660b92052c1750851002e1488333090a1854052800b0655029605b85710f7e15ac12885268017121430a80270666049c14884ad016e15c436286cb01fa087c12e87dd111e222c46189fd03b20a1c984800b0dd2029416386a901c503f623f82950dfe1ff49c5893b00ce24bc2d182c925d2089c2f640998d8a1b2c01a80fd013211fc0f08979052a1bfc3fe938b127624bc2d182c910ca18b42f641e188fe05b42c6934312050766a09897881fb03f404c861481fb0a440ec821f0136165c214817501f9076605b857106661a342ab84288143028473183331a8202847318e97066607648c18ea304b23a0418786911d4217bc2ea8fdd091e3a9c3bf81e118961e2c4c48e530b5e31120f0c3331106285471f41d983b23a8c12c8e810142398c199830f0d22162c2c48e971d4e1b0c6a08ea10ede17bc2ea877f03c23474616848718c5078671f83331c2603ec0748a35090e281a0ecc0a11cc607644ba8dfa83b309640508e63061e1a440f085ef06660284731951b1d4e3a5c0f08ea10efe1b2412c8e810baa1c348b281d9050e318c8cd88d3059107860508e631a820cca0eccea70142398c74b83330e1a0964740847b1d421754364877f271a318c3c58e528143088c7518e9704b23a0405086ef1d41028619987d1066634e4199848704b23a0474b825b0986131412a8e3f0b123a9c1f0829d0a42088c75181d91942329485f81e1236246744638e53119a252c21393a30c4e18dc31d80a105422c2c2128b00814311ec3638937055e0ef43fd87f90416081421285d706022fdc0508bf484b7095471f83330b123a9c1f0817904b23a0423d829d0a42088c75186c704b6121c19881e12362467446388d71296109c9d186370c762ff45ff8b0510260a8449b425b9a720cca12cd1710665095612a8dc71d01095699984211d2e088c75186c70c9a0954750876f0baa528c2a24255850a0cca111c333044609062fc8a1484470ccc14e82230b6a3a02111c29d0a424694729822307ca3a82111c333053a3e6429041e78efe302c4698c6283cb090c1e086f083c30ccc45e90bf2096394a0ecc23d04ba095c6fd91a31ca506260c48468838309143ed41b1a1d20dda0d4c7df0811069637281b10b7a033c2f388cf03c1063e32686c1042106263a6815d0ab9059e05683be81bf1ce4284815d01be15720aec509166104ae39e865d03d104a680284550661044e089885a824b37b477181bb1dd503f628591b50f9903de0ab861281a7085c10a908a80f31b1c3608e6480eb249c164861c80ab00a413185af09760142019c461243e289a001c003006601543a0843280ab11b402a83c5001e01d4219405589520ccc6e3806b08a100ce00180330e82000c01980f700aa05f41df405581a6000c01980f700aa25d403c8be925ee) (ReplayFast.packedGroup 6 0x56407483a713fd0a3601e8e311c4e15e4024817d0b0619e49b08e0501f611540748e2b0416219a107c0491a8238ac71180d71c5a00f4718817d1c4e15e43bf8441041e1c041458e2f0baa0a344238e291bd611c43df884b002a01547028e1d1a3a1dc4123428d8b06082c625420f9c4601246a08e2b1c4e110406b820f27d238a2107c03d1c6238ac713877f1c5a1b5428887bf1096079470284bd006a34740d9c41f02d31d8463340d7807a38c4024817d018a05a43a58deb1c5600540388e1f061e1f843868e2f26c61b2471185ef1c4e17543bf8a9718c634740ab403d809200f48688e1e807b012401e90bf1c560a740388deb018a4e4c7168e210b6a388c06b8e292586389c3778e2e81af193c36c80490d3a24f448089f70de238ba01ec049007a1614715403d81ae00f470f40d7a1a2012201ece1d0be6035c7148049053a083c1168589009217cc247920d1c4e45c4717856d1c460a2c01e40d79c3a01240be91e50b1e387c9018e2b045a01c41078deb01ae46842478e2725860a2c7118e0501f638bc2ea80e9138505a602480c51bd60a340d991e502d10a3663d8c7925de36620d9c0c51bd601240d9870d02d106ce718804924b238bc2c18e1d0092460c98d8e1f1c5608b4368820f166e15e4713416588ce0594033863d091a17c4208894d0d120e44343408d896e12c40469263036625fa142c319007e1d4a13bc2e5079e145a12fc17b2875057e038812f858e057c72282231bda04bc71f93e924aa320463f825f264e19d496e425f858e057c72282231bda04bc71f9361089e160c06f8e3d1c72115472084ff02f2390c09586ef229638d48f28188844708940784213856a02b413693e902b1057e078822502bd07e6285817511f5057e6f688a702be390c3ea8e3501e20b1c6408c7f0db207e446a92dd012a05d43db8117000907e671f87d51c6a057c72186d901e20b1c0ba8243000a1efc4fb8e46805b290401680ad04fa01620f2c8110f7e1b543bf878d10bd0016128864f23a6486c49e8005231e4ca4983415fa56a03c2097c1f9058e1d2c163815f1c6a39048b886cd1c72175409782890ca200260f280090a89057e16381f904861444026951b1c8e38f4163830f0e1a45943488d4126c6390471c85ef0d921dfc2ea8a9718c6466c3ca8d1d265e057a0fcc4730a220b1c721825f1c8e1efc361824303f238d411187131c820154719878b1c7a45c42b5877f1c72084c09785cf048d088e12f82231c8d0986407817b04c1097e163858904be3f7471a425f858e16242c291710916390471c843907bd090e08b8909252a1812111c691058e204436187bf03f238d4246830f089e115471e8e390bde39042ea877f18c64efc63241f98d8611d432682430e2e381c07892952ae24dd408b834324a238da0e1ca9d18264e8c5dd41ad80da002a0a7c019070a1014118914d072a42a20a5c44f008600dc0d68a3e827b0ee43c3412982961c642ce9318805700ac1634109860e1d4a062c129016e000c062810924a903168d2807506b604a405b80032362053c21791b3027a03ec062413d825202dc001813d038600bc8d9859925dd070e09480b70006022c8d8919d04ee04f429f8535236625d421a818d03f202dc23585990a02070a0fcc129016e000c04591b1029e467413b8075236603ec1ad842f018904f609480b7000600c491184190b76172c2e18457287221e421184690cf64672084c129016e000c09e85050a8e4a8c2bd91a1236625d403a9327021216620c6d439150104a60188057044604a2099cf6b207a40e471a901d206246540758132825304a4911919d0062015c03a835b031a07e433b870908d214d450a815883f300c402b81292446063403a835b091e14ec146418d8252488c018805700ea0d6c0c686530de61a1c3d292530a79063603a835b02c204a4911803100ae02d405d80c1096a1e048d588c727a245c48ce91a512ea01d41ad88a903f2123c01786770d061c241458409031a097c3a185a9036700640d9875284bf01d41ad8975006246949e88057233a45c40949223118e46ac3c080c1017602d40fc848f0e12468412f87871a4e15cc6bf425f80ea0d6c4ba8031234a4f4402b919d22e204a491188c723561e0406080bb016a07e4247870923420a1464f825f0ad6329a142c97500ea0d6c384840900624f448d2822d222a01dc1428d5283f305e446b88a9045a121c2c484090f1a16041a086870caa07e441d83e905220194033804102f6154c65481350f0e083449342918d2e05ec02f829b06361e9a094d19d047a00c49e8917112ea4694116807506b6172c33d86850d0211a4247848d08220a448d5930b02c20a4c9bd82a124a61524204878d02510a862d5917101f23f4c15182a1190e1ef2151c0f91b061ef2150cfb901e20d5c7e7429380624674340867b08d2123c9e89171052504a6094890d05520aac6088bfb09a62fe2094c12905420d8c1568b5285430ab457c4129881a2c2c5868b0f0bfa04a2149c54b068d0a4603a835b233a19ec2348681091e00c402b8531044a0a36120815884bf3ab412f8eb280eb00c4791800d00ea448c73d4075801a469401893d112ea243c116881100ae22a40458a1511b21024142848f27d201d40ac87810fde04d42a789390aa61a5a142c81100624f4446c88a9233a)) (q (ReplayFast.packedGroup 6 0x38043648c7118ea1c34246830f02f2097c8b88df9063e37d42f7877f265e17548cd8c6280530924098810d02da0c3c0af870d04be002c0b780a1048604bc239802900a2223c46181e104de079a0f0c1b709324eaa0afc13103c204c40af816d0e1a00a40b7802b036e066c12e8caf196239e41878473024209bc9d58249050e014444788c322aa2564472416f82620db4120816d02de04bc03882a5057a19dc92a42bd828e00ac6f98241036e15f463a82a5005e08b40b6816f025e4954339833f047e37e443580fb135d0a96120816d0262066c0fe81b7045a05bc0158147032e0244152857d0577051c7018dfd202a126c6fc42a58482086a0afc16f02bd024609781470d1e1fa46f9878510720242120d513026105be1208131809204c2015c16f001600aa151c44f091105be1ad8241025e05bc129c25f03cf08cc172803c82df05bc0a386150336051c6fe8241025e380412991830e1a0c3c9b185ef1bea37e42ea85891c061b241ee81e684a7051c7008dfd048204bc1ad81b702da08b42be825307b21b34151840905422ada151c70904f62b12150c197001604bc33b917d0079065e0cb848e83fb07f475686cd1d6508e6005812f022e08e412e8121023908e692a867d0759065e005812f03361d2c0b681470b06097410d8df91bfa380c371877f07c2047411c939b233e234c80a8b0d16c215f208ec147001604bc08e81971bd108e660893a31535086e0058173025d07f636886e31d550786120812e838b1e948c3419b801604bc95a803c8333194c2924197828e045c94a8dea82e701c40b6416f82da09040af416d9c3e4ad451e40c3846605cc0614147801604bc112803c8263002c097410d8016057a07fc121023a018475d40d9842a085c80e40c7889e014e27f818901be04ac029408389fe48b404a849d1ced014e8a58881062a203a027c6030e41002e005804f1429002e6e3800b0006014c3c4804f001605e4899826080a7002c0cb8002809f013c07c829d061a020a027c58d02da002c02780032482200c27f8053294a371c0bc83ed2296036439e92fb187d026e0fe864880a7002c027816d0b1a396c001404f82da16346e381792826013c19483d324dd013e2c6816d294a02f41f694130016013c029829a80e71f2457e8aed06ba2c42027cdb1002216340bc85f91b8e013c06c914b091e1c3c3da841e809f013c0398dc702f249340b780ff0107504c0b680bd00160a6a039c04f00e605b42c694a5006e020c9208da71006371c24e80dd11ae0c4401f82bc8107002c001407382da163400580371b32000c27f9241083e11a4401834e809f014c0278db080a716340b68e5b00163f74001404f8b1a05b42b188090016504c020829a801705b404d8db10022010c01f800b018a4644163804f11ae0b34041800b00e603148d58db10022010c04d9191058e013c39990ad1a6a00fc46b941302da014c4c18383241e20a43b3876b2151020e16382a280a7002c8d88199033636c401f80c50086004404d9191058e013c46b807323561ccc9a1941300b2006400b816d215a014c91e80c70b9219fc1a086b305da04c2029c8d908ae106c0ed81d30681013e995874e801701cc6d88017013605b408681e1142a002c02793430659013e02780b700a6020c0a3821b0ac207143c3847d0ad623a210dc06d0ba5051e0a384a883c336c401f804302da4a7a0d6c33506fa06f2086c2c7021a11a432c80b70136510c94580730016176c6d88043002206b40f0866d0d6a07142e886f50dba21942d585c917de07fa0f0c073058e026c11c800a835b002c22b84191a0e0a9407c410d8a0e176c0398db100860064008809b016e002c0d680f90ac2131c0e282bb27ae449410d86df045a098c0f0827f021a0a820d6c073001602dc28385db1b62010c00c8011035a19b40b886b50dea0aec9eb81850b56449410b86d903fe009445a42bb8a0e119c15d41ad80e606b215dcb7b083e106c68382bb0b510b362c69142858f27dc50a42c18c9e52ea15dc5e50bba115a15bd1c1056e1fca157c27f0755081e0de83ab0019020e22489170a061b7448b8645094a1efc002404f8ba6013c04184a280a7014c10342a580da1ad2151c8d108690436408810d0e3e2b12150c6110ba107b61e1838b0465034640882a3137e121c4e280d11392209441689c7136e115446940d1854626fc24389c50542272c408855313520abc4e38833136e1cec2a7854b0792162c49c89bd25560e6435680d1136226cc4e182a5059a0c940f642afa74a1d6418290a50b0624e432982dc8543206c40a882105410a8e15782a313950abe15782bb13920b044e38831106a27144db86f90e750b0615d89c90c8223ac4e28837136d0aee413882b138e19044e242af90220abc4e48827105e271c46989b6855f0abc15d89c50eda1b8435142bb906220dc4e385a7136d0abe2cf873b138e20d44db42a3902e207441182a19392271c47589b685270a4407380ef1f410a464579072851b193c17a420f845a37f47008df50e6e15f49c341c3a17e040e016810282bb119c34b815d0ac9035e0388dfe807b01248b880d71c5a00f4718804902fa083c70f83e10dba389c2bc828d1c5201c423887bf1bd646748d8823d2746045c1488a411c421fc40e18c05090e216423185748523389c0be8e0501f6) (q (ReplayFast.packedGroup 6 0x11c400f85891c061b743df80151bfa1dfc47f884113090056005812f009245ec00a401f80160054097804913ee00040a38df9001604bc00280070a4215b408e8df100a6380c36e801f035e157a00fc053001600140a380070a421efc0008df9025e15b408e8471002a37c402486f91bfa1dfc47f8985123e14a427b8a771bd5001e00a8001028e37e40028df1001604bc02480070b0613fc92a93e925862114351845d1c06082c6fe88810aba1dfc1f08579009e12c41048c02802b051c0008005147a37aa000c05304a2002c0978049002a115400040158002002c0978049100e0004005812f0092005437c86bf00a60014013810d1cd21934037825d02421efc047801f243501be005812f26c20122013c00b025e001431c4015801604bc24680488003009c0058005028e1484005812f00e2002c097812100920054013800113ee01e48b8888300a600140038e5d0f0e11043df86d511d21dfc7058d1d00fe020c03781e4810700d42438247097a106203fc5b9091d01e6005812f000a242a013c001001604bc0249255004e11749f440278002002c097804924aa196400a8027041613fc2c1800700f200bc351807f0aba220404188d7009e054407d803c80f3002c09793e9009100f62c192dd074e148a013c00b025e4b0c0244015801604bc03880051cc10006002810d1cc20014029810d1cd201e43268e6508ea002c09780490002382c01381192a56541c07492131c92221c44585ab029623c44fe8a3f16c2397421c84a725c64482000c005021a3994734805300f2193423a800b025e012401e94c5147612e466980150b564b7472e87b7076e000490d403d801604bc0248005021a39947348053000e097401e861d04ca202c49e800122e2170447887031cb900f6005812f26ea00f203fc309062a0c641b8884e80a7002c0978005000e399c0a380d68057160c9f481750a2e02f4358806680531c042479171053a03e4187848d052a489c3e3806700220dcc9ee8c29083d006e27a8358800b002c0978049003645c4002401b801604bc024938b061e1c0414a90a100cd00160038009001604bc0a3825d003600a40158df51d0e03fc00292531d110016005812f0f7e1b0c002402b84ba00a41878147005601fc6fc80531d3901fe12e87bf000e051c6a085ef00fe38046fe87230baa1dfc0f28c650eb2318a03fc00b025e09742b987bf1022001c128852700a63aac70c86d50efe079468e806f806a087c0d940538d86014a015c25d005211c412f817900160c3c0a3848f0b123acc7018cb3196a090c128831f1a8212342f78ead0872175402a86c111ea396454b8287216e4a240334029801604bc18780071a8200a49298eb0805320440038eaf1d363a142f78ea90d9217543bf8c6311a61af4aa7401b800e0024005812f0e261c541458029003600ac7428e9b1d623abc75488050baa1dfc61688d30d7a2fca015c7150e261afc12e8147005601bc70080531d6501be0a3806f1bfa380c6fc84410baa1dfc3df8c2d277e30ba037c4710d7e002c121825100a63ab474f84410baa015438887bb1cb21e3c13384e3185d014e0058243025e1efc002c00502ea00f2015c00b025e051c6fa8e871d1203fc12882c1011e007e00f84a7083100a638a800b025e09dc01e4009a3ca4fa42c1870100a5001e004800b025e0124003802904d6066c12e874b02da09d40a38239005638046fe86cd1bf20a842b687090b122a3c037815a8057002c015812e80df05d428b92c5022100a6005812f0052051c6f7802b82e6002c097800704de094a003c00b025e0124014800700de00ac003806f00523944005812f00921c34187819b1cae17cc9d580910d1e1a24357807f1cb24efc8b8877f0d9232ec7264091800e00a4005812f0092066c72b806f0e1a39442f9807f1cb240548b8877f0d92135c726407f801604bca8d804880df001c014800b025e051c0b98dee800f1764005812f00120124037819b04ba02440a3816d00fe1d2c6fe8df9000e0d9c6fa40078d9a051c63a82890ca2002c09785d50de21eac2a2894b1be60004003889d0dd20a9c6f4409180de086a03fc00b025e01bc0cd816d028e44fa037c00900fe002c09780490e1a0a7407c83bb1b32173401b91630ec6327c037927d2246514c0bc819f122101fe004800b025e0124386829d0336460c18788a90b12514c03f81790b6245c42f780f9077636642e691dd281a0c7c6548cb5196254e4649402b9a820fa2004c24102da002c0978029028e00240388dee80130024005812f0092066c3a581471b32369c2e6803711564acc43680cd0056121c048932702d650040aa82a1034a06fa048c00b025e05b40a3807118e900ae005812f00921d2c43688ab006e17341b38da7038e36640b6819b03fa051c0cb81a70d1249e4048868f019e195c63a8cab0cde047c29e86188013002c097804903361d2c0b680290e12163c3ef849110ba10e415180091b32173443683e68013051c6f783e91cae3934366865105121754004402982621d2c098912302de04c401581b7028e00a46f98e031bf6066c005812f023a15cc050816d045a15f4150815f03c208fc55f41e1828e121c6fc89e10516083a0afc0a10016051c701812f02da0f841508dfd033638043648a57161a0e7c15d868e8143051c6fe8e030336) (ReplayFast.packedGroup 6 0x3d0a02cc00b021a08940b3805880eb002c07f810d011601d41ad8158821b002c08a40ff821a448c011800b0222046407f83c702f2002c18783ef000204740358d3d1a7e0c7a08eccd919ae0c7a08cc00b0afe448c0888b2902f2547c1e388a9004610241aa840710c61c343f09165032a0cd419c800102320b140fd822f12ba19c4126835f08a6191c7a04119878e002c891840706720cd4204870d23060c3c08882b300ce4cfc2a684690cf606641af864720da01247a04111a6d64a74204410d8046002c0868111011601d41ad816102b209c402b805b0022046427c825b02120bda08cc8ed1ec504460058111022b02440ab4111821a008c005857f1652042c2bf88a92246002c14e825f0e1a1f841ac826102221a3c34583af24ee0d3439f411181f6000414e826f0e7e13e40e782f703ba0c8409a829303510436454912302f2008c0058111021a030c187825f23061c3407d815706b20454137867d21d21fbc23487250e5a1d642a6831f00ce0ac41a04115853a0b2c08a91ef075104560d8873e8223002c045807506b6056402b805b002219f4341818700c5043600580230217031407fc00101d7032c03b806d1dcd032e81a806b1e110166011800b0002016481a806d00bf088c77340598002008c03580771e1200e61128fd2804703ac0058091019e000402f806700c6004402c805702b2084c13c8023007201dc7c44039819e017c033800b0122018c008805900ae084c0ac9393004603ac00080cb07360e9c07d80ff0216009401c410b80ee3de201cc0630072258c0bf80770f7e3dfc3c384430b0a092c7c340ff80ee3e12011c0eb00160244067800100be258c033828700c6004402c805702b2084c065939304f2045c01c80ff0216013c0118fcf1faa110c256947d049623047eb91890b0a20fa085c0771f7103fe0278fd881d7002c04880f080bf017c048800b0002032e07780f080bf033c8d8817b001603ec00080cf02f202440ac835b272601d41df9171233a0e3c1d383a10736017c247848b08aa308c06592230f6a452c61b88d90eb618a440889f710861e4c183829b01d603fc88a89bf099e26f207fc0fb000204cc07f90db21b2430c86b9563211903fe2b684ad095602cc4f881d113cd03ae50c89bb1422278c88a81eb0d322002065c48f02f2235c06585590d4606e423440cb8e6600bc2ae8507097e1d741a0886125d211fc38c405f8122002c0ac80cf233a0e6c1d39171077e0d6c03a939301f605e42c485530a9a11a40658d35037211fc8bd85ed036a43fc02f88c7090e1aea065d19d0662488c22a8487170e236406580eb13f60aa44e240eb855a0aac4db40e980360eaa067c091019e002c594815701d21624075810b22e2000407d810d0aa203fc4cc8d4105c6134426989951346121c3c588d3277e268405092d51325043625380bd00c6004420c841f08aa121c61490151342267c4d185fd1d8212b47a4410b81d603a42c48179001602440ab8b29019e45c407d89971a6a235c08580bd00c6019c008815d03d224e425f9355134e1d9c3ae89a5133a0c8c4d188130bda3d4c2fb899e8217002c0488b2901d6055c07d89971a6a45c40748589019e154c4d380ff061e350417185ed0e6e4e6c4cf89951346121c20889a1133a18243498f5081ff00044bd8ec881d7002c06780ea81d3002c06780fb01d203ae06e800081d305e4005809102ae2ca4067899b22e2122c247800108aa03a44cb88d7133213644d1875d273612fc421939e81d3133c27289991346452c87a872b13261e349a3818b0e2a2634071cedf042e3baa06ec0ef01d63ada067c091019b002c054c04901e1028e285846902ea0bcc2b2815d0b120f3ca2240918186017451e40719b3e0704550405d80ba02a4a438091053200040fc92b50186142c0ba922f0f2e002c23492ab0d4a057406e80a3022a033c0f68233236a04ec1c7838d01f601c40bc92f3052e03344d58181139d033600c801104764d149cb9015026a18ba038c001034201c40664091815201742858091087211a4352848c812302a414c805d000207e495a80c30a1605d4005846925561a940ae80dd0146045406781ed046646d409d838f0122038c22a817922961cac3c681350f0e01b477840e381f600044e88b8d034212bc36e829081af3b9c2218ee2819b03bc0eb4091892601a6128851880bb0244005850b02ea017406b803100d2178406e80a3022a04ec11992c5062a0a640bb88d70b2e0cc437b80cc80d3035c005850b00ba05d4071806912ce00fc22b88d70661038e06b829901c646c206bc0c3001625e2067c39321f5030e0ba8091018625dc00140cd8d7618ac20f40c39a8205d4033829525e600fc008850b245e005c3cb825f2a3a08940518115008600e4000800b08d213d486882330d2e203c09b839307160e34260914b11ae03ec395812b0832366420f878d15ae10e41a0813504060a4c0508021009621ec47880c3232e01ac84340c380d64172050cf311ea63c048ca8f5881230b942bf810b014604fc0ba850b0186045203fc739025501e685780c880df4fa42c184ff14f1014e51685fd1461013e03b8000809301ac000402780da000200fc96503e5005622a80350831001e2f787ff00820192002c7272a4100060a38005000237c4029800b025e01246fc80070a42)))) (q (q (ReplayFast.packedGroup 6 0x2d444d81ef05ba08c4181833510ca1d0ca4a848f0c6200a403cc7870c8601d600286630f0d0186002800b19de1d7c19d866f062608b401c844f0bb60b544328743292a07d41be80a5091e41ec032405b800a2a0c3c34039800a33bc02e800b118e28fc20d841713d212241168035273600bc43480cf00120d4c07b402986f200a4413881d106a306a014c029104620bc6364029982e205c60c4027800a01d2007c005001a032c000400d801a001401c400d809e088a004c005001241b402790d2801300247a093e320090026002802721a5001600580c301e20124004800d000a489c008800b005201e2004c009001a001414a80670fc21c043e3800f061e338c9744009801a0014913803f00220a543f0800b0e021f1c0078303060a03f406a93e9020e1e6c03c90af1e8602640674005801a001406280ad00120152002c00f000a030c76b4005800a0034061870d0016546c12f95131152033c407805b19ce3bbc7ac88971a821e0468e808902b61fbc064405b801a544c00280cf2a36002c38680c3018e01f405b917100b63cac0308d1d01121b243bf815b1535031e0068d41018d0326265860715462a6a063c421001a546ca898005019e1c3418780c30bde347402d95391da90226187829d01f205e412f831f0186006c454870d04de0ba41f78959075611a491586550cc9016e14e800d000a03e4a8980cf2a36002c386800119d63bc43e280ef0141001600280c31da1001600680ad000a359402a4005801a02b402a800d02f2031405691e50112016c002858309fe4b740c4917111ad02de6a0800c801f002c0068d41001d0266032830f01860c2c113879b0592056ca5a80a4801f02640069363001a434400780c31daa0384006830f013203542f780c90c9a02dc00780c300021b042ea8445014e30ac143805500ce123c68e8551018e318c62184e11da1038600780c31d9903569c582e2819302dc04c800f0cbe00340008eef1ea23d2c7a280cf01de4d8c8688f2f1eb200ec0f280810ee23bfa063c43900023d3451a828701aa047a05bc00d01324fa2053c6c10229026600680990b061c549b087010cbe031a04cc00d22e2003412f81790e021c4c38a802f0d7e003c18780c3000202640538ee91e963ca47a48cdd0c9a558c222831f022a3be4143822102421e2c79f82c3019e1dfc2bc826712e60bac00d8f1b02b6046412240a7801e003438980c31daa003c04c87bf08e2003412f81790e0200bc35f80c3000232e47668ed92ac611140dd85d50c9a3b1c4798f4d044245dc1438121270a523204cc00d0e2a030c76d40058f4a14dc3f6800508d102269f4805480f302b477d400f801a003c32f8008801f030c0b3400d8186022403c80c90132002c05b800f1efa043c0068127267e038437d80a70865003e061843b1aca00348d080b70d7e030c0788447024e4cfc20e80e1001e1bec076849705bd049e15a919c81db030c21e86ff0859032697b809880f3022404c800b00f2032409f800c81934bdc06440e1818603b2064c079016e030c21d824f0c9e030c00081ab087a003c20e933f050e08dc45f875105b221bc23240b7818610fa03cc0c3087e0c3c098829d01f2097c0bc831f052a09a405b800d018603f4913807902c608f421687c10022238408394b5215e0f5c2868017000210ec078802501c21fc421983b1024e0e241708447019212f425a8136824f11c446e88df11c6493c8c78751124a250c375814d024d038606180f10876003400091a10bb6111c07382e10fd61fb44f7407982620a7407c80fd018610b41878131053a03e412f8179063e0a5413480b7244e004400b80fd271625dc0618079077e115c5004079916e116415b93d720f21ed435b93dd251a1d6c17784bd00f204ea05bc79b04da4eaa04cc0c30ba50226005829d018a02dc07c89e50112174404c84ff031a4bea044c0b7053a03144f2817101f2000c27f85b3028e05ec05b8811018a279400188a9101e495432a80c30036178c0448579000203bc27f8043030a060c070812f141e19dc103895f06f2154421b91bd0272375c4999173138e08540ff40e1818a02dc34a81850d9220440c185e3011215e400080ef000649540a389e501c204e418391730f2a28e2070c0c50306061405b80030086000421b80e10aa207fc10a88c8828f02dc062896313c904fe6b28002827713ec299813b105e209c608413b8a66304c41a8c66826f1d0c94685dd122504c612a800f10ae1682090c2bf024104be15c933e808f2e4402389dc825711c422d921f0ccd048618782b9296a29f4032411f833a0cec164411d823e04744e1860d1459047e51a89c50bf628ba08ec5f50c02270208cc4f906f60e041b78bca822b1114a084111aaa62892086c21d159601144ef40ff8bea182451b4009a2e2002206cc0d91d7e08947b140d9801601247b9408b8b9a170c116408580b21d5a02dc057064e016a03ac0d904690166005805880ab008c005805500ea15fc3ab8b2922e242fc00080fb01d60c3c17185ef01e2022c03580e71e823c9c0428f448117012475f40758016043402cc2252726056202ac0590046002c02a906b236200040358f3e80ab002c011807500b215fc045847122e246c40008b2901d63504171805500d63b4202ad0251dce41c402a906c811741bc8d8800100d6) (ReplayFast.packedGroup 6 0xac00f80eb00ae214ca5a821906d2025426d90f880af001400080eb00ae18cc17e80c1012a08bc022889106c22ad202bc3410f460dda015c00500e209f400093a721ea213427581bd00c1007e002807104fa08b4000861d121e01b414f8ac707a22af200eca1f063e0f1c00f802b0f4a0fe4947401b800a09f48ce80710072027c245844f083e235c22a822d0ea60c1c50f800b005500660028039013e122c227841f11ae115400b822d091e1c6400c806300ca1d4c0fb8307003a287c05880db00ae08ec13f934f005500660028039013e122c22788d7002e115424787190002010404b830507e60a6c033801b003202cc05a823b04fe02b43b582fd112a04a404440b5800a052402a40b3800a4e9c3ae80ad04fe052444a401b800a010401c848b08aa005c04f844f11ae025c182829b00ce123c38c83f314820ba413f801b109a02b6a0380e88037001413f82e907e60c14116834101760ea49ba801a812f001404f822d091e1c640178a1f063e0f1c00f8019148208ec13f802b242a050c0d1402b800a0004080809501d6011456384ef157d007e1e380ac803300142ce87631129005e0028039091611542478719005e00dc5b080170032027c0158a1f01260bc404b801f0082453418f8395074602b6a3c886107aa019a04bc01309421d1c04b4093800a078c85480928057001418382e721521d4a00cc005002e2d8401b848b08aa00e4247844f051600bc00c809f0056015c14080ab946645343a9402b8056259424a90a8813f0014142402b863e010405e820101b61e9a00cc005002e2d8401b8039091611542478719089e0a2c01786bf00020c1c1828753003242a48a687050e52027c3b582812362395443087f70156192c0dc802b24b603c403b80ac815f271c4df84d9137902ae23494951175005e0028b610072122c22a848f0e32113c3af83132372235c0f8837d04620cd400b8075268a02ac033828104b200148d88b610072122c22a848f0e321afc227800107f221843fb800b05e61564234864b12f60014056c0ad015e08447eb40af800a3f3a056c0051fb502ae002848b08aa0c4c0f88039053501d600281f100721d4a00bc00527261d7c8dc8313091e1c6435f8001060e0cd4197829b0ea6019c00b9345001601fc055859d074e01d49aa40ab90c21fdc2ac84690c96001405580ad00d640f481c9031031e40ea056c0051e223c14787818f1e1902ae03680ad00ee02aa056c0091e8a084479340ab9dde3b8c77586ef1dd902960028f0b0c3a048c76f409f806e0e1204cc005005208ac1e39390811300140448095800a275c4ed89d509b203aa044c1a101d601b406e4075800a08b48d7837d1f89018603680771dc1014e0298a35147217dc517405381fe014a01cc001001601742ed80390b061624030807508aa42fc19186f9118e00d407d80cf06a6055c06c80891fbe001413f823b131e29940738fb2811330749aa8507230901d6002805d007201842c485830bb6002c000939b00ea03144638055006246748d891a908fe05e460e802d090e12d49d180c100f21964044830304625212044c00501722124337809e80f300148d8800b0b1246749d18939026a022203ac0050072162402e80612736160c2ed800b0002026401a84b5097a106c243847f012a02ec060889b183a01d4337823106060cd49468939026a01e203ac0050016160c02e889b02b6162403a82d706060c34a42840b055d01d6002800b0b06017444d815b02f211fc2c4809f078e0e6c205807503be0c2c3c3928d127208ec086409f8682027c94680f5063d027e3bc8777107604d46ef4075800a002c2c1805d1136056c2c483c70736102c0ef830b251a24e411d806d021a01d204ac005090e16249cd858300ba002c00082d5013e029404a80ab078e4ff2055c005015609cc0568b45042e126c0754095800a000404a9039015301ac7864095800a02543ce8ec8814b001404f817908fe121c2c4939b0b06176c02e800b000202940ce90ab02020c2c9468743127202bc05580a90afa0d9476480ad84e61b8c5a240ab800a01e2052c0050b124e6c00580a50bbe018c4528553183a08ec13f810d00f1027e002817908fe0c4c33791af06fa4a3405284690a9a018a04cc58300a90256309848706bd01862c1926900a900e6002800b000233bc01c8b61244649a411680fb00aa001402e800b012a4b7492c81550fc64efc1d383a50476148c00480d901a626bc559809f157500e64fb8039028221a201cc0050072104c677805d001600049cd8055097a01840628057233a123c16e93a30d5600a4044c97b0f0d01860028cef0072104c02a84bd096a4e6c2ed800b0002018404484090c16086405a82dd013202ac03a80b3000a02b48ff857c815708f405540b58e621bcc329839d0d0d02ce9d183950bbe09fa056cabf1592209c56340ab801600141e3840b061602ac11d4089800a018402e8cef0072113c20980552736002c00080991db602247758ee71dd23b7c3bf856b042e2ce2044c005000202b40048f3f1e1215cc1f08088815b0014000857901de02b45a28f0d1e920f8405980bb14f502b6002939b0efe2ce46238a290afa17ec8b980bf1322044204cc05d0199022610b8b0680c3001402e8cef0072113c2098055097a12d49cd85db00160004116866f00c2)) (q (ReplayFast.packedGroup 6 0x137c0044007800a005c01080090b56002c81e801922e2001c81c881f2062175401d81bb11ee23e4439888500360074310804b059e187c07280f30d7e1b04246903b0822022c591401d800a40e40dd88f322ee01342d580270b9a40ec034879880371dfc3854019800a40f401080090b56115485f85c3091a407481d86bf0c4e098c23a864d122a19ac818893d128e110c01d847b11e2492c215805109824d84051879c802f01b4002800b2069004e00280e28013002422a8417091a1c3c191801100ca00e4009800512ca49ac04d8752802700140848790801300140098017147e121c004803922e2001c01b8b61003620ec101801903e246bc02984390002002c2c48787001e0014077877f207a40c4364801e803300140048013002e28fc243803922e2001c01b8b61003620ec0f891af00a6000400c800b0b1201b407580ef1dde3bc4a9c8ee280374e9c8dc809280330064005800c8033001400b8b61002646c429d80c527261b9c8ce8001001228fc2438439007245c4003800b0b1201643c593a3235220ec029814501de019c2a98135210a41741ef908680130064000800b00e2001400b80130b121e2c0048a3f090e4fa4011800b00322d8425380370ace00e4062919d23624e4c25993a30182024c0a280670aa604d4840915922ae454401987ca8033001400b803922e22d8400c80a31fad005e0098589000a006c00b822d007245c4003801300021e1c00e883b11b24e9c9cd86bd1a3a234c3c693bf083e047439380110342018c032935103224eec8f9827b0add0076002801b002e00e48b8801321c200a486f802b233a488c8d8823d094e007408b853b2072023c86b402b800a00aa014c0050002360c0438039018a3c340149269096a12f493e806b08d240e40b28fd6805300147868009019e0014000859100d604ca00dc005002e021c116803922e2001c0098487118e106c20b803500361c649cd860f0012360c04680ce80370014243822d000e00042ca88550266183c0544017800a08b401c9171000e004c00b801b090e105c30788552735006e002801700024454116803922e2001c009883b00362594032829b060e16243ca401b800a00e48b880071076004c0088041083e287c11483050536249a00bc00122e2005c005828e802f000401c8017003601b47a886c70da23d3c7a985f90bd1006e00080c5003a01dc00d401d800a03148c8401ba0fe1b1c83e4017800a004c000822d222a00242218017090e01dc036801b018a488c8d8853b0016162443b84b316a5006e0058eea802f231c20d8011006a01dc03680631d823bac0c993828027001401c80010916123c21c8455089e1afc14580130ef61dd43378017003a011488a801b00122c7c036807719c200a46a3401b80ee01b402b801b0016353a02bc7750ef636b40308b1e808b00146b98d831b16355cab18d86803b001400b848b08aa004c3378039091e113c14586bf08720004062805b1ae6360c6c58cc70cd201ac00d4017800a122c22a80130cde1ddc3ba831b062e123c01c8037002e204438c875300ae053c00e4017800a2d842458455002619bc3ba831d0ef600e4247844f05161afc21c8001002e1e1c6b98d831af6362c38485d51b0e1934053828700ca42a49b78075008a287451284d9146d01d63ba877b003603bc0574017800a2d842458455002619bc01c848f089e0a2c35f84390002005c10b807700da018400d8ce70052353a030cd3300fa00a68d991ab0e65006e3bd801f0baa2cd459684d9001634fa00bc00516c200dc2458455002619bc3bb87750e5e123c01c80011bbe1c240368ce123624e4c1fc83970125004e24584550072123c22784390002005c06287090052006c02d801300ea00e42478017091610e422a844f018a1c24014801b00b6004c000806d1eb21d24798405b800a1c2414586bf000208b488a806100ea016c0368f591e62028400f85d509de2cd203ac06d1ea5018600091150d7e002c030807180da17a2030c00500ee01b40758eef1dc61dfc00f401b800a00e4245844f091e005c3848029018a11543c38013003600ae78680050002002c03590388053037c1304013800a005c24584550072123c227828b005e2d840468709038e00dc01580930026015c0e58683008200a41e3814e80af0014055402b800a00e42478017013e1c242458455038e00dc18981f100ea0df40a79345003b1a0c014401b800a123c00b87090f0e0314245844f08aa00e4116801d00361a0c33b800b01be098492a802b0efe033c93484bd1a3a027444c822a80570014085401f8c4606ea00ec005000215f4035800b004d006e002848b08aa08b424780170e121e1c2278001003600640059269034203ec068401b800a122c22a822d091e005c3848787018a00e4227828b005e000400d869b011a007400580ea803b00143bf8ac7167215ac5ea401b800a08b40009269083e00443a98307020a1e5400d8b1f17be3c2200cc17911ad005e002848b08aa005c1168039091e1c64227828b000200640088031006a104c4b280630ea608ec13f8105003643d4426801d274e02b200ec233001600aa00dc0050a4600240698ba9158e17dc5614019800a00e404f848b08aa005c116848f0e3200bc2278001083e235c00c827d233a01c400d8041003a0c14119829b0016) (q (ReplayFast.packedGroup 6 0x45c400680170022004c0028019037623dc4398445004e03e400380090b560054077801b232a00cc00f85890b9a037c03f9124801b00148b8804501f20044003817d001203148ce91b102f20104208802900aa003c520807f0042452c00686e7004a162406f8b6f0eea1f5c61b4025818a05f446c8033005e00e401240298012001406291710b06495406f9558801f01140088225005100168b880450022001406291b1044a00ac00780288057054c037400f808a00144fb803300222364003817d233a46c401780c500aa2904016800f00721b9c012c03f0b890016004804501f2010c01384df0022004c003817d000200540778037082a27dc01285830cf203ec00240258012010c022800700020054077802b0022004c8b88017007600cc040801f0b9e15e43bf9015088a00940f28035048d00de0038001008a010c00a80ef001203e401384df005645c400b803b0022004c22285db02fa27a401990150efe0204505801f01f600dc826400d800e05f40064045809e001a021c049000d0016002813c808300142e0403f800a01ea01ec00512f100e60028838806b00145e74033800a1e1a017c005274500ae0028f0e805300147eb4027800a331a012c0051e15008e00283fe8043001413e401f800a3bca00cc0051e21005e0028f04802b00147844013800a3c32008c005002200242e18455000e05f400085ab00ee01ac8bd848d09163c3c78886bf0e1e159c32680130a422f3c00b812b094e005402a4017800a001c000806b002201dc0be80131d92331c043851b02260292009c45526c100468d884550012122c2e385c3066214ec8bd85b70385001e0058001000e004c7738013002211542458567091a1c3c00486bf22f6170c2d583310e0e46c4253811720de41c4839906b0c9a1efc095401380221154245917b0012170c2e385b7217e004c19887070205004e002801108aa00242468627122a18dc85f828322f600040038edd1dbe3b8c77780d7004a083401d8b1b002624f44a088f110fe5074270804a802700140008007002242fc76e8edf0012170c776825708aa45ec77785ab10324d8477440118002001c00485ab002210e4227801f002e123c35f82231dd6004c77180191dde442c09240198032002400f8017091e00bc000800704463304008844f01be449428385cd1dda004c2e786fd00521a8c3c58ef105ba3ba42b58098803f0004003805e802f004400480190b9a113c0bc8017229601fc00ec05d01e1005e0028011090e002400c85cd0b9e10440008007003a005c0108edf1dd6004c77686d9003d008600280110012008400c805d0b121e2c2e785cd0b060b740118487082200048ce91b1274601e42339243004e04d42a992ac804f354c6a881d88043028c078401f964a2cbc26a84d3138a2cac5a8401d800a08f48ce80691dd900660028019018a052400f4019800a08b4000802700120044208844f000e3b747758ee71dc6006400e84870e121bcc77889891dde1dfc59384e72329007600280190002004422780071dc63bac76f822d004e002400e85151dde1b343be401d997a330426f4019800a004400080071dd63b7c76e822d004e3bb436c812d0002001c2278ee32ac63bbc01d8ee70012104424386fd1de226243bf808109ce2c9a008c0050002001c004848d003200440188037006a019476e8edf1dd6004c1418eb7050e333c48a8ee3088a2c5c2ea8eef0de60a347764019800a1234017848b0002001c00484190ece00640218041007e41e446b801d0cde022c14181d3235e0cf4010919d1dc63bac77680330ab600ac77440339dd63bbc3b98ee68057001476f80690e92011c77787bf11650076002801900860024020907908321d9c245848d000200ac2e68021003a4674383939303b600cc18b8d471a4e352c6a184031a5e08cc10b80728067122c2468019008600240209079005610643b385cd00420074383802f006611a401c928d096a021201cc48d0032010c004804120f200ac24584190ece1734010801d0e0e16fc32e87390f9d00ce246802b083200bc24f85090fb100760008007003900ae00c80430012010483c84190ece122c2468001000e009c56b84690a5e00ac7718eeb1dd2111458b85d51dde1bcc37e80211dda3bc43df8b1c8057122c0048767091a2b5c234852f018a007e01680548033002420c876709161234031801915ae39aa00cc48d083200640048065199e018c3b3848b0002001c2e6801f00420076660801c8043214429c82dc803f46748d881cd10e1007600485cd122a00bc00080071dc63bac0098eed088a2c7458b85d51dde156c37e88ad1dd10066002806312ca00243b3802f0002001c33781f10506074c0ea875f046207242df919d066a128406d8743038a0ecc27a81ad1dc1001e0368006802f00140f88b870c7e46bc1024007801600140038017003240ea00bc005000e45ec81c801d0dfa1e1c00280170efe45ec00486fd202a45c440f804d0bb6007c01488b90ad60082014c0050012122c208917b202a197c8b8806f09fe19e42a180fb00d200f2010c0051172478c3df8244803f001432f85670b0622e402a87bf01050076002865f003a001c8bd8017207200244fb93e9202a1e1c45c877f03ca1efc0b4401d800a001c8bd9039003240ec36a89f70f0d00660028d27010e) (ReplayFast.packedGroup 1 0x4005803d000a00040038003236600c43d44007800a002c00e40058002046c0008091004500060008043008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35787 : (runProg 6 (evenMask 217) (s35787,get4 s35787 0) p35787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h68 h71 h85 h98 h102 h103 h108 h111
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s35787 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3236 u47 47),(R Z7376 u13 13),(R u1 Z3 1)⟩,⟨Z985,Z5013,Z985,Z985⟩,⟨Z1652,Z5734,Z1652,Z1652⟩,⟨Z2654,(R Z6729 u68 68),Z2654,Z2654⟩⟩,⟨⟨(R u8 (R Z375 u7 7) 8),Z3355,Z7485,(R u8 (R Z375 u7 7) 8)⟩,⟨(R Z1145 u85 85),Z5146,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u8 Z2021 8),(R Z5972 u68 68),(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2792,(R Z6850 u68 68),Z2792,Z2792⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3666,(R Z7712 u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u27 Z1377 27),Z5363,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2307 101),(R Z6236 u13 13),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2895,Z6958,Z2895,Z2895⟩⟩,⟨⟨(R u8 Z785 8),Z3881,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1519,Z5460,Z1519,Z1519⟩,⟨Z2461,Z6478,Z2461,Z2461⟩,⟨Z3073,Z7230,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3273,Z7402,(R u1 Z36 1)⟩,⟨Z1026,Z5033,Z1026,Z1026⟩,⟨Z1765,Z5765,Z1765,Z1765⟩,⟨Z2671,(R (R Z6768 u13 13) u68 68),Z2671,Z2671⟩⟩,⟨⟨Z478,Z3417,Z7521,Z478⟩,⟨(R u8 Z1207 8),Z5190,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u121 Z2100 121),(R Z6005 u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2833,(R Z6870 u68 68),Z2833,Z2833⟩⟩,⟨⟨Z686,Z3745,Z7773,Z686⟩,⟨Z1394,Z5383,Z1394,Z1394⟩,⟨Z2348,(R Z6290 u13 13),Z2348,Z2348⟩,⟨Z2911,Z6990,Z2911,Z2911⟩⟩,⟨⟨(R Z825 u72 72),Z4917,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1543,Z5489,Z1543,Z1543⟩,⟨(R u121 Z2523 121),Z6512,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u57 Z3124 57),(R Z7277 u108 108),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3294,Z7435,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u21 Z1097 21),Z5056,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1826,Z5821,Z1826,Z1826⟩,⟨Z2690,(R Z6789 u68 68),Z2690,Z2690⟩⟩,⟨⟨Z504,Z3522,Z7652,Z504⟩,⟨Z1245,Z5321,Z1245,Z1245⟩,⟨Z2170,Z6044,Z2170,Z2170⟩,⟨Z2860,Z6913,Z2860,Z2860⟩⟩,⟨⟨Z708,Z3813,Z7806,Z708⟩,⟨Z1446,Z5404,Z1446,Z1446⟩,⟨(R Z2376 u102 102),Z6326,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z2944 121),(R Z7018 u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z907,Z4946,Z907,Z907⟩,⟨(R u27 Z1572 27),Z5536,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2578,Z6606,Z2578,Z2578⟩,⟨Z3173,(R (R Z7313 u13 13) u108 108),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3313,Z7462,(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1113,Z5090,Z1113,Z1113⟩,⟨(R u37 Z1880 37),Z5860,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2764,(R (R Z6822 u68 68) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u91 Z558 91),Z3602,Z7683,(R u91 Z558 91)⟩,⟨Z1324,Z5341,Z1324,Z1324⟩,⟨Z2233,Z6088,Z2233,Z2233⟩,⟨Z2876,Z6935,Z2876,Z2876⟩⟩,⟨⟨Z724,Z3835,Z724,Z724⟩,⟨Z1503,Z5431,Z1503,Z1503⟩,⟨(R u111 (R Z2432 u103 103) 111),(R Z6374 u108 108),(R u111 (R Z2432 u103 103) 111),(R u111 (R Z2432 u103 103) 111)⟩,⟨(R u121 Z2977 121),(R Z7180 u13 13),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z932,Z4966,Z932,Z932⟩,⟨Z1626,Z5656,Z1626,Z1626⟩,⟨Z2626,Z6702,Z2626,Z2626⟩,⟨Z3199,(R Z7345 u13 13),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u111 Z3247 111),(R (R Z7381 u13 13) u108 108),(R u1 Z10 1)⟩,⟨Z993,Z5017,Z993,Z993⟩,⟨Z1656,Z5741,Z1656,Z1656⟩,⟨Z2658,(R Z6750 u68 68),Z2658,Z2658⟩⟩,⟨⟨(R Z429 u13 13),Z3373,Z7504,(R Z429 u13 13)⟩,⟨(R u21 Z1152 21),Z5160,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z2058 u102 102) u103 103),(R Z5985 u68 68),(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨(R Z2802 u102 102),(R Z6855 u68 68),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z648,Z3690,Z7719,Z648⟩,⟨(R u91 Z1381 91),Z5367,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u111 (R u101 Z2316 101) 111),(R Z6250 u13 13),(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,⟨Z2899,(R Z6975 u108 108),Z2899,Z2899⟩⟩,⟨⟨(R u8 Z795 8),Z3892,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1526,Z5467,Z1526,Z1526⟩,⟨(R u111 Z2469 111),Z6486,(R u111 Z2469 111),(R u111 Z2469 111)⟩,⟨Z3089,Z7235,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3277,Z7407,(R u1 Z41 1)⟩,⟨(R Z1036 u68 68),Z5039,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1786,Z5776,Z1786,Z1786⟩,⟨Z2675,(R (R Z6773 u13 13) u68 68),Z2675,Z2675⟩⟩,⟨⟨Z484,Z3472,Z7542,Z484⟩,⟨(R u8 Z1218 8),Z5196,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2118,(R Z6014 u68 68),Z2118,Z2118⟩,⟨Z2839,(R Z6878 u68 68),Z2839,Z2839⟩⟩,⟨⟨Z690,Z3756,Z7784,Z690⟩,⟨(R u27 Z1403 27),Z5388,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2353,Z6305,Z2353,Z2353⟩,⟨(R u121 Z2932 121),Z7003,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z830,Z4921,Z830,Z830⟩,⟨Z1547,Z5494,Z1547,Z1547⟩,⟨(R Z2537 u97 97),Z6570,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨(R u121 Z3138 121),(R Z7298 u13 13),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3298,Z7440,(R u8 Z160 8)⟩,⟨(R u21 Z1101 21),Z5076,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1836,Z5841,Z1836,Z1836⟩,⟨Z2697,(R Z6794 u68 68),Z2697,Z2697⟩⟩,⟨⟨Z509,Z3540,Z7661,Z509⟩,⟨(R Z1252 u72 72),Z5325,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u111 Z2207 111),Z6058,(R u111 Z2207 111),(R u111 Z2207 111)⟩,⟨Z2864,(R Z6920 u13 13),Z2864,Z2864⟩⟩,⟨⟨Z712,Z3818,Z7815,Z712⟩,⟨(R Z1470 u13 13),Z5408,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u111 Z2409 111),Z6338,(R u111 Z2409 111),(R u111 Z2409 111)⟩,⟨(R u57 Z2948 57),Z7023,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z913,Z4950,Z913,Z913⟩,⟨(R u91 Z1586 91),Z5576,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u98 Z2583 98),Z6622,(R u98 Z2583 98),(R u98 Z2583 98)⟩,⟨Z3178,(R Z7318 u13 13),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3317,Z7467,(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1133,Z5100,Z1133,Z1133⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z5870,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2775,(R Z6827 u68 68),Z2775,Z2775⟩⟩,⟨⟨Z578,Z3614,Z7697,Z578⟩,⟨Z1345,Z5348,Z1345,Z1345⟩,⟨Z2239,Z6098,Z2239,Z2239⟩,⟨Z2883,Z6940,Z2883,Z2883⟩⟩,⟨⟨(R u71 Z755 71),Z3858,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1507,Z5440,Z1507,Z1507⟩,⟨Z2446,Z6390,Z2446,Z2446⟩,⟨(R u121 Z2981 121),(R Z7186 u13 13),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z941 27),Z4985,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1640,Z5696,Z1640,Z1640⟩,⟨Z2641,(R Z6714 u68 68),Z2641,Z2641⟩,⟨Z3204,(R Z7350 u13 13),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3264,(R Z7387 u13 13),(R u65 Z19 65)⟩,⟨Z1003,Z5024,Z1003,Z1003⟩,⟨(R u98 Z1752 98),Z5747,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2662,(R Z6756 u68 68),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z443 65),Z3380,Z7509,(R u65 Z443 65)⟩,⟨(R u71 Z1180 71),Z5175,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R (R Z2062 u72 72) u103 103),(R Z5994 u68 68),(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨Z2806,(R Z6860 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R Z668 u69 69),Z3716,Z7727,(R Z668 u69 69)⟩,⟨(R u91 Z1385 91),Z5371,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2329,(R Z6262 u13 13),Z2329,Z2329⟩,⟨Z2903,Z6980,Z2903,Z2903⟩⟩,⟨⟨Z807,Z4908,Z807,Z807⟩,⟨Z1535,Z5471,Z1535,Z1535⟩,⟨Z2476,Z6498,Z2476,Z2476⟩,⟨(R Z3101 u108 108),(R Z7241 u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3281,Z7425,(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1040 u68 68),Z5044,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1800,Z5783,Z1800,Z1800⟩,⟨Z2680,(R (R Z6778 u13 13) u68 68),Z2680,Z2680⟩⟩,⟨⟨Z489,Z3493,Z7562,Z489⟩,⟨Z1228,Z5313,Z1228,Z1228⟩,⟨(R u98 Z2148 98),(R Z6024 u68 68),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2847,(R Z6882 u68 68),Z2847,Z2847⟩⟩,⟨⟨Z700,Z3764,Z7794,Z700⟩,⟨(R u91 Z1423 91),Z5394,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2359,Z6314,Z2359,Z2359⟩,⟨(R u121 Z2936 121),Z7008,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4938,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1551,Z5499,Z1551,Z1551⟩,⟨Z2559,Z6580,Z2559,Z2559⟩,⟨(R u121 Z3149 121),(R Z7303 u13 13),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3304,Z7453,(R Z272 u5 5)⟩,⟨(R u21 Z1105 21),Z5081,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u98 Z1847 98),Z5848,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6799 u68 68) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3574,Z7666,(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5333,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2225,Z6070,Z2225,Z2225⟩,⟨Z2868,(R (R Z6925 u13 13) u108 108),Z2868,Z2868⟩⟩,⟨⟨Z716,Z3824,Z7839,Z716⟩,⟨(R Z1494 u85 85),Z5412,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u111 Z2415 111),Z6346,(R u111 Z2415 111),(R u111 Z2415 111)⟩,⟨(R u57 Z2952 57),Z7032,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z921,Z4956,Z921,Z921⟩,⟨(R u91 Z1596 91),Z5601,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2589,(R Z6642 u108 108),Z2589,Z2589⟩,⟨Z3186,(R Z7335 u13 13),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u8 Z367 8),Z3325,(R Z7472 u108 108),(R u8 Z367 8)⟩,⟨Z1137,Z5125,Z1137,Z1137⟩,⟨(R u37 Z1913 37),(R Z5954 u68 68),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2779,(R (R Z6832 u68 68) u108 108),Z2779,Z2779⟩⟩,⟨⟨Z585,Z3642,Z7703,Z585⟩,⟨Z1350,Z5352,Z1350,Z1350⟩,⟨Z2243,Z6186,Z2243,Z2243⟩,⟨Z2887,Z6945,Z2887,Z2887⟩⟩,⟨⟨(R u71 Z761 71),Z3862,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1511,Z5444,Z1511,Z1511⟩,⟨Z2450,Z6458,Z2450,Z2450⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7194,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z967 91),Z4995,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1644,Z5707,Z1644,Z1644⟩,⟨Z2646,(R Z6719 u68 68),Z2646,Z2646⟩,⟨Z3208,(R (R Z7363 u13 13) u108 108),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3268,(R Z7395 u13 13),(R u65 Z26 65)⟩,⟨Z1014,Z5028,Z1014,Z1014⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5751,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2666,(R Z6762 u68 68),Z2666,Z2666⟩⟩,⟨⟨Z459,Z3410,(R Z7515 u108 108),Z459⟩,⟨(R u71 Z1194 71),Z5184,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u57 Z2080 57),(R Z5999 u68 68),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2824,(R (R Z6865 u68 68) u108 108),Z2824,Z2824⟩⟩,⟨⟨Z682,Z3739,Z7732,Z682⟩,⟨(R u91 Z1390 91),Z5378,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2339,(R Z6270 u13 13),Z2339,Z2339⟩,⟨Z2907,(R Z6985 u108 108),Z2907,Z2907⟩⟩,⟨⟨Z816,Z4913,Z816,Z816⟩,⟨Z1539,Z5476,Z1539,Z1539⟩,⟨Z2488,Z6504,Z2488,Z2488⟩,⟨(R u57 Z3106 57),Z7268,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨Z88,Z3288,Z7430,Z88⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5051,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1818,Z5797,Z1818,Z1818⟩,⟨Z2685,(R Z6784 u68 68),Z2685,Z2685⟩⟩,⟨⟨Z496,Z3512,(R Z7636 u108 108),Z496⟩,⟨Z1236,Z5317,Z1236,Z1236⟩,⟨(R u98 Z2161 98),(R Z6040 u13 13),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R Z2856 u103 103),Z6905,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z704,Z3795,(R Z7800 u108 108),Z704⟩,⟨(R u91 Z1427 91),Z5400,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2367,Z6319,Z2367,Z2367⟩,⟨(R u121 Z2940 121),Z7013,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z898,Z4942,Z898,Z898⟩,⟨(R u27 Z1564 27),Z5503,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2571,Z6594,Z2571,Z2571⟩,⟨Z3160,(R Z7308 u13 13),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3309,Z7458,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1109,Z5085,Z1109,Z1109⟩,⟨(R u37 Z1873 37),Z5853,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u101 Z2738 101),(R Z6805 u68 68),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3591,Z7675,(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5337,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2229,(R Z6076 u108 108),Z2229,Z2229⟩,⟨Z2872,(R Z6930 u13 13),Z2872,Z2872⟩⟩,⟨⟨Z720,Z3828,Z7851,Z720⟩,⟨(R Z1499 u85 85),Z5416,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u111 Z2424 111),Z6358,(R u111 Z2424 111),(R u111 Z2424 111)⟩,⟨(R u121 Z2973 121),Z7036,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z926,Z4962,Z926,Z926⟩,⟨Z1620,Z5643,Z1620,Z1620⟩,⟨Z2613,Z6690,Z2613,Z2613⟩,⟨Z3195,(R Z7340 u13 13),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u8 Z371 8),Z3341,Z7477,(R u8 Z371 8)⟩,⟨Z1141,Z5140,Z1141,Z1141⟩,⟨(R u37 Z1961 37),(R (R Z5966 u13 13) u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2784,(R Z6837 u68 68),Z2784,Z2784⟩⟩,⟨⟨(R Z612 u68 68),Z3651,Z7708,(R Z612 u68 68)⟩,⟨Z1355,Z5359,Z1355,Z1355⟩,⟨(R u37 Z2281 37),Z6226,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2891,Z6953,Z2891,Z2891⟩⟩,⟨⟨(R u111 (R u71 Z768 71) 111),Z3873,(R u111 (R u71 Z768 71) 111),(R u111 (R u71 Z768 71) 111)⟩,⟨Z1515,Z5456,Z1515,Z1515⟩,⟨Z2454,(R Z6466 u108 108),Z2454,Z2454⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7203,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z977 91),Z5005,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1648,Z5721,Z1648,Z1648⟩,⟨Z2650,(R (R Z6724 u68 68) u108 108),Z2650,Z2650⟩,⟨Z3213,(R Z7371 u13 13),Z3213,Z3213⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u111 Z3240 111),(R (R Z7377 u13 13) u108 108),(R u1 Z5 1)⟩,⟨Z989,Z5014,Z989,Z989⟩,⟨Z1653,Z5735,Z1653,Z1653⟩,⟨Z2655,(R Z6730 u68 68),Z2655,Z2655⟩⟩,⟨⟨Z406,Z3357,Z7486,Z406⟩,⟨(R Z1146 u85 85),Z5151,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u8 Z2027 8),(R Z5974 u68 68),(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2794,(R Z6852 u68 68),Z2794,Z2794⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3668,(R Z7714 u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u91 Z1378 91),Z5364,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2310 101),(R Z6238 u13 13),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2896,Z6971,Z2896,Z2896⟩⟩,⟨⟨(R u8 Z786 8),Z3884,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1520,Z5461,Z1520,Z1520⟩,⟨(R u111 Z2463 111),Z6480,(R u111 Z2463 111),(R u111 Z2463 111)⟩,⟨Z3074,(R Z7231 u108 108),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3274,Z7403,(R u1 Z37 1)⟩,⟨Z1028,Z5036,Z1028,Z1028⟩,⟨Z1770,Z5771,Z1770,Z1770⟩,⟨Z2672,(R (R Z6770 u13 13) u68 68),Z2672,Z2672⟩⟩,⟨⟨Z480,Z3418,Z7531,Z480⟩,⟨(R u8 Z1209 8),Z5191,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u121 Z2106 121),(R Z6006 u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2834,(R Z6871 u68 68),Z2834,Z2834⟩⟩,⟨⟨Z687,Z3746,Z7774,Z687⟩,⟨(R u27 Z1395 27),Z5385,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2350,Z6294,Z2350,Z2350⟩,⟨(R u57 Z2929 57),Z6991,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z827 u72 72),Z4918,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1544,Z5490,Z1544,Z1544⟩,⟨(R u121 Z2525 121),Z6518,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u121 Z3132 121),(R Z7293 u13 13),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3295,Z7436,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u21 Z1098 21),Z5062,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1827,Z5828,Z1827,Z1827⟩,⟨Z2692,(R Z6790 u68 68),Z2692,Z2692⟩⟩,⟨⟨Z506,Z3524,Z7654,Z506⟩,⟨(R Z1248 u72 72),Z5322,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2172,Z6046,Z2172,Z2172⟩,⟨Z2861,Z6915,Z2861,Z2861⟩⟩,⟨⟨Z709,Z3814,Z7807,Z709⟩,⟨Z1447,Z5405,Z1447,Z1447⟩,⟨(R Z2377 u102 102),Z6328,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z2945 121),(R Z7019 u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z908,Z4947,Z908,Z908⟩,⟨(R u91 Z1580 91),Z5540,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u98 Z2579 98),Z6614,(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3174,(R Z7314 u13 13),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z3314,Z7464,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1114,Z5091,Z1114,Z1114⟩,⟨(R u37 Z1885 37),Z5863,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2767,(R Z6823 u68 68),Z2767,Z2767⟩⟩,⟨⟨Z565,Z3603,Z7684,Z565⟩,⟨Z1329,Z5342,Z1329,Z1329⟩,⟨Z2234,Z6090,Z2234,Z2234⟩,⟨Z2877,Z6937,Z2877,Z2877⟩⟩,⟨⟨Z751,Z3840,Z751,Z751⟩,⟨Z1504,Z5432,Z1504,Z1504⟩,⟨(R u111 (R Z2433 u103 103) 111),Z6378,(R u111 (R Z2433 u103 103) 111),(R u111 (R Z2433 u103 103) 111)⟩,⟨(R u121 Z2978 121),(R (R Z7181 u13 13) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z933,Z4970,Z933,Z933⟩,⟨Z1628,Z5661,Z1628,Z1628⟩,⟨Z2627,Z6704,Z2627,Z2627⟩,⟨Z3200,(R (R Z7346 u13 13) u108 108),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u111 Z3251 111),(R Z7384 u13 13),(R u1 Z15 1)⟩,⟨Z1000,Z5018,Z1000,Z1000⟩,⟨Z1657,Z5743,Z1657,Z1657⟩,⟨Z2659,(R Z6752 u68 68),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z434 65),Z3375,(R Z7505 u108 108),(R u65 Z434 65)⟩,⟨(R u21 Z1161 21),Z5161,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R Z5986 u68 68),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R Z2803 u102 102),(R (R Z6856 u68 68) u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z650,Z3691,Z7720,Z650⟩,⟨(R u91 Z1382 91),Z5368,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u111 (R u101 Z2317 101) 111),(R Z6252 u13 13),(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,⟨Z2900,Z6976,Z2900,Z2900⟩⟩,⟨⟨(R u8 Z797 8),Z4307,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1529,Z5468,Z1529,Z1529⟩,⟨(R u111 Z2470 111),Z6488,(R u111 Z2470 111),(R u111 Z2470 111)⟩,⟨Z3096,Z7237,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3278,Z7408,(R u1 Z43 1)⟩,⟨Z1037,Z5040,Z1037,Z1037⟩,⟨Z1787,Z5779,Z1787,Z1787⟩,⟨Z2676,(R (R Z6775 u13 13) u68 68),Z2676,Z2676⟩⟩,⟨⟨Z485,Z3488,(R Z7548 u108 108),Z485⟩,⟨(R u8 Z1220 8),Z5256,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2129,(R Z6016 u68 68),Z2129,Z2129⟩,⟨Z2841,(R Z6879 u68 68),Z2841,Z2841⟩⟩,⟨⟨Z691,Z3758,Z7785,Z691⟩,⟨(R u27 Z1404 27),Z5390,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2354,Z6306,Z2354,Z2354⟩,⟨(R u121 Z2933 121),Z7005,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4922,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1548,Z5496,Z1548,Z1548⟩,⟨Z2541,Z6572,Z2541,Z2541⟩,⟨(R u121 Z3142 121),(R Z7299 u13 13),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨Z165,Z3299,Z7441,Z165⟩,⟨(R u21 Z1102 21),Z5077,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1837,Z5844,Z1837,Z1837⟩,⟨Z2700,(R Z6795 u68 68),Z2700,Z2700⟩⟩,⟨⟨Z510,Z3545,Z7663,Z510⟩,⟨(R Z1253 u72 72),Z5326,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u111 Z2209 111),Z6066,(R u111 Z2209 111),(R u111 Z2209 111)⟩,⟨Z2865,(R Z6921 u13 13),Z2865,Z2865⟩⟩,⟨⟨Z713,Z3820,Z7816,Z713⟩,⟨Z1476,Z5409,Z1476,Z1476⟩,⟨(R u111 Z2411 111),Z6340,(R u111 Z2411 111),(R u111 Z2411 111)⟩,⟨(R u57 Z2949 57),Z7025,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z914,Z4951,Z914,Z914⟩,⟨(R u91 Z1590 91),Z5587,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u98 Z2584 98),Z6624,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3179,(R Z7319 u13 13),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u8 Z364 8),Z3319,(R Z7468 u108 108),(R u8 Z364 8)⟩,⟨Z1134,Z5115,Z1134,Z1134⟩,⟨(R u37 Z1907 37),Z5871,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2776,(R Z6828 u68 68),Z2776,Z2776⟩⟩,⟨⟨Z580,Z3615,(R Z7698 u108 108),Z580⟩,⟨Z1347,Z5349,Z1347,Z1347⟩,⟨Z2240,Z6100,Z2240,Z2240⟩,⟨Z2884,Z6942,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z758 71),Z3859,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1508,Z5441,Z1508,Z1508⟩,⟨Z2447,Z6394,Z2447,Z2447⟩,⟨(R u121 Z2982 121),Z7190,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z945 27),Z4986,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1641,Z5700,Z1641,Z1641⟩,⟨Z2642,(R (R Z6715 u13 13) u68 68),Z2642,Z2642⟩,⟨Z3205,(R Z7351 u13 13),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3265,(R Z7392 u13 13),(R u65 Z21 65)⟩,⟨Z1004,Z5025,Z1004,Z1004⟩,⟨(R u98 Z1753 98),Z5748,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2663,(R Z6758 u68 68),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z447 65),Z3394,Z7511,(R u65 Z447 65)⟩,⟨(R u71 Z1182 71),Z5179,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2064,(R Z5996 u68 68),Z2064,Z2064⟩,⟨Z2811,(R Z6861 u68 68),Z2811,Z2811⟩⟩,⟨⟨(R Z669 u69 69),Z3726,Z7729,(R Z669 u69 69)⟩,⟨(R u91 Z1387 91),Z5372,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2332,(R Z6263 u13 13),Z2332,Z2332⟩,⟨Z2904,Z6981,Z2904,Z2904⟩⟩,⟨⟨Z810,Z4910,Z810,Z810⟩,⟨Z1536,Z5472,Z1536,Z1536⟩,⟨Z2477,Z6501,Z2477,Z2477⟩,⟨(R Z3102 u108 108),Z7257,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3282,Z7426,(R u65 Z69 65)⟩,⟨(R Z1041 u68 68),Z5045,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5786,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2681,(R Z6779 u68 68),Z2681,Z2681⟩⟩,⟨⟨Z491,Z3495,Z7563,Z491⟩,⟨Z1229,Z5314,Z1229,Z1229⟩,⟨Z2150,(R Z6026 u68 68),Z2150,Z2150⟩,⟨Z2850,(R Z6883 u68 68),Z2850,Z2850⟩⟩,⟨⟨Z701,Z3775,Z7795,Z701⟩,⟨(R u91 Z1424 91),Z5397,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2361,Z6316,Z2361,Z2361⟩,⟨(R u121 Z2937 121),(R Z7009 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4939,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1552,Z5500,Z1552,Z1552⟩,⟨(R Z2565 u34 34),Z6586,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨(R u121 Z3150 121),(R Z7304 u13 13),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨Z290,Z3305,(R Z7454 u108 108),Z290⟩,⟨Z1106,Z5082,Z1106,Z1106⟩,⟨Z1850,Z5850,Z1850,Z1850⟩,⟨(R u101 Z2729 101),(R Z6800 u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3575,(R Z7669 u108 108),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5334,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2226,Z6071,Z2226,Z2226⟩,⟨Z2869,(R Z6926 u13 13),Z2869,Z2869⟩⟩,⟨⟨Z717,Z3825,Z7840,Z717⟩,⟨(R Z1495 u85 85),Z5413,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u111 Z2418 111),Z6348,(R u111 Z2418 111),(R u111 Z2418 111)⟩,⟨(R u57 Z2953 57),Z7033,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z922,Z4957,Z922,Z922⟩,⟨(R u91 Z1597 91),Z5606,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,(R Z6646 u108 108),Z2594,Z2594⟩,⟨Z3188,(R (R Z7336 u13 13) u108 108),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u8 Z368 8),Z3326,(R Z7473 u108 108),(R u8 Z368 8)⟩,⟨Z1138,Z5127,Z1138,Z1138⟩,⟨(R u37 Z1914 37),(R Z5955 u68 68),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2780,(R Z6833 u68 68),Z2780,Z2780⟩⟩,⟨⟨Z588,Z3644,Z7704,Z588⟩,⟨Z1351,Z5353,Z1351,Z1351⟩,⟨Z2245,Z6198,Z2245,Z2245⟩,⟨Z2888,Z6947,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z764 71),Z3863,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1512,Z5447,Z1512,Z1512⟩,⟨Z2451,Z6460,Z2451,Z2451⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7195 u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z970 91),Z4998,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1645,Z5712,Z1645,Z1645⟩,⟨Z2647,(R Z6720 u68 68),Z2647,Z2647⟩,⟨Z3209,(R Z7364 u13 13),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3269,(R Z7396 u13 13),(R u65 Z31 65)⟩,⟨Z1016,Z5029,Z1016,Z1016⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5752,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2667,(R (R Z6764 u13 13) u68 68),Z2667,Z2667⟩⟩,⟨⟨Z462,Z3412,Z7516,Z462⟩,⟨(R Z1196 u85 85),Z5187,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u57 Z2083 57),(R Z6000 u68 68),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2827,(R (R Z6866 u68 68) u108 108),Z2827,Z2827⟩⟩,⟨⟨Z683,Z3741,(R Z7769 u108 108),Z683⟩,⟨(R u91 Z1391 91),Z5379,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2341,(R Z6271 u13 13),Z2341,Z2341⟩,⟨Z2908,Z6986,Z2908,Z2908⟩⟩,⟨⟨Z819,Z4914,Z819,Z819⟩,⟨Z1540,Z5478,Z1540,Z1540⟩,⟨(R u57 Z2490 57),(R Z6506 u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u57 Z3111 57),Z7269,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3290,Z7431,(R u1 Z92 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5052,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1823,Z5799,Z1823,Z1823⟩,⟨Z2686,(R Z6785 u68 68),Z2686,Z2686⟩⟩,⟨⟨Z498,Z3517,Z7637,Z498⟩,⟨Z1238,Z5318,Z1238,Z1238⟩,⟨Z2162,Z6041,Z2162,Z2162⟩,⟨(R Z2857 u103 103),Z6908,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z705,Z3799,(R Z7801 u108 108),Z705⟩,⟨(R u91 Z1428 91),Z5401,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2368,Z6320,Z2368,Z2368⟩,⟨(R u121 Z2941 121),Z7014,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z901,Z4943,Z901,Z901⟩,⟨(R u27 Z1566 27),Z5504,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u98 Z2573 98),Z6598,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3166,(R Z7309 u13 13),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3310,Z7459,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1110,Z5086,Z1110,Z1110⟩,⟨(R u37 Z1875 37),Z5854,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u101 Z2740 101),(R Z6818 u68 68),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3596,Z7676,(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5338,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2230,Z6078,Z2230,Z2230⟩,⟨Z2873,(R Z6931 u13 13),Z2873,Z2873⟩⟩,⟨⟨Z721,Z3829,Z721,Z721⟩,⟨Z1500,Z5417,Z1500,Z1500⟩,⟨(R u111 Z2427 111),Z6366,(R u111 Z2427 111),(R u111 Z2427 111)⟩,⟨(R u121 Z2974 121),(R Z7173 u13 13),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z927,Z4963,Z927,Z927⟩,⟨Z1621,Z5647,Z1621,Z1621⟩,⟨Z2616,Z6694,Z2616,Z2616⟩,⟨Z3196,(R Z7341 u13 13),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u8 Z372 8),Z3351,Z7478,(R u8 Z372 8)⟩,⟨(R Z1142 u85 85),Z5141,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1970 37),(R (R Z5968 u13 13) u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2786,(R Z6838 u68 68),Z2786,Z2786⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3661,Z7709,(R (R Z613 u68 68) u108 108)⟩,⟨Z1356,Z5360,Z1356,Z1356⟩,⟨(R u37 Z2284 37),(R Z6233 u13 13),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2892,Z6955,Z2892,Z2892⟩⟩,⟨⟨(R u111 (R u71 Z770 71) 111),Z3874,(R u111 (R u71 Z770 71) 111),(R u111 (R u71 Z770 71) 111)⟩,⟨Z1516,Z5457,Z1516,Z1516⟩,⟨Z2455,(R Z6468 u108 108),Z2455,Z2455⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7207,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z979 91),Z5008,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1649,Z5728,Z1649,Z1649⟩,⟨Z2651,(R Z6725 u68 68),Z2651,Z2651⟩,⟨Z3220,(R Z7373 u13 13),Z3220,Z3220⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u111 Z3245 111),(R (R Z7379 u13 13) u108 108),(R u1 Z6 1)⟩,⟨Z990,Z5015,Z990,Z990⟩,⟨Z1654,Z5736,Z1654,Z1654⟩,⟨Z2656,(R (R Z6748 u13 13) u68 68),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z408 1),Z3359,Z7487,(R u1 Z408 1)⟩,⟨Z1147,Z5152,Z1147,Z1147⟩,⟨Z2032,(R Z5982 u68 68),Z2032,Z2032⟩,⟨Z2797,(R Z6853 u68 68),Z2797,Z2797⟩⟩,⟨⟨Z645,Z3670,(R Z7715 u108 108),Z645⟩,⟨(R u91 Z1379 91),Z5365,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2311 101),(R Z6246 u13 13),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2897,Z6973,Z2897,Z2897⟩⟩,⟨⟨(R u8 Z792 8),Z3888,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1522,Z5462,Z1522,Z1522⟩,⟨(R u111 Z2464 111),Z6482,(R u111 Z2464 111),(R u111 Z2464 111)⟩,⟨Z3075,Z7232,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3275,(R Z7404 u108 108),(R u1 Z38 1)⟩,⟨Z1030,Z5037,Z1030,Z1030⟩,⟨Z1773,Z5774,Z1773,Z1773⟩,⟨Z2673,(R (R Z6771 u13 13) u68 68),Z2673,Z2673⟩⟩,⟨⟨Z481,Z3420,Z7536,Z481⟩,⟨(R u8 Z1211 8),Z5192,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2112 u97 97),(R Z6007 u68 68),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2836,(R Z6872 u68 68),Z2836,Z2836⟩⟩,⟨⟨Z688,Z3747,Z7775,Z688⟩,⟨(R u27 Z1398 27),Z5386,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2351,Z6302,Z2351,Z2351⟩,⟨(R u121 Z2930 121),Z7001,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4919,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1545,Z5491,Z1545,Z1545⟩,⟨(R u121 Z2529 121),Z6526,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u121 Z3136 121),(R Z7295 u13 13),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3296,(R Z7437 u108 108),(R u8 Z158 8)⟩,⟨(R u21 Z1099 21),Z5073,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1828,Z5838,Z1828,Z1828⟩,⟨Z2693,(R Z6791 u68 68),Z2693,Z2693⟩⟩,⟨⟨Z507,Z3525,Z7659,Z507⟩,⟨(R Z1250 u72 72),Z5323,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2179,Z6054,Z2179,Z2179⟩,⟨Z2862,(R Z6917 u13 13),Z2862,Z2862⟩⟩,⟨⟨Z710,Z3816,Z7812,Z710⟩,⟨(R u21 Z1449 21),Z5406,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z2379 u102 102),Z6334,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z2946,(R Z7020 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z909,Z4948,Z909,Z909⟩,⟨(R u91 Z1584 91),Z5572,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2580,Z6618,Z2580,Z2580⟩,⟨Z3175,(R Z7316 u13 13),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z3315,Z7465,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1115,Z5096,Z1115,Z1115⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5864,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2770,(R Z6825 u68 68),Z2770,Z2770⟩⟩,⟨⟨Z574,Z3604,Z7686,Z574⟩,⟨Z1330,Z5345,Z1330,Z1330⟩,⟨Z2235,Z6094,Z2235,Z2235⟩,⟨Z2878,Z6938,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z752 71),Z3841,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1505,Z5433,Z1505,Z1505⟩,⟨(R u111 (R Z2434 u103 103) 111),Z6386,(R u111 (R Z2434 u103 103) 111),(R u111 (R Z2434 u103 103) 111)⟩,⟨(R u121 Z2979 121),(R Z7182 u13 13),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z934,Z4981,Z934,Z934⟩,⟨Z1629,Z5678,Z1629,Z1629⟩,⟨Z2632,Z6706,Z2632,Z2632⟩,⟨Z3201,(R Z7347 u13 13),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u111 Z3257 111),(R Z7385 u13 13),(R u1 Z17 1)⟩,⟨Z1001,Z5021,Z1001,Z1001⟩,⟨Z1658,Z5744,Z1658,Z1658⟩,⟨Z2660,(R Z6753 u68 68),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z437 65),Z3376,Z7506,(R u65 Z437 65)⟩,⟨(R u21 Z1163 21),Z5162,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),(R Z5987 u68 68),(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R Z2804 u102 102),(R Z6857 u68 68),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z665 u69 69),Z3694,Z7721,(R Z665 u69 69)⟩,⟨(R u91 Z1383 91),Z5369,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2320 101),(R Z6258 u13 13),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2901,Z6978,Z2901,Z2901⟩⟩,⟨⟨Z800,Z4905,Z800,Z800⟩,⟨Z1532,Z5469,Z1532,Z1532⟩,⟨(R u111 Z2471 111),Z6490,(R u111 Z2471 111),(R u111 Z2471 111)⟩,⟨(R Z3099 u108 108),Z7239,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3279,Z7409,(R u65 Z66 65)⟩,⟨(R Z1038 u68 68),Z5042,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1788,Z5780,Z1788,Z1788⟩,⟨Z2677,(R (R Z6776 u13 13) u68 68),Z2677,Z2677⟩⟩,⟨⟨Z486,Z3489,Z7553,Z486⟩,⟨(R u8 Z1221 8),Z5266,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2130,(R Z6018 u68 68),Z2130,Z2130⟩,⟨Z2843,(R Z6880 u68 68),Z2843,Z2843⟩⟩,⟨⟨Z698,Z3760,Z7786,Z698⟩,⟨(R u91 Z1421 91),Z5392,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2355,Z6307,Z2355,Z2355⟩,⟨(R u121 Z2934 121),Z7006,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4935,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1549,Z5497,Z1549,Z1549⟩,⟨Z2548,(R Z6576 u108 108),Z2548,Z2548⟩,⟨(R u121 Z3143 121),(R (R Z7300 u13 13) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z247,Z3301,Z7442,Z247⟩,⟨(R u21 Z1103 21),Z5078,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1838,Z5845,Z1838,Z1838⟩,⟨(R u37 Z2703 37),(R Z6797 u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z511,Z3546,Z7664,Z511⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5327,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2220 u108 108),Z6068,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2866,(R Z6923 u13 13),Z2866,Z2866⟩⟩,⟨⟨Z714,Z3821,Z7817,Z714⟩,⟨Z1477,Z5410,Z1477,Z1477⟩,⟨(R u111 Z2412 111),Z6342,(R u111 Z2412 111),(R u111 Z2412 111)⟩,⟨(R u57 Z2950 57),Z7026,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z916,Z4953,Z916,Z916⟩,⟨(R u91 Z1591 91),Z5591,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u98 Z2586 98),Z6626,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3180,(R Z7332 u13 13),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u8 Z365 8),Z3321,(R Z7470 u108 108),(R u8 Z365 8)⟩,⟨Z1135,Z5116,Z1135,Z1135⟩,⟨(R u37 Z1908 37),Z5872,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2777,(R Z6830 u68 68),Z2777,Z2777⟩⟩,⟨⟨Z581,Z3616,Z7699,Z581⟩,⟨Z1348,Z5350,Z1348,Z1348⟩,⟨Z2241,(R Z6170 u13 13),Z2241,Z2241⟩,⟨Z2885,Z6943,Z2885,Z2885⟩⟩,⟨⟨(R u111 (R u71 Z759 71) 111),Z3860,(R u111 (R u71 Z759 71) 111),(R u111 (R u71 Z759 71) 111)⟩,⟨Z1509,Z5442,Z1509,Z1509⟩,⟨Z2448,Z6398,Z2448,Z2448⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7191,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u27 Z954 27),Z4987,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1642,Z5703,Z1642,Z1642⟩,⟨Z2644,(R Z6716 u68 68),Z2644,Z2644⟩,⟨Z3206,(R Z7352 u13 13),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3266,(R Z7393 u13 13),(R u65 Z22 65)⟩,⟨Z1005,Z5026,Z1005,Z1005⟩,⟨(R u98 Z1754 98),Z5749,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2664,(R Z6760 u68 68),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z450 65),Z3399,Z7513,(R u65 Z450 65)⟩,⟨(R u71 Z1184 71),Z5180,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u57 Z2067 57),(R Z5997 u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2813,(R Z6862 u68 68),Z2813,Z2813⟩⟩,⟨⟨(R Z670 u69 69),Z3727,Z7730,(R Z670 u69 69)⟩,⟨(R u91 Z1388 91),Z5376,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2333,(R Z6264 u13 13),Z2333,Z2333⟩,⟨Z2905,Z6983,Z2905,Z2905⟩⟩,⟨⟨Z813,Z4911,Z813,Z813⟩,⟨Z1537,Z5473,Z1537,Z1537⟩,⟨Z2481,Z6502,Z2481,Z2481⟩,⟨(R Z3103 u108 108),(R Z7265 u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3283,(R Z7427 u108 108),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5047,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5789,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2683,(R Z6781 u68 68),Z2683,Z2683⟩⟩,⟨⟨Z492,Z3496,Z7634,Z492⟩,⟨Z1231,Z5315,Z1231,Z1231⟩,⟨(R u98 Z2152 98),(R Z6028 u68 68),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R Z2853 u103 103),(R Z6901 u13 13),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z702,Z3784,(R Z7797 u108 108),Z702⟩,⟨(R u91 Z1425 91),Z5398,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2362,Z6317,Z2362,Z2362⟩,⟨(R u121 Z2938 121),Z7010,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4940,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1554 27),Z5501,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2568,Z6590,Z2568,Z2568⟩,⟨Z3155,(R Z7305 u13 13),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3307,Z7455,(R (R Z294 u69 69) u72 72)⟩,⟨Z1107,Z5083,Z1107,Z1107⟩,⟨(R u98 Z1856 98),Z5851,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u101 Z2732 101),(R Z6802 u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3579,(R Z7672 u108 108),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5335,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2227,Z6072,Z2227,Z2227⟩,⟨Z2870,(R Z6928 u13 13),Z2870,Z2870⟩⟩,⟨⟨Z718,Z3826,Z7842,Z718⟩,⟨Z1496,Z5414,Z1496,Z1496⟩,⟨(R u111 Z2420 111),Z6354,(R u111 Z2420 111),(R u111 Z2420 111)⟩,⟨(R u57 Z2954 57),Z7034,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z924,Z4958,Z924,Z924⟩,⟨(R u91 Z1598 91),Z5630,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2600,Z6666,Z2600,Z2600⟩,⟨Z3193,(R Z7337 u13 13),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u8 Z369 8),Z3327,Z7475,(R u8 Z369 8)⟩,⟨Z1139,Z5136,Z1139,Z1139⟩,⟨(R u37 Z1915 37),(R Z5956 u68 68),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2781,(R Z6835 u68 68),Z2781,Z2781⟩⟩,⟨⟨Z592,Z3645,(R Z7705 u108 108),Z592⟩,⟨Z1352,Z5356,Z1352,Z1352⟩,⟨Z2249,Z6202,Z2249,Z2249⟩,⟨Z2889,Z6950,Z2889,Z2889⟩⟩,⟨⟨(R u111 (R u71 Z765 71) 111),Z3866,(R u111 (R u71 Z765 71) 111),(R u111 (R u71 Z765 71) 111)⟩,⟨Z1513,Z5452,Z1513,Z1513⟩,⟨Z2452,Z6462,Z2452,Z2452⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7199,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z971 91),Z5000,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1646,Z5714,Z1646,Z1646⟩,⟨Z2648,(R Z6722 u68 68),Z2648,Z2648⟩,⟨Z3210,(R Z7367 u13 13),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3270,Z7399,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1019,Z5031,Z1019,Z1019⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5761,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2668,(R (R Z6765 u13 13) u68 68),Z2668,Z2668⟩⟩,⟨⟨Z471,Z3413,Z7518,Z471⟩,⟨Z1201,Z5188,Z1201,Z1201⟩,⟨(R u121 Z2093 121),(R (R Z6002 u68 68) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2829,(R (R Z6867 u68 68) u108 108),Z2829,Z2829⟩⟩,⟨⟨Z684,Z3742,Z7770,Z684⟩,⟨(R u91 Z1392 91),Z5380,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2342,(R Z6282 u13 13),Z2342,Z2342⟩,⟨Z2909,Z6988,Z2909,Z2909⟩⟩,⟨⟨Z822,Z4915,Z822,Z822⟩,⟨Z1541,Z5485,Z1541,Z1541⟩,⟨(R u121 Z2516 121),(R Z6508 u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u57 Z3112 57),Z7271,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3291,Z7432,(R u1 Z103 1)⟩,⟨Z1095,Z5053,Z1095,Z1095⟩,⟨Z1824,Z5800,Z1824,Z1824⟩,⟨Z2687,(R (R Z6786 u68 68) u108 108),Z2687,Z2687⟩⟩,⟨⟨Z499,Z3519,Z7640,Z499⟩,⟨Z1240,Z5319,Z1240,Z1240⟩,⟨(R u98 Z2163 98),Z6042,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R Z2858 u103 103),Z6909,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z706,Z3810,(R Z7802 u108 108),Z706⟩,⟨(R u91 Z1429 91),Z5402,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2371,(R Z6322 u108 108),Z2371,Z2371⟩,⟨(R u121 Z2942 121),Z7015,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z904,Z4944,Z904,Z904⟩,⟨(R u27 Z1570 27),Z5506,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2574,(R Z6602 u108 108),Z2574,Z2574⟩,⟨Z3169,(R Z7311 u13 13),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z3311,Z7460,(R (R Z298 u69 69) u102 102)⟩,⟨Z1111,Z5087,Z1111,Z1111⟩,⟨(R u37 Z1876 37),Z5857,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2748 u85 85),(R Z6820 u68 68),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z554 91),Z3598,Z7677,(R u91 Z554 91)⟩,⟨Z1307,Z5339,Z1307,Z1307⟩,⟨Z2231,Z6080,Z2231,Z2231⟩,⟨Z2874,Z6932,Z2874,Z2874⟩⟩,⟨⟨Z722,Z3830,Z722,Z722⟩,⟨Z1501,Z5424,Z1501,Z1501⟩,⟨(R u111 (R Z2429 u103 103) 111),Z6370,(R u111 (R Z2429 u103 103) 111),(R u111 (R Z2429 u103 103) 111)⟩,⟨(R u121 Z2975 121),(R Z7176 u13 13),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z930,Z4964,Z930,Z930⟩,⟨Z1622,Z5648,Z1622,Z1622⟩,⟨Z2621,Z6698,Z2621,Z2621⟩,⟨Z3197,(R Z7342 u13 13),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u8 Z373 8),Z3352,Z7483,(R u8 Z373 8)⟩,⟨(R Z1143 u85 85),Z5143,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2011,(R Z5969 u68 68),Z2011,Z2011⟩,⟨Z2788,(R Z6848 u68 68),Z2788,Z2788⟩⟩,⟨⟨(R Z614 u108 108),Z3663,Z7710,(R Z614 u108 108)⟩,⟨Z1357,Z5361,Z1357,Z1357⟩,⟨(R (R Z2299 u13 13) u47 47),(R Z6234 u13 13),(R (R Z2299 u13 13) u47 47),(R (R Z2299 u13 13) u47 47)⟩,⟨Z2893,Z6956,Z2893,Z2893⟩⟩,⟨⟨Z777,Z3875,Z777,Z777⟩,⟨Z1517,Z5458,Z1517,Z1517⟩,⟨(R Z2458 u47 47),Z6470,(R Z2458 u47 47),(R Z2458 u47 47)⟩,⟨Z3052,Z7211,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z980 91),Z5009,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1650,Z5729,Z1650,Z1650⟩,⟨Z2652,(R Z6727 u68 68),Z2652,Z2652⟩,⟨Z3233,(R Z7374 u13 13),Z3233,Z3233⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3246,(R (R Z7380 u13 13) u108 108),(R u1 Z9 1)⟩,⟨Z992,Z5016,Z992,Z992⟩,⟨Z1655,Z5737,Z1655,Z1655⟩,⟨Z2657,(R Z6749 u68 68),Z2657,Z2657⟩⟩,⟨⟨(R u1 Z415 1),Z3372,Z7488,(R u1 Z415 1)⟩,⟨Z1148,Z5154,Z1148,Z1148⟩,⟨Z2054,(R Z5984 u68 68),Z2054,Z2054⟩,⟨(R Z2800 u102 102),(R Z6854 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z647,Z3689,(R Z7716 u108 108),Z647⟩,⟨(R u91 Z1380 91),Z5366,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u111 (R u101 Z2313 101) 111),(R Z6249 u13 13),(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,⟨Z2898,Z6974,Z2898,Z2898⟩⟩,⟨⟨(R u8 Z794 8),Z3890,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1524,Z5463,Z1524,Z1524⟩,⟨(R u111 Z2465 111),Z6484,(R u111 Z2465 111),(R u111 Z2465 111)⟩,⟨Z3076,Z7234,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3276,Z7405,(R u1 Z40 1)⟩,⟨Z1033,Z5038,Z1033,Z1033⟩,⟨Z1782,Z5775,Z1782,Z1782⟩,⟨Z2674,(R (R (R Z6772 u13 13) u68 68) u108 108),Z2674,Z2674⟩⟩,⟨⟨Z482,Z3437,(R Z7539 u108 108),Z482⟩,⟨(R u8 Z1213 8),Z5195,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2117,(R Z6008 u68 68),Z2117,Z2117⟩,⟨Z2837,(R Z6873 u68 68),Z2837,Z2837⟩⟩,⟨⟨Z689,Z3749,Z7783,Z689⟩,⟨(R u27 Z1401 27),Z5387,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2352,Z6304,Z2352,Z2352⟩,⟨(R u121 Z2931 121),(R Z7002 u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4920,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1546,Z5492,Z1546,Z1546⟩,⟨(R u121 Z2532 121),Z6528,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u121 Z3137 121),(R Z7296 u13 13),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3297,Z7438,(R u8 Z159 8)⟩,⟨(R u21 Z1100 21),Z5075,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1835,Z5840,Z1835,Z1835⟩,⟨Z2695,(R Z6792 u68 68),Z2695,Z2695⟩⟩,⟨⟨Z508,Z3539,(R Z7660 u108 108),Z508⟩,⟨(R Z1251 u72 72),Z5324,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2193 u47 47),Z6056,(R Z2193 u47 47),(R Z2193 u47 47)⟩,⟨Z2863,(R Z6918 u13 13),Z2863,Z2863⟩⟩,⟨⟨Z711,Z3817,Z7813,Z711⟩,⟨(R u21 Z1456 21),Z5407,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R Z2380 u102 102),Z6336,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z2947 57),(R Z7021 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z910,Z4949,Z910,Z910⟩,⟨(R u91 Z1585 91),Z5574,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u98 Z2581 98),Z6620,(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨Z3176,(R Z7317 u13 13),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z3316,Z7466,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1132,Z5098,Z1132,Z1132⟩,⟨(R u101 Z1901 101),Z5869,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2774,(R Z6826 u68 68),Z2774,Z2774⟩⟩,⟨⟨Z576,Z3613,Z7687,Z576⟩,⟨Z1344,Z5346,Z1344,Z1344⟩,⟨Z2236,Z6096,Z2236,Z2236⟩,⟨Z2879,(R Z6939 u108 108),Z2879,Z2879⟩⟩,⟨⟨(R u111 Z754 111),Z3854,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨Z1506,Z5436,Z1506,Z1506⟩,⟨Z2435,Z6388,Z2435,Z2435⟩,⟨(R u121 Z2980 121),(R Z7185 u13 13),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z935,Z4984,Z935,Z935⟩,⟨Z1634,Z5691,Z1634,Z1634⟩,⟨Z2636,Z6710,Z2636,Z2636⟩,⟨Z3202,(R Z7349 u13 13),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3259,(R Z7386 u13 13),(R (R u1 Z18 1) u5 5)⟩,⟨Z1002,Z5022,Z1002,Z1002⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5745,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2661,(R Z6755 u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z441 65),Z3378,Z7508,(R u65 Z441 65)⟩,⟨(R Z1173 u7 7),Z5174,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),(R Z5988 u68 68),(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨(R Z2805 u102 102),(R Z6859 u68 68),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z666 u69 69),Z3696,Z7722,(R Z666 u69 69)⟩,⟨(R u91 Z1384 91),Z5370,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2322 101),(R Z6261 u13 13),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2902,Z6979,Z2902,Z2902⟩⟩,⟨⟨Z806,Z4906,Z806,Z806⟩,⟨Z1534,Z5470,Z1534,Z1534⟩,⟨Z2475,Z6492,Z2475,Z2475⟩,⟨Z3100,Z7240,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3280,Z7423,(R u65 Z67 65)⟩,⟨(R Z1039 u68 68),Z5043,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1799,Z5781,Z1799,Z1799⟩,⟨Z2678,(R (R Z6777 u13 13) u68 68),Z2678,Z2678⟩⟩,⟨⟨Z488,Z3491,Z7561,Z488⟩,⟨Z1223,Z5301,Z1223,Z1223⟩,⟨Z2133,(R Z6022 u68 68),Z2133,Z2133⟩,⟨Z2845,(R Z6881 u68 68),Z2845,Z2845⟩⟩,⟨⟨Z699,Z3763,Z7791,Z699⟩,⟨(R u91 Z1422 91),Z5393,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2356,Z6308,Z2356,Z2356⟩,⟨(R u121 Z2935 121),Z7007,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4937,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1550,Z5498,Z1550,Z1550⟩,⟨Z2554,Z6578,Z2554,Z2554⟩,⟨(R u121 Z3144 121),(R Z7301 u13 13),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3303,Z7443,(R u8 Z261 8)⟩,⟨(R u21 Z1104 21),Z5079,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u98 Z1845 98),Z5847,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6798 u68 68),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u27 Z528 27),Z3564,Z7665,(R u27 Z528 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5329,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2224,Z6069,Z2224,Z2224⟩,⟨Z2867,(R Z6924 u13 13),Z2867,Z2867⟩⟩,⟨⟨Z715,Z3823,(R Z7820 u108 108),Z715⟩,⟨Z1483,Z5411,Z1483,Z1483⟩,⟨(R u111 Z2414 111),Z6344,(R u111 Z2414 111),(R u111 Z2414 111)⟩,⟨(R u57 Z2951 57),Z7031,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z920,Z4955,Z920,Z920⟩,⟨(R u91 Z1592 91),Z5596,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u98 Z2587 98),Z6628,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3181,(R Z7334 u13 13),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u8 Z366 8),Z3323,(R Z7471 u108 108),(R u8 Z366 8)⟩,⟨Z1136,Z5123,Z1136,Z1136⟩,⟨(R u37 Z1909 37),(R Z5953 u68 68),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2778,(R Z6831 u68 68),Z2778,Z2778⟩⟩,⟨⟨Z583,Z3620,Z7702,Z583⟩,⟨Z1349,Z5351,Z1349,Z1349⟩,⟨Z2242,Z6174,Z2242,Z2242⟩,⟨Z2886,Z6944,Z2886,Z2886⟩⟩,⟨⟨(R u111 Z760 111),Z3861,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1510,Z5443,Z1510,Z1510⟩,⟨Z2449,Z6450,Z2449,Z2449⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7193,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z964 91),Z4989,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1643,Z5705,Z1643,Z1643⟩,⟨Z2645,(R Z6717 u68 68),Z2645,Z2645⟩,⟨Z3207,(R Z7362 u13 13),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3267,(R Z7394 u13 13),(R u65 Z25 65)⟩,⟨Z1008,Z5027,Z1008,Z1008⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5750,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2665,(R Z6761 u68 68),Z2665,Z2665⟩⟩,⟨⟨Z455,Z3403,Z7514,Z455⟩,⟨(R u71 Z1193 71),Z5183,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u57 Z2076 57),(R Z5998 u68 68),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2815,(R (R Z6863 u68 68) u108 108),Z2815,Z2815⟩⟩,⟨⟨Z671,Z3729,Z7731,Z671⟩,⟨(R u91 Z1389 91),Z5377,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2336,(R Z6269 u13 13),Z2336,Z2336⟩,⟨Z2906,Z6984,Z2906,Z2906⟩⟩,⟨⟨Z815,Z4912,Z815,Z815⟩,⟨Z1538,Z5474,Z1538,Z1538⟩,⟨(R Z2487 u108 108),Z6503,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3105,Z7266,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3284,Z7428,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5048,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5793,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2684,(R Z6782 u68 68),Z2684,Z2684⟩⟩,⟨⟨Z495,Z3510,Z7635,Z495⟩,⟨Z1234,Z5316,Z1234,Z1234⟩,⟨(R u98 Z2160 98),(R Z6038 u13 13),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R Z2855 u103 103),Z6902,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z703,Z3794,(R Z7799 u108 108),Z703⟩,⟨(R u91 Z1426 91),Z5399,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2365,Z6318,Z2365,Z2365⟩,⟨(R u121 Z2939 121),Z7012,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z883,Z4941,Z883,Z883⟩,⟨(R u27 Z1560 27),Z5502,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u98 Z2570 98),Z6592,(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3158,(R Z7306 u13 13),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3308,Z7457,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1108,Z5084,Z1108,Z1108⟩,⟨(R (R Z1869 u68 68) u108 108),Z5852,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u101 Z2734 101),(R Z6804 u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3589,Z7674,(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5336,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2228,(R Z6074 u108 108),Z2228,Z2228⟩,⟨Z2871,(R Z6929 u13 13),Z2871,Z2871⟩⟩,⟨⟨Z719,Z3827,Z7850,Z719⟩,⟨(R Z1498 u85 85),Z5415,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u111 Z2421 111),Z6356,(R u111 Z2421 111),(R u111 Z2421 111)⟩,⟨(R u57 Z2955 57),Z7035,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z925,Z4959,Z925,Z925⟩,⟨Z1606,Z5636,Z1606,Z1606⟩,⟨Z2606,Z6668,Z2606,Z2606⟩,⟨Z3194,(R Z7339 u13 13),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u8 Z370 8),Z3337,Z7476,(R u8 Z370 8)⟩,⟨Z1140,Z5138,Z1140,Z1140⟩,⟨(R u37 Z1959 37),(R (R Z5965 u13 13) u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2783,(R Z6836 u68 68),Z2783,Z2783⟩⟩,⟨⟨Z603,Z3649,Z7706,Z603⟩,⟨Z1354,Z5357,Z1354,Z1354⟩,⟨Z2276,Z6210,Z2276,Z2276⟩,⟨Z2890,Z6951,Z2890,Z2890⟩⟩,⟨⟨(R u111 Z766 111),Z3868,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1514,Z5454,Z1514,Z1514⟩,⟨Z2453,Z6464,Z2453,Z2453⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7201,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z973 91),Z5004,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1647,Z5715,Z1647,Z1647⟩,⟨Z2649,(R Z6723 u68 68),Z2649,Z2649⟩,⟨Z3211,(R (R Z7370 u13 13) u108 108),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3271,Z7400,Z35⟩,⟨Z1022,Z5032,Z1022,Z1022⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5763,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2670,(R (R Z6767 u13 13) u68 68),Z2670,Z2670⟩⟩,⟨⟨Z475,Z3415,Z7519,Z475⟩,⟨(R u8 Z1204 8),Z5189,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u121 Z2096 121),(R (R Z6004 u68 68) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2830,(R (R Z6868 u68 68) u108 108),Z2830,Z2830⟩⟩,⟨⟨Z685,Z3743,Z7772,Z685⟩,⟨(R u91 Z1393 91),Z5382,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,(R Z6286 u13 13),Z2345,Z2345⟩,⟨Z2910,Z6989,Z2910,Z2910⟩⟩,⟨⟨(R Z824 u72 72),Z4916,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1542,Z5488,Z1542,Z1542⟩,⟨(R u121 Z2519 121),Z6510,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u57 Z3118 57),(R Z7275 u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3292,Z7433,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u21 Z1096 21),Z5054,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1825,Z5820,Z1825,Z1825⟩,⟨Z2688,(R Z6787 u68 68),Z2688,Z2688⟩⟩,⟨⟨Z501,Z3521,Z7642,Z501⟩,⟨Z1242,Z5320,Z1242,Z1242⟩,⟨(R Z2166 u108 108),Z6043,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2859,(R Z6910 u108 108),Z2859,Z2859⟩⟩,⟨⟨Z707,Z3811,Z7805,Z707⟩,⟨(R u91 Z1430 91),Z5403,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2374,(R Z6324 u108 108),Z2374,Z2374⟩,⟨(R u121 Z2943 121),(R Z7016 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z906,Z4945,Z906,Z906⟩,⟨(R u27 Z1571 27),Z5530,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u98 Z2577 98),(R Z6604 u108 108),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3172,(R Z7312 u13 13),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u71 Z343 71),Z3312,(R Z7461 u108 108),(R u71 Z343 71)⟩,⟨Z1112,Z5089,Z1112,Z1112⟩,⟨(R u37 Z1879 37),Z5858,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2753,(R Z6821 u68 68),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z557 91),Z3601,Z7682,(R u91 Z557 91)⟩,⟨Z1321,Z5340,Z1321,Z1321⟩,⟨Z2232,Z6086,Z2232,Z2232⟩,⟨Z2875,Z6934,Z2875,Z2875⟩⟩,⟨⟨Z723,Z3833,Z723,Z723⟩,⟨Z1502,Z5427,Z1502,Z1502⟩,⟨(R u111 (R Z2430 u103 103) 111),Z6372,(R u111 (R Z2430 u103 103) 111),(R u111 (R Z2430 u103 103) 111)⟩,⟨(R u121 Z2976 121),(R Z7179 u13 13),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z931,Z4965,Z931,Z931⟩,⟨Z1623,Z5650,Z1623,Z1623⟩,⟨Z2623,Z6700,Z2623,Z2623⟩,⟨Z3198,(R Z7344 u13 13),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u8 (R Z374 u7 7) 8),Z3353,Z7484,(R u8 (R Z374 u7 7) 8)⟩,⟨(R Z1144 u85 85),Z5144,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u8 Z2020 8),(R Z5970 u68 68),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2790,(R (R Z6849 u68 68) u108 108),Z2790,Z2790⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3665,Z7711,(R (R Z615 u68 68) u108 108)⟩,⟨Z1358,Z5362,Z1358,Z1358⟩,⟨(R u111 (R u101 Z2304 101) 111),(R Z6235 u13 13),(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,⟨Z2894,Z6957,Z2894,Z2894⟩⟩,⟨⟨(R u8 Z782 8),Z3880,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1518,Z5459,Z1518,Z1518⟩,⟨(R Z2460 u47 47),Z6472,(R Z2460 u47 47),(R Z2460 u47 47)⟩,⟨Z3069,Z7229,Z3069,Z3069⟩⟩,⟨⟨(R u91 Z982 91),Z5010,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1651,Z5730,Z1651,Z1651⟩,⟨Z2653,(R Z6728 u68 68),Z2653,Z2653⟩,⟨(R Z3234 u47 47),(R Z7375 u13 13),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35787 ok35787)
