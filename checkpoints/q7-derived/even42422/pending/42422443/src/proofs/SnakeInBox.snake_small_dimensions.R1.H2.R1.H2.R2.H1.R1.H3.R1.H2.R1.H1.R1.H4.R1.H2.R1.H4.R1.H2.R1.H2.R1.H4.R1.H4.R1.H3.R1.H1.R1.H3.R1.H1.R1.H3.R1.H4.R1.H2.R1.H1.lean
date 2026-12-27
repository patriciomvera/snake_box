import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s40679 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260685) (lf 7305703361494888349704) (lf 57349)) (node (lf 99517413499043) (lf 1008900883859898412) (lf 11006197796) (lf 99517413499043)) (node (lf 68723839311901) (lf 9371846796239801221150) (lf 68723839311901) (lf 68723839311901)) (node (lf 62129454243913) (lf 806225706555179020) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 79791760605869319544422404) (lf 3350935) (lf 738667311011233804) (lf 79791760605869319544422404)) (node (lf 8560118009301034107016) (lf 107215269527616) (lf 1044931877553291312) (lf 8560118009301034107016)) (node (lf 12953575601) (lf 9371756731943835041836) (lf 12953575601) (lf 12953575601)) (node (lf 1135037413930598572) (lf 98416223567892) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 46732801187861) (lf 3482023) (lf 7305649321597894688782) (lf 46732801187861)) (node (lf 1071953480082833550) (lf 1144052856904466556) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15906480269) (lf 1026922977138868282) (lf 15906480269) (lf 15906480269)) (node (lf 8389566549) (lf 127550328561706) (lf 8389566549) (lf 8389566549))) (node (node (lf 4093878299) (lf 954870333855924252) (lf 6936768486617095995412) (lf 4093878299)) (node (lf 1515699) (lf 9297969746852769595420) (lf 1515699) (lf 1515699)) (node (lf 1567320846086340636) (lf 1035951067114553440) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 1153060609606910140) (lf 1071986461069115443) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1597575) (lf 3408153) (lf 9445624753240890982408) (lf 1597575)) (node (lf 8412526040113556504708) (lf 963877534318641198) (lf 11006623780) (lf 8412526040113556504708)) (node (lf 139100906021037) (lf 8264925063722461151272) (lf 139100906021037) (lf 139100906021037)) (node (lf 108807751456828358694338600) (lf 98415686696972) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 221195) (lf 3227975) (lf 8560081960708442816524) (lf 221195)) (node (lf 59926403964965) (lf 1008922877850550356) (lf 8707908141265799938108) (lf 59926403964965)) (node (lf 6778691657) (lf 9150539918246993887276) (lf 6778691657) (lf 6778691657)) (node (lf 131407411994799) (lf 792718200235491354) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 6936768483318561112078) (lf 7822230220957683957892)) (node (lf 4362477609) (lf 9298185917435860516888) (lf 4362477609) (lf 4362477609)) (node (lf 123159128408264) (lf 9150593972437638709312) (lf 123159128408264) (lf 123159128408264)) (node (lf 1040503) (lf 135801497960496) (lf 1040503) (lf 1040503))) (node (node (lf 1302559) (lf 878294296917508126) (lf 130851816718356) (lf 1302559)) (node (lf 4362543157) (lf 7822320292945868685340) (lf 4362543157) (lf 4362543157)) (node (lf 15369789603) (lf 1144040757645934694) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841393) (lf 6051171642093026263048) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 2483200005) (lf 3375401) (lf 5682236762817187397644) (lf 2483200005)) (node (lf 1384489) (lf 1008913530995081268) (lf 1062946276330831914) (lf 1384489)) (node (lf 9298010295745849426076) (lf 9298023796645367906344) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1117020816129196200) (lf 78068748468238) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3154239495) (lf 3293533) (lf 130851279847436) (lf 3154239495)) (node (lf 97318390243469) (lf 1117015862219309152) (lf 129757942218856) (lf 97318390243469)) (node (lf 8486466157489704943750) (lf 1135001672419770412) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 70926084153393) (lf 1153019921233346586) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1261021641035644936) (lf 878297595049787416) (lf 8781541969884674048014) (lf 1261021641035644936)) (node (lf 434227) (lf 7379454319987958022172) (lf 434227) (lf 434227)) (node (lf 958549) (lf 9371909869724328706120) (lf 958549) (lf 958549)) (node (lf 9445854497302812360888) (lf 13289021510) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15100797081) (lf 1116979578335592478) (lf 1044919782924959770) (lf 15100797081)) (node (lf 16711688377) (lf 8412724189696705167388) (lf 16711688377) (lf 16711688377)) (node (lf 130307497681061) (lf 806221308240166920) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926621089857) (lf 7305577260705321746440) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 9597689991) (lf 3375413) (lf 9445399575458545303564) (lf 9597689991)) (node (lf 128104447402121) (lf 107214866874426) (lf 17180917802) (lf 128104447402121)) (node (lf 12819325103) (lf 1026913081534218280) (lf 12819325103) (lf 12819325103)) (node (lf 68726792478765) (lf 1112516660839645198) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 149536802717708) (lf 3309929) (lf 7305577264003856629774) (lf 149536802717708)) (node (lf 26941189349391) (lf 126456924340326) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695949) (lf 9150422829054728552500) (lf 1695949) (lf 1695949)) (node (lf 2023651) (lf 1071946878650048548) (lf 2023651) (lf 2023651))) (node (node (lf 85232590831888008332066826) (lf 878288799225069596) (lf 9445426601454356086804) (lf 85232590831888008332066826)) (node (lf 103915996881045) (lf 8486276978811053899804) (lf 103915996881045) (lf 103915996881045)) (node (lf 778331) (lf 9150593983432754987092) (lf 778331) (lf 778331)) (node (lf 16846250171) (lf 16577839214) (lf 16846250171) (lf 16846250171))) (node (node (lf 15235063971) (lf 1035920282600914984) (lf 8707755000186771390490) (lf 15235063971)) (node (lf 1548349) (lf 1144000075715706908) (lf 1548349) (lf 1548349)) (node (lf 128108608643271) (lf 1112497968739041288) (lf 128108608643271) (lf 128108608643271)) (node (lf 9482770506747171569856) (lf 7305649318299359805448) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 286727) (lf 3211535) (lf 8781442887394336833544) (lf 286727)) (node (lf 125905692598437) (lf 94567329038380) (lf 1071946878649974820) (lf 125905692598437)) (node (lf 68723570745373) (lf 1035914783230836766) (lf 68723570745373) (lf 68723570745373)) (node (lf 57731273269289) (lf 1112479277309526028) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 92919001325701) (lf 3473729) (lf 792710503452721164) (lf 92919001325701)) (node (lf 90067113590792198824411146) (lf 1135014321366990912) (lf 8781695110963702595632) (lf 90067113590792198824411146)) (node (lf 12953559225) (lf 9297996777246626889772) (lf 12953559225) (lf 12953559225)) (node (lf 1135037413527748780) (lf 1112516661242298388) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 83418980840616371454885892) (lf 3252619) (lf 8707601871202370748430) (lf 83418980840616371454885892)) (node (lf 1450033) (lf 7822176175558769311768) (lf 1450033) (lf 1450033)) (node (lf 5302181903) (lf 1116994970223247418) (lf 5302181903) (lf 5302181903)) (node (lf 7852433461) (lf 135805524607018) (lf 7852433461) (lf 7852433461))) (node (node (lf 4093878285) (lf 1026906486276390940) (lf 103364025614356) (lf 4093878285)) (node (lf 2023609) (lf 8264979100320919928860) (lf 2023609) (lf 2023609)) (node (lf 69825498701855) (lf 1144037459111051360) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023726687) (lf 5682227753418909384712) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1335443) (lf 3195163) (lf 130851011411976) (lf 1335443)) (node (lf 6912548903) (lf 1035935128356700206) (lf 140748495257636) (lf 6912548903)) (node (lf 139101174472885) (lf 9297942731852075089960) (lf 139101174472885) (lf 139101174472885)) (node (lf 128108608659625) (lf 1062947927746248716) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1269899) (lf 3162443) (lf 103363488743436) (lf 1269899)) (node (lf 33538393350181) (lf 116555749425163) (lf 127556637229126) (lf 33538393350181)) (node (lf 178127595274244) (lf 8412679162496524402732) (lf 178127595274244) (lf 178127595274244)) (node (lf 1076488969238724782) (lf 10335182874) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5838725143) (lf 3441023) (lf 8560081961807954444302) (lf 5838725143)) (node (lf 91882494649641645491191848) (lf 6346391615862070296604) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 15034056904) (lf 9150611986836148224064) (lf 15034056904) (lf 15034056904)) (node (lf 2089207) (lf 1071953475719815216) (lf 2089207) (lf 2089207))) (node (node (lf 10671579287) (lf 878297595452440606) (lf 8707908119275567382548) (lf 10671579287)) (node (lf 4362543145) (lf 9150485866255372320796) (lf 4362543145) (lf 4362543145)) (node (lf 8634112179769926238370) (lf 9372081032898448162936) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023808609) (lf 7305550239107557474312) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 10000343173) (lf 3522857) (lf 639588119208902668) (lf 10000343173)) (node (lf 57727649128457) (lf 107214464221236) (lf 103360401735722) (lf 57727649128457)) (node (lf 4362592303) (lf 900812291967615016) (lf 4362592303) (lf 4362592303)) (node (lf 7315742763) (lf 1112485874513608718) (lf 7315742763) (lf 7315742763))) (node (node (lf 81605370723245044522893318) (lf 3277151) (lf 1071933684510867468) (lf 81605370723245044522893318)) (node (lf 130304007577741) (lf 1144037463741677664) (lf 140753327095916) (lf 130304007577741)) (node (lf 7047028745) (lf 9372080991117006307372) (lf 7047028745) (lf 7047028745)) (node (lf 13577380161132188991536) (lf 792723697793630244) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 10268893333) (lf 878307490654584856) (lf 129751902421006) (lf 10268893333)) (node (lf 1482931) (lf 8486258964412544385052) (lf 1482931) (lf 1482931)) (node (lf 134154714497172) (lf 9150611991234194735176) (lf 134154714497172) (lf 134154714497172)) (node (lf 2056315) (lf 1044943977214443590) (lf 2056315) (lf 2056315))) (node (node (lf 15101075613) (lf 1144001176099864606) (lf 7305703371390492999706) (lf 15101075613)) (node (lf 9150449853405299277976) (lf 9371954881531346681884) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 134706081079461) (lf 666607515064238088) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304359002361) (lf 8781316786604770230280) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10134610055) (lf 3506485) (lf 6936669403027247153164) (lf 10134610055)) (node (lf 101716168319113) (lf 1135014320964337722) (lf 1071984262045827114) (lf 101716168319113)) (node (lf 17114325167) (lf 1035920280788975656) (lf 17114325167) (lf 17114325167)) (node (lf 68726792429613) (lf 738671706172063764) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1812111379) (lf 3260781) (lf 8781316789903305113614) (lf 1812111379)) (node (lf 61026049810447) (lf 1144040762276560998) (lf 61026049810447) (lf 61026049810447)) (node (lf 1679499) (lf 9298023803242437673012) (lf 1679499) (lf 1679499)) (node (lf 2056403) (lf 1153057305299779620) (lf 2056403) (lf 2056403))) (node (node (lf 102815008792731) (lf 878296495806578716) (lf 738671709057744916) (lf 102815008792731)) (node (lf 9002857885867424759972) (lf 9371720694350722990108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846119067) (lf 9298185950421209350228) (lf 16846119067) (lf 16846119067)) (node (lf 70926889607277) (lf 127555362160734) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 29140078370853) (lf 1116985075893731368) (lf 129752707727386) (lf 29140078370853)) (node (lf 68723839311931) (lf 6420223629252828135454) (lf 68723839311931) (lf 68723839311931)) (node (lf 131407143297191) (lf 98415418261512) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162371) (lf 8707601867903835865096) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 8707709954294892953608) (lf 1106053)) (node (lf 99517413499013) (lf 1135001673426501676) (lf 8707655926492527198244) (lf 99517413499013)) (node (lf 95509714830349899516968988) (lf 8412490009113151242280) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 66527500738633) (lf 846775145632071692) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 756688309476966532) (lf 3178821) (lf 76972122521612) (lf 756688309476966532)) (node (lf 90068884532267569981440010) (lf 1026930679290298440) (lf 8560181066288524214332) (lf 90068884532267569981440010)) (node (lf 12953526449) (lf 9298023798844391161900) (lf 12953526449) (lf 12953526449)) (node (lf 69826572574823) (lf 1071955127537877012) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516071190661) (lf 3449251) (lf 846754799298101262) (lf 99516071190661)) (node (lf 3288719401) (lf 8412490000317058220056) (lf 3288719401) (lf 3288719401)) (node (lf 1695943) (lf 9298059838636526469184) (lf 1695943) (lf 1695943)) (node (lf 16712114357) (lf 140749501890602) (lf 16712114357) (lf 16712114357))) (node (node (lf 12684861595) (lf 107212853608476) (lf 891794096388620308) (lf 12684861595)) (node (lf 1564839) (lf 9150422815860589019164) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664121374) (lf 1035953266137808996) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358887615) (lf 6936606350433440595976) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1089541) (lf 3326235) (lf 1071931485487611912) (lf 1089541)) (node (lf 11342766215) (lf 1116999921649516590) (lf 9445777891021384646692) (lf 11342766215)) (node (lf 103915996946589) (lf 9297969753449839362088) (lf 103915996946589) (lf 103915996946589)) (node (lf 136904835899593) (lf 1112519959240359948) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887652997285959254020) (lf 3293515) (lf 9445579719443640451084) (lf 9887652997285959254020)) (node (lf 59927477755949) (lf 1135023667417153620) (lf 8781695123058330501190) (lf 59927477755949)) (node (lf 12027736546106405347334) (lf 9371954890327439704108) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 70926084202605) (lf 1044919782925033498) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10671546515) (lf 3178881) (lf 103363622961166) (lf 10671546515)) (node (lf 106114751766697) (lf 8412426952121298173980) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698586323) (lf 1144019866925006912) (lf 14698586323) (lf 14698586323)) (node (lf 13872528070710259515496) (lf 16577429564) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12819095695) (lf 864777999202385950) (lf 738675004102967322) (lf 12819095695)) (node (lf 8120639529) (lf 8412670146501176623132) (lf 8120639529) (lf 8120639529)) (node (lf 7315726437) (lf 135800692301860) (lf 7315726437) (lf 7315726437)) (node (lf 70927023611969) (lf 8707502788712033533960) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11074183301) (lf 3260715) (lf 6051198665889813790732) (lf 11074183301)) (node (lf 89464347826474012186542088) (lf 1144021519816441908) (lf 13288128554) (lf 89464347826474012186542088)) (node (lf 4228341791) (lf 8412670153098246389800) (lf 4228341791) (lf 4228341791)) (node (lf 16846266603) (lf 891790796242968590) (lf 16846266603) (lf 16846266603))) (node (node (lf 927828394254614662) (lf 3514795) (lf 9445777877827245113356) (lf 927828394254614662)) (node (lf 130304812884109) (lf 125357412712548) (lf 8781713156148537688168) (lf 130304812884109)) (node (lf 128106595147913) (lf 954858786031042606) (lf 128106595147913) (lf 128106595147913)) (node (lf 1007667) (lf 12013830180) (lf 1007667) (lf 1007667))) (node (node (lf 12416393365) (lf 1026927927625547800) (lf 1071934784022495246) (lf 12416393365)) (node (lf 1482805) (lf 9371702679952213475356) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 9371981927318366765128) (lf 1761367) (lf 1761367)) (node (lf 8523833403) (lf 2023518) (lf 8523833403) (lf 8523833403))) (node (node (lf 1008911880251736216) (lf 878300894658461736) (lf 8707655920994969059354) (lf 1008911880251736216)) (node (lf 94905178124558541550665770) (lf 9298185919634883772444) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1099005867797004452) (lf 806234502379896840) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141304358969537) (lf 6936669400828223897608) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13356032135) (lf 3506487) (lf 8707556834106585333772) (lf 13356032135)) (node (lf 128105521225897) (lf 954870336271843392) (lf 8707709976285125509168) (lf 128105521225897)) (node (lf 11806208975238779568176) (lf 1134999473396514856) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13429788191944845590572) (lf 792714901700608020) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10403111059) (lf 3211631) (lf 6493947546356924235790) (lf 10403111059)) (node (lf 131403519221927) (lf 138551552344176) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695883) (lf 8412580091001303466042) (lf 1695883) (lf 1695883)) (node (lf 1728691) (lf 103366105989162) (lf 1728691) (lf 1728691))) (node (node (lf 8043618171440365453450) (lf 878300893853155356) (lf 846758097832984596) (lf 8043618171440365453450)) (node (lf 466995) (lf 8412499009715336232988) (lf 466995) (lf 466995)) (node (lf 8389353501) (lf 9298276022413756923988) (lf 8389353501) (lf 8389353501)) (node (lf 8389500989) (lf 1062977067421630568) (lf 8389500989) (lf 8389500989))) (node (node (lf 88253503491431971867082756) (lf 783720902490964012) (lf 1153006175592890394) (lf 88253503491431971867082756)) (node (lf 33539064438813) (lf 7822194193255813709854) (lf 33539064438813) (lf 33539064438813)) (node (lf 9076870068535266164902) (lf 1062947927477813256) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 846751500763217928) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 891787499318853640) (lf 1597573)) (node (lf 6641602578041397330052) (lf 878300895061114926) (lf 8707709969688055742500) (lf 6641602578041397330052)) (node (lf 103916399665325) (lf 9297933724652820332584) (lf 103916399665325) (lf 103916399665325)) (node (lf 66528037642281) (lf 9395658764) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 900812294652502148) (lf 3293509) (lf 1152998479011069964) (lf 900812294652502148)) (node (lf 26941055131661) (lf 1135017070347386952) (lf 130854501072956) (lf 26941055131661)) (node (lf 9445602264933595545776) (lf 9371846803936382615596) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 110621361578709332567834702) (lf 806234503587856410) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 6641530511650192507012) (lf 3187075) (lf 1044913185855193102) (lf 6641530511650192507012)) (node (lf 7583703087) (lf 7822320290746845429784) (lf 7583703087) (lf 7583703087)) (node (lf 13893165199) (lf 9150539929242110165056) (lf 13893165199) (lf 13893165199)) (node (lf 16443547861) (lf 11811577904) (lf 16443547861) (lf 16443547861))) (node (node (lf 12684861589) (lf 1135014318951071772) (lf 9445624759837960749076) (lf 12684861589)) (node (lf 2023591) (lf 8412580074508629049372) (lf 2023591) (lf 2023591)) (node (lf 2105569) (lf 1144039658134306916) (lf 2105569) (lf 2105569)) (node (lf 1153061708850118846) (lf 8559919828922833928200) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 73733) (lf 3178789) (lf 9445777875628221857800) (lf 73733)) (node (lf 11745419399) (lf 878304193998700596) (lf 846773490995822634) (lf 11745419399)) (node (lf 7084401006900703232156) (lf 9297996775047603634216) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1117020816129425608) (lf 1112470481350590478) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918828892453707914) (lf 3178845) (lf 9445624755439914237964) (lf 918828892453707914)) (node (lf 59926403915789) (lf 1117010368419266646) (lf 15570108510) (lf 59926403915789)) (node (lf 8486466157489772093634) (lf 9371972904725949218860) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 70926084202545) (lf 1112518860668239898) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7895918115861830975622) (lf 878288798956634136) (lf 9445579720543152078862) (lf 7895918115861830975622)) (node (lf 105564995961004) (lf 9371657643955939688476) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698569875) (lf 8412670170690432434248) (lf 14698569875) (lf 14698569875)) (node (lf 13872528070710259417144) (lf 1071960072789655603) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10671595673) (lf 1026907585788018718) (lf 9445471640749164757018) (lf 10671595673)) (node (lf 12416622745) (lf 9298113862040845713436) (lf 12416622745) (lf 12416622745)) (node (lf 7315693605) (lf 135802974158899) (lf 7315693605) (lf 7315693605)) (node (lf 70926889525345) (lf 6051198663690790535176) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 4764803079) (lf 3408175) (lf 7305577262904345001996) (lf 4764803079)) (node (lf 92919941079177) (lf 1026922978950807610) (lf 770090) (lf 92919941079177)) (node (lf 12953575611) (lf 8412724196293774934056) (lf 12953575611) (lf 12953575611)) (node (lf 1941613) (lf 9530433550) (lf 1941613) (lf 1941613))) (node (node (lf 1006739465) (lf 3457381) (lf 6051198666989325418510) (lf 1006739465)) (node (lf 1062952877965025420) (lf 1135032463510175844) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 876623) (lf 7379535397975390371892) (lf 876623) (lf 876623)) (node (lf 2007267) (lf 1112516662316040228) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 1134990678310223896) (lf 6493947549655459119124) (lf 1269787)) (node (lf 93091568007182266614972436) (lf 7084324429206577840156) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135254360342678) (lf 9298276015816687157320) (lf 135254360342678) (lf 135254360342678)) (node (lf 16980598971) (lf 15838576691) (lf 16980598971) (lf 16980598971))) (node (node (lf 1335331) (lf 900827139132686376) (lf 8781496940485470027802) (lf 1335331)) (node (lf 1126004373065261234) (lf 9298194926834138529820) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 61029942616135) (lf 1112485874110955528) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304224555201) (lf 8707556831907562078216) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2751668233) (lf 3506491) (lf 6493992581253686394892) (lf 2751668233)) (node (lf 8560118009301034123428) (lf 1026926277485690944) (lf 127555160834096) (lf 8560118009301034123428)) (node (lf 11806492703664705568816) (lf 6862999537914772619308) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 139104127639725) (lf 891794094777851924) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 3309935) (lf 693632414249074702) (lf 1220629)) (node (lf 131403384938639) (lf 1135043458626453624) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925259) (lf 9371846811632964010042) (lf 1925259) (lf 1925259)) (node (lf 8121131109) (lf 135802974158890) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537051025429) (lf 878307490923020316) (lf 1044916484390076436) (lf 33537051025429)) (node (lf 516147) (lf 6862999529118679597084) (lf 516147) (lf 516147)) (node (lf 8389304349) (lf 1026938370301657174) (lf 8389304349) (lf 8389304349)) (node (lf 141304224653501) (lf 1153049056546455603) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88255274414894044227608580) (lf 864785695783780396) (lf 9445804907121590779930) (lf 88255274414894044227608580)) (node (lf 35738221977629) (lf 8486276979910565527582) (lf 35738221977629) (lf 35738221977629)) (node (lf 66527500755045) (lf 1112519958971924488) (lf 66527500755045) (lf 66527500755045)) (node (lf 3383707) (lf 1044909887320309768) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3293453) (lf 96766150443016) (lf 155653)) (node (lf 125906229436579) (lf 1008913530458210348) (lf 90166262054948) (lf 125906229436579)) (node (lf 33538661785629) (lf 8265096195010743402526) (lf 33538661785629) (lf 33538661785629)) (node (lf 62129454243881) (lf 806229005090111500) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 92919001325703) (lf 3375425) (lf 8560027917512914272268) (lf 92919001325703)) (node (lf 32438747504683) (lf 1116998270033264704) (lf 1062946276331208752) (lf 32438747504683)) (node (lf 141300197744817) (lf 7084387488397454164012) (lf 141300197744817) (lf 141300197744817)) (node (lf 1067481769849749676) (lf 135799618912276) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83417800140907063963435012) (lf 3539313) (lf 90169483231246) (lf 83417800140907063963435012)) (node (lf 1071961176731410574) (lf 6198808653873847435288) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1695823) (lf 9150611983537613340730) (lf 1695823) (lf 1695823)) (node (lf 8389566517) (lf 127555362160682) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537050976269) (lf 963856091493089308) (lf 96766955749396) (lf 33537050976269)) (node (lf 1564857) (lf 7084387479601361141788) (lf 1564857) (lf 1564857)) (node (lf 1567320846488993820) (lf 9298194964217533874272) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 1139548161054703804) (lf 1153052358504087662) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1204363) (lf 3424537) (lf 9127575560) (lf 1204363)) (node (lf 8412526040113757855876) (lf 1026916381881040942) (lf 127554355527716) (lf 8412526040113757855876)) (node (lf 139100906021021) (lf 8412499016312405999656) (lf 139100906021021) (lf 139100906021021)) (node (lf 108807751488355205353373736) (lf 135799082041356) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 352267) (lf 3293511) (lf 8707655913298387664908) (lf 352267)) (node (lf 33538124898317) (lf 1026937272601968724) (lf 8781695117560772362300) (lf 33538124898317)) (node (lf 178127595274312) (lf 9298113870836938735660) (lf 178127595274312) (lf 178127595274312)) (node (lf 140203773452463) (lf 846775146571595802) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230220957885309060) (lf 3539325) (lf 7305703364793423233038) (lf 7822230220957885309060)) (node (lf 62126769446953) (lf 1035911484695953432) (lf 62126769446953) (lf 62126769446953)) (node (lf 13826097352) (lf 9298167925027583557696) (lf 13826097352) (lf 13826097352)) (node (lf 974951) (lf 1044931877552939056) (lf 974951) (lf 974951))) (node (node (lf 17044242358287) (lf 774706006654812190) (lf 140747421515796) (lf 17044242358287)) (node (lf 3825639465) (lf 8412616103305648078876) (lf 3825639465) (lf 3825639465)) (node (lf 15772475619) (lf 1135043453861691504) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841377) (lf 639585916695986184) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 172037) (lf 3408169) (lf 6493893502061884063756) (lf 172037)) (node (lf 26940786647049) (lf 1026919680415924276) (lf 1071953475719790634) (lf 26940786647049)) (node (lf 9298023808193998979228) (lf 7822320299542938452008) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1117020815994978472) (lf 98415820488718) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 3154370575) (lf 3342685) (lf 140746884644876) (lf 3154370575)) (node (lf 130304007577765) (lf 1117015865977405536) (lf 130857453863016) (lf 130304007577765)) (node (lf 1646665) (lf 1144008871808729132) (lf 1646665) (lf 1646665)) (node (lf 111225898279995991999184944) (lf 90163376373796) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1261038683667218452) (lf 878300893584719896) (lf 9445624756539425865742) (lf 1261038683667218452)) (node (lf 483379) (lf 7822176177757792567324) (lf 483379) (lf 483379)) (node (lf 696341) (lf 9371954905720602493000) (lf 696341) (lf 696341)) (node (lf 1153058410315284664) (lf 16577511494) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15101075615) (lf 1116999920575774750) (lf 1062934181702877210) (lf 15101075615)) (node (lf 12416524441) (lf 1008892085954936860) (lf 12416524441) (lf 12416524441)) (node (lf 134706081112293) (lf 639585917299965960) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926620958785) (lf 81372987424776) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 6051225687487578062860) (lf 10134560903)) (node (lf 101716705222821) (lf 1116994971498381370) (lf 127550328913962) (lf 101716705222821)) (node (lf 12819325087) (lf 9150611973642008690728) (lf 12819325087) (lf 12819325087)) (node (lf 68727060930661) (lf 1071934784022142990) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 149536802717704) (lf 3178861) (lf 81373390077966) (lf 149536802717704)) (node (lf 61026184060971) (lf 1117019160754192486) (lf 61026184060971) (lf 61026184060971)) (node (lf 1679555) (lf 9297996781644673400884) (lf 1679555) (lf 1679555)) (node (lf 2023635) (lf 1071955128611618852) (lf 2023635) (lf 2023635))) (node (node (lf 85232590957989897477251082) (lf 756690508633669660) (lf 738671705568083988) (lf 85232590957989897477251082)) (node (lf 134702859460757) (lf 774704905331245084) (lf 134702859460757) (lf 134702859460757)) (node (lf 745499) (lf 9298167936022699835476) (lf 745499) (lf 745499)) (node (lf 16846119099) (lf 17181335680) (lf 16846119099) (lf 16846119099))) (node (node (lf 1017911383462019235) (lf 1035935127954047016) (lf 9445624763136495632410) (lf 1017911383462019235)) (node (lf 35738222026805) (lf 9298275991627431346204) (lf 35738222026805) (lf 35738222026805)) (node (lf 131407277777095) (lf 9127223304) (lf 131407277777095) (lf 131407277777095)) (node (lf 1157564759124213952) (lf 90169080578056) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 286731) (lf 3260687) (lf 103363220307976) (lf 286731)) (node (lf 99517145063557) (lf 107213927350316) (lf 1153011673150603300) (lf 99517145063557)) (node (lf 95507501207548606221221916) (lf 7379472340983537303592) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 66528037642341) (lf 98415686270988) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 110511187370117) (lf 3506497) (lf 846753699786473484) (lf 110511187370117)) (node (lf 90068884478223274941366282) (lf 1144019867797536832) (lf 8781713125362212110384) (lf 90068884478223274941366282)) (node (lf 12953559217) (lf 7379562415175108132908) (lf 12953559217) (lf 12953559217)) (node (lf 1957999) (lf 1062930883168067604) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371656237060) (lf 3375481) (lf 8781388847497343172622) (lf 83418980840616371656237060)) (node (lf 35737416622125) (lf 8412471985918548705304) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449862223) (lf 9298276008120105762874) (lf 7449862223) (lf 7449862223)) (node (lf 16980582645) (lf 130849266098218) (lf 16980582645) (lf 16980582645))) (node (node (lf 10478020865789331144716) (lf 1026927927893983260) (lf 8560136008302017871892) (lf 10478020865789331144716)) (node (lf 1564851) (lf 8412553052910864777244) (lf 1564851) (lf 1564851)) (node (lf 69825364451359) (lf 9298276029010826690656) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457138711704186634747966) (lf 6051162634893771505672) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1597587) (lf 3244315) (lf 140746616209416) (lf 1597587)) (node (lf 6912598055) (lf 95666840666158) (lf 1071946878650400804) (lf 6912598055)) (node (lf 106115557073053) (lf 9371729708147047514152) (lf 106115557073053) (lf 106115557073053)) (node (lf 136904835915977) (lf 1112518859728715788) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155085) (lf 3195211) (lf 8560136003903971360780) (lf 1155085)) (node (lf 26941055082509) (lf 116561319690324) (lf 129755660517446) (lf 26941055082509)) (node (lf 1630279) (lf 9371909854331165917228) (lf 1630279) (lf 1630279)) (node (lf 1144045712696787118) (lf 12013748250) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10268893331) (lf 3473791) (lf 8707655914397899292686) (lf 10268893331)) (node (lf 97318524526761) (lf 7822131141761518780444) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839167571) (lf 9371972915721065496640) (lf 5839167571) (lf 5839167571)) (node (lf 2023655) (lf 891816085010481203) (lf 2023655) (lf 2023655))) (node (node (lf 10671579279) (lf 878300893987373086) (lf 8781695095570539806740) (lf 10671579279)) (node (lf 4362543129) (lf 9298059818845317169180) (lf 4362543129) (lf 4362543129)) (node (lf 1876069) (lf 135798813253640) (lf 1876069) (lf 1876069)) (node (lf 70927023808577) (lf 78074452492296) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11074084997) (lf 3162411) (lf 8707502790911056789516) (lf 11074084997)) (node (lf 89462576903014139050622984) (lf 1116999922052169780) (lf 1044938474622779434) (lf 89462576903014139050622984)) (node (lf 4362592287) (lf 9150485872852442087464) (lf 4362592287) (lf 4362592287)) (node (lf 7449960491) (lf 846754799298174990) (lf 7449960491) (lf 7449960491))) (node (node (lf 96217938911367) (lf 3318163) (lf 1152998479011495948) (lf 96217938911367)) (node (lf 103915460010125) (lf 1035953267949748324) (lf 140753461313646) (lf 103915460010125)) (node (lf 1477237857281687560) (lf 7084360467899201519662) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1007733) (lf 891802890870874148) (lf 1007733) (lf 1007733))) (node (node (lf 84122774184073) (lf 954870333587488792) (lf 130851414065166) (lf 84122774184073)) (node (lf 1532083) (lf 756690506821730332) (lf 1532083) (lf 1532083)) (node (lf 134154714497172) (lf 9371972920119112007752) (lf 134154714497172) (lf 134154714497172)) (node (lf 8523849851) (lf 1112516664597741638) (lf 8523849851) (lf 8523849851))) (node (node (lf 15101075609) (lf 1144021518340046878) (lf 96767358402586) (lf 15101075609)) (node (lf 1531963) (lf 8486529180390187106332) (lf 1531963) (lf 1531963)) (node (lf 1099008067021611234) (lf 806225706286743560) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304359002337) (lf 9445399573259522048008) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 84671790792716) (lf 11208351879)) (node (lf 128105521160357) (lf 1144016569262653498) (lf 1153049056546455594) (lf 128105521160357)) (node (lf 17114325151) (lf 9150620980841263448104) (lf 17114325151) (lf 17114325151)) (node (lf 13429788193594314408036) (lf 806234503185203220) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10134659219) (lf 3309933) (lf 9445399576558056931342) (lf 10134659219)) (node (lf 91277957943850287122169894) (lf 136348770959472) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1695939) (lf 9298059832039456702516) (lf 1695939) (lf 1695939)) (node (lf 2056371) (lf 96760446189610) (lf 2056371) (lf 2056371))) (node (node (lf 6862900449933387776138) (lf 783712106397941788) (lf 8707601874500905631764) (lf 6862900449933387776138)) (node (lf 9002857885867424759956) (lf 6862972507520915324956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 137453652033690) (lf 1117009263874408532) (lf 137453652033690) (lf 137453652033690)) (node (lf 8658067565) (lf 135805256138846) (lf 8658067565) (lf 8658067565))) (node (node (lf 55528357437477) (lf 1116999921246863400) (lf 130852219371546) (lf 55528357437477)) (node (lf 33539064504365) (lf 756691606333358110) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076870068535266394310) (lf 135798813605896) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227907) (lf 8781388844198808289288) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3490065) (lf 8781496930589865377800) (lf 1138821)) (node (lf 125906229502117) (lf 1135014320024813612) (lf 8781442902787499622436) (lf 125906229502117)) (node (lf 106115557187765) (lf 8486276985408123666472) (lf 106115557187765) (lf 106115557187765)) (node (lf 66527500738601) (lf 1112492471449255948) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 900803497552822404) (lf 3195205) (lf 1044912086343565324) (lf 900803497552822404)) (node (lf 1417261) (lf 1035937878545055816) (lf 12617236540) (lf 1417261)) (node (lf 141300197695665) (lf 8412616112101741101100) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129856897071) (lf 1153019920830693396) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136316053) (lf 3473785) (lf 891790796242894862) (lf 117110136316053)) (node (lf 62125695688745) (lf 9297933715856727310360) (lf 62125695688745) (lf 62125695688745)) (node (lf 1958095) (lf 9371846814931498893376) (lf 1958095) (lf 1958095)) (node (lf 16980549861) (lf 140754065293354) (lf 16980549861) (lf 16980549861))) (node (node (lf 86322065875085) (lf 1116978478823964700) (lf 8560181044298291658772) (lf 86322065875085)) (node (lf 1564823) (lf 9297996768450533867548) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 9150621013826612281444) (lf 1843297) (lf 1843297)) (node (lf 1153061709118619886) (lf 7305541231908302716936) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 872488965) (lf 3391773) (lf 1152996279988240392) (lf 872488965)) (node (lf 15503532199) (lf 1135002772938129454) (lf 8781713118765142343716) (lf 15503532199)) (node (lf 139100905971885) (lf 8486340035802906968104) (lf 139100905971885) (lf 139100905971885)) (node (lf 136904835899561) (lf 1153019920293822476) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 774704907278172292) (lf 3342667) (lf 108861046964236) (lf 774704907278172292)) (node (lf 59926672416781) (lf 1144030866671910996) (lf 9445777909713082318918) (lf 59926672416781)) (node (lf 127008023060679) (lf 8486529189186280128556) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856946225) (lf 1044933530176258074) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14429642899) (lf 3211649) (lf 8560136005003482988558) (lf 14429642899)) (node (lf 864788446912544936) (lf 711654510547943452) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295916691) (lf 9298276011418640646208) (lf 14295916691) (lf 14295916691)) (node (lf 113643749955258445950943288) (lf 1044938474622779443) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 87421577519247) (lf 878307491057238046) (lf 7305649328194964455450) (lf 87421577519247)) (node (lf 8120639513) (lf 8486457122796149047324) (lf 8120639513) (lf 8120639513)) (node (lf 59930430971941) (lf 16576307242) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889590897) (lf 8781289765007005958152) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 738671712145571973) (lf 3309867) (lf 666609713483513868) (lf 738671712145571973)) (node (lf 89464347826477860678582280) (lf 864793392365174842) (lf 1044943972181000234) (lf 89464347826477860678582280)) (node (lf 8523341883) (lf 954855487496159272) (lf 8523341883) (lf 8523341883)) (node (lf 16040943843) (lf 891811142040076302) (lf 16040943843) (lf 16040943843))) (node (node (lf 927837190347636870) (lf 3375461) (lf 8781713105571002810380) (lf 927837190347636870)) (node (lf 846773498580074636) (lf 1117018061242564708) (lf 9445795942803289505896) (lf 846773498580074636)) (node (lf 15638012041) (lf 9150611976940543574062) (lf 15638012041) (lf 15638012041)) (node (lf 111830139851395718072385586) (lf 16577232932) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101715094446217) (lf 1035935126880305176) (lf 8707908115977032499214) (lf 101715094446217)) (node (lf 33538661720085) (lf 6420241642551826022428) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104422856248672278) (lf 1117002666804641864) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114833147) (lf 15570108467) (lf 17114833147) (lf 17114833147))) (node (node (lf 123158188507292) (lf 837761898996252712) (lf 103364428267546) (lf 123158188507292)) (node (lf 94905178124558541550665754) (lf 9371972895929856196636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1099008066820260004) (lf 74770213584904) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304358772929) (lf 84671522357256) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 7305658333200028598407) (lf 3359035) (lf 8781343810401557757964) (lf 7305658333200028598407)) (node (lf 128104984289417) (lf 963877535526600768) (lf 108863462883376) (lf 128104984289417)) (node (lf 96718788228421268288241712) (lf 1144006672785473576) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13429788193594314358828) (lf 846758097833058324) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14161207443) (lf 3244399) (lf 6936669404126758780942) (lf 14161207443)) (node (lf 105015240155279) (lf 139647305891952) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794243) (lf 9298023806540972556346) (lf 1794243) (lf 1794243)) (node (lf 9224480056518695862450) (lf 135802302988330) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043618172539877081226) (lf 837755301926486044) (lf 891794094777778196) (lf 8043618172539877081226)) (node (lf 516153) (lf 9150368772665060474908) (lf 516153) (lf 516153)) (node (lf 8389402709) (lf 9372062998708729348180) (lf 8389402709) (lf 8389402709)) (node (lf 114852675792889672658419772) (lf 1071984262045827123) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88255274414894044227608610) (lf 878297596391964716) (lf 8707908122574102265882) (lf 88255274414894044227608610)) (node (lf 68723570860077) (lf 7895981169550786134046) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870067985174806694) (lf 1112518859460280328) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326211) (lf 891787497708011528) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 8560181037701221892104) (lf 1138823)) (node (lf 8412526040113757855906) (lf 878304193596047406) (lf 8781496945983028166692) (lf 8412526040113757855906)) (node (lf 103916399665309) (lf 9371720700947792756776) (lf 103916399665309) (lf 103916399665309)) (node (lf 62129453998121) (lf 12013633548) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1138699) (lf 3342661) (lf 6936768482219049484300) (lf 1138699)) (node (lf 59926672416811) (lf 1144024269602144328) (lf 140750105870396) (lf 59926672416811)) (node (lf 1630403) (lf 8265096202707324796972) (lf 1630403) (lf 1630403)) (node (lf 110620845065368920025317422) (lf 1112479278249050138) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822122132367603810436) (lf 3219847) (lf 1062927584633110542) (lf 7822122132367603810436)) (node (lf 3288703017) (lf 9371846792941266337816) (lf 3288703017) (lf 3288703017)) (node (lf 16040714383) (lf 9298113881832055013440) (lf 16040714383) (lf 16040714383)) (node (lf 16443547829) (lf 12013928496) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684861581) (lf 1144000076588236828) (lf 9932881940) (lf 12684861581)) (node (lf 2023575) (lf 864776897878818844) (lf 2023575) (lf 2023575)) (node (lf 6913040483) (lf 9298276031209849946212) (lf 6913040483) (lf 6913040483)) (node (lf 1148555360443678910) (lf 8781280757807751200776) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 8781713103371979554824) (lf 1409392645)) (node (lf 15503581351) (lf 878307492533633076) (lf 11811553322) (lf 15503581351)) (node (lf 9298023808194401697964) (lf 7822284270745919422504) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1117020816129425576) (lf 693632411363393550) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7527046286980775231620) (lf 3195229) (lf 9396011020) (lf 7527046286980775231620)) (node (lf 59927477723149) (lf 1135024766928781398) (lf 15838576734) (lf 59927477723149)) (node (lf 7896134315035445444742) (lf 1035922479812231212) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 70926084186217) (lf 1071941381091909658) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1253401) (lf 878294296514854936) (lf 108861181181966) (lf 1253401)) (node (lf 105564995961000) (lf 6346436651858344083484) (lf 105564995961000) (lf 105564995961000)) (node (lf 8043744303020015894674) (lf 954873079682203720) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303956283625) (lf 1071960077420576828) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12953313437) (lf 1035935127282958366) (lf 792718200034115610) (lf 12953313437)) (node (lf 16711622837) (lf 9371900838335818137628) (lf 16711622837) (lf 16711622837)) (node (lf 107598678076773038304280612) (lf 135805256138803) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926889525313) (lf 666607514460258312) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1543626759) (lf 3440943) (lf 81373255860236) (lf 1543626759)) (node (lf 128104447402149) (lf 1026927929907249210) (lf 15570108458) (lf 128104447402149)) (node (lf 12953575599) (lf 1008898683024703528) (lf 12953575599) (lf 12953575599)) (node (lf 68727060930667) (lf 16577052686) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3288457229) (lf 3359079) (lf 666610812995141646) (lf 3288457229)) (node (lf 1062952877763625100) (lf 1144039659006836836) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 647179) (lf 8412553066105004310580) (lf 647179) (lf 647179)) (node (lf 2007251) (lf 1062939679261089828) (lf 2007251) (lf 2007251))) (node (node (lf 32437673631771) (lf 1135014318682636312) (lf 6936669407425293664276) (lf 32437673631771)) (node (lf 103916265447589) (lf 7822194192156302082076) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108003719927611542) (lf 9372062992111659581512) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114816747) (lf 15839158380) (lf 17114816747) (lf 17114816747))) (node (node (lf 2885984291) (lf 954870334661230632) (lf 108861986488346) (lf 2885984291)) (node (lf 9224227824150620029082) (lf 9371981903129110954012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108203214782563847118798886) (lf 846751500763291656) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141303956119745) (lf 9445426594857286320136) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4899151881) (lf 3178813) (lf 6936714439023520940044) (lf 4899151881)) (node (lf 8560081976655523119240) (lf 1026927930309902400) (lf 129754184122416) (lf 8560081976655523119240)) (node (lf 11806492703664571351088) (lf 7084360466799689891884) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 139104127590605) (lf 9932529684) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 29139004497941) (lf 3342703) (lf 738668407033200654) (lf 29139004497941)) (node (lf 131404458745999) (lf 1144050654123114616) (lf 131404458745999) (lf 131404458745999)) (node (lf 8634058124478226382986) (lf 8265096210403906191418) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8121131093) (lf 1466410) (lf 8121131093) (lf 8121131093))) (node (node (lf 1946378261) (lf 900805696709787676) (lf 1062930883167993876) (lf 1946378261)) (node (lf 516135) (lf 7084360458003596869660) (lf 516135) (lf 516135)) (node (lf 1567320846489043028) (lf 8486529217773582450784) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 139104664527037) (lf 1153049059969204328) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 95119098552483) (lf 878307491996762156) (lf 792723697592254500) (lf 95119098552483)) (node (lf 68723839311925) (lf 774706004842872862) (lf 68723839311925) (lf 68723839311925)) (node (lf 57731273498697) (lf 1153019920025387016) (lf 57731273498697) (lf 57731273498697)) (node (lf 3326217) (lf 1062924286098227208) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286725) (lf 3326221) (lf 792708307516522504) (lf 286725)) (node (lf 99517413531813) (lf 1026915282369413164) (lf 1044925280483098660) (lf 99517413531813)) (node (lf 68723570810925) (lf 9298167906335885885470) (lf 68723570810925) (lf 68723570810925)) (node (lf 66527500755017) (lf 1112473779751305228) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 110511187370119) (lf 3408193) (lf 8707601870102859120652) (lf 110511187370119)) (node (lf 32438613270563) (lf 1116999922857476160) (lf 1071953475720167472) (lf 32438613270563)) (node (lf 17248559295) (lf 837764096207568940) (lf 17248559295) (lf 17248559295)) (node (lf 1135037413930401964) (lf 1044916484390150164) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 83418980732527781374738436) (lf 3359091) (lf 738668410522861582) (lf 83418980732527781374738436)) (node (lf 8781505959783715618958) (lf 7379400274593406222360) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6375989319) (lf 1035930176393625658) (lf 6375989319) (lf 6375989319)) (node (lf 7852564565) (lf 135805256138794) (lf 7852564565) (lf 7852564565))) (node (node (lf 1946329101) (lf 963877533110681628) (lf 8560081965106489327636) (lf 1946329101)) (node (lf 1515687) (lf 7379535384781250838556) (lf 1515687) (lf 1515687)) (node (lf 69825498701911) (lf 1117015860944175200) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153060609204256956) (lf 1153057310265835630) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1335435) (lf 3490073) (lf 127552476479496) (lf 1335435)) (node (lf 1368103) (lf 1026927929101942830) (lf 129753378816036) (lf 1368103)) (node (lf 106115557138605) (lf 783718701655769128) (lf 106115557138605) (lf 106115557138605)) (node (lf 136904835916005) (lf 1044933529236733964) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155211) (lf 3342663) (lf 8781442889593360089100) (lf 1155211)) (node (lf 59927477723179) (lf 1026937276360065108) (lf 9445777904215524180028) (lf 59927477723179)) (node (lf 178126521434116) (lf 9371900847131911159852) (lf 178126521434116) (lf 178126521434116)) (node (lf 1144045712696983758) (lf 1112492472388780058) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 2080579607) (lf 3359103) (lf 96766553096206) (lf 2080579607)) (node (lf 7583703081) (lf 9298194924635115274264) (lf 7583703081) (lf 7583703081)) (node (lf 15034073292) (lf 9371954901322555981888) (lf 15034073292) (lf 15034073292)) (node (lf 974935) (lf 1062946276330856496) (lf 974935) (lf 974935))) (node (node (lf 52228882915343) (lf 878296495940796446) (lf 1044916484390502420) (lf 52228882915343)) (node (lf 3825639449) (lf 8486403079600620503068) (lf 3825639449) (lf 3825639449)) (node (lf 15504007331) (lf 1144050653250650224) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841345) (lf 6493893499862860808200) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 303109) (lf 3424553) (lf 6936615359831718608908) (lf 303109)) (node (lf 57727649128485) (lf 1026927929504596020) (lf 891816085010481194) (lf 57727649128485)) (node (lf 1564735) (lf 8412616109902717845544) (lf 1564735) (lf 1564735)) (node (lf 1925227) (lf 135799215833102) (lf 1925227) (lf 1925227))) (node (node (lf 5301854223) (lf 3162463) (lf 1044912086343991308) (lf 5301854223)) (node (lf 103915728511117) (lf 1135030260728823904) (lf 140753058660456) (lf 103915728511117)) (node (lf 7047028807) (lf 9298276000423524368428) (lf 7047028807) (lf 7047028807)) (node (lf 13577380161132323242032) (lf 98417296883748) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1261038683667218440) (lf 837753102903230488) (lf 9530228750) (lf 1261038683667218440)) (node (lf 417827) (lf 8264898035527627112476) (lf 417827) (lf 417827)) (node (lf 16376307922) (lf 8486529204579442917448) (lf 16376307922) (lf 16376307922)) (node (lf 1121531563521933496) (lf 108857959956531) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12953297049) (lf 1134993976845107230) (lf 1153006175592464410) (lf 12953297049)) (node (lf 16711622825) (lf 9150593952646429409308) (lf 16711622825) (lf 16711622825)) (node (lf 130307766132901) (lf 806222407751811080) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926084087873) (lf 8559955857719852957704) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 693631311247785996) (lf 11208302727)) (node (lf 97318121808009) (lf 1116999922454822970) (lf 130849266450474) (lf 97318121808009)) (node (lf 17114325179) (lf 9298185926231953539112) (lf 17114325179) (lf 17114325179)) (node (lf 62129722662957) (lf 693635709898276884) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 149536802701320) (lf 3195245) (lf 666610816484802574) (lf 149536802701320)) (node (lf 61026184060943) (lf 1117019164512288870) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794253) (lf 9371783757939645825076) (lf 1794253) (lf 1794253)) (node (lf 2023603) (lf 1112519960850972708) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957988797898440714) (lf 878294296783290396) (lf 7305649324896429572116) (lf 85232590957988797898440714)) (node (lf 134702322458773) (lf 9150359765465805717532) (lf 134702322458773) (lf 134702322458773)) (node (lf 6376087579) (lf 1026937270790029396) (lf 6376087579) (lf 6376087579)) (node (lf 9372081034554964132026) (lf 17181892736) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1351717) (lf 92368305782824) (lf 10335535130) (lf 1351717)) (node (lf 35738222026797) (lf 9372062967922403770396) (lf 35738222026797) (lf 35738222026797)) (node (lf 131407277777063) (lf 12013600776) (lf 131407277777063) (lf 131407277777063)) (node (lf 1157564758855778496) (lf 738665111987978248) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 286739) (lf 3326223) (lf 846751503045066760) (lf 286739)) (node (lf 125906229469349) (lf 1116987274916986924) (lf 96768029491236) (lf 125906229469349)) (node (lf 95509714830349899919622172) (lf 7822194198753371848744) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 62129454227529) (lf 135799081615372) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 110512261111941) (lf 3522881) (lf 891789696731267084) (lf 110512261111941)) (node (lf 90068884532267570048622602) (lf 1144021520621748288) (lf 108864268189756) (lf 90068884532267570048622602)) (node (lf 141300197728433) (lf 864785693971841068) (lf 141300197728433) (lf 141300197728433)) (node (lf 62129856929895) (lf 1112518860265586708) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 99516071190675) (lf 3408249) (lf 9445471634152094990350) (lf 99516071190675)) (node (lf 3288719405) (lf 8486258962213521129496) (lf 3288719405) (lf 3288719405)) (node (lf 6375989263) (lf 900825486107148352) (lf 6375989263) (lf 6375989263)) (node (lf 16712114405) (lf 130853897093162) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537361557) (lf 1035935127148740636) (lf 8781496937186935144468) (lf 10537361557)) (node (lf 1466535) (lf 8486340029205837201436) (lf 1466535) (lf 1466535)) (node (lf 69825364418591) (lf 9372063005305799114848) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634616894) (lf 630578717441228808) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597603) (lf 3277083) (lf 1044909887320735752) (lf 1597603)) (node (lf 11342766243) (lf 107214061568046) (lf 8707908128071660404772) (lf 11342766243)) (node (lf 139101174472877) (lf 8412526037910170271784) (lf 139101174472877) (lf 139101174472877)) (node (lf 136904835915945) (lf 1071933684510515212) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3020005381) (lf 3244363) (lf 8707709956493916209164) (lf 3020005381)) (node (lf 59926672416805) (lf 1117009268907638868) (lf 130855172161606) (lf 59926672416805)) (node (lf 56630687899719) (lf 8412724198492798189612) (lf 56630687899719) (lf 56630687899719)) (node (lf 1144045712428351662) (lf 16577151002) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10671562903) (lf 3506559) (lf 8781442890692871716878) (lf 10671562903)) (node (lf 106114751783085) (lf 7895918118056491204636) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 1116998268758130752) (lf 6107603027) (lf 6107603027)) (node (lf 2023639) (lf 12616958003) (lf 2023639) (lf 2023639))) (node (node (lf 12819095707) (lf 837756401438113822) (lf 9445777882225291624468) (lf 12819095707)) (node (lf 8120705081) (lf 9371846795140289593372) (lf 8120705081) (lf 8120705081)) (node (lf 7047258211) (lf 135799215906830) (lf 7047258211) (lf 7047258211)) (node (lf 70927023743073) (lf 639585920185647112) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 10000375941) (lf 3195179) (lf 9445372553860781031436) (lf 10000375941)) (node (lf 89464347826477860678582308) (lf 1135006071473012788) (lf 1062952873400696874) (lf 89464347826477860678582308)) (node (lf 8523358271) (lf 9371846801737359360040) (lf 8523358271) (lf 8523358271)) (node (lf 16040960235) (lf 846775145766289422) (lf 16040960235) (lf 16040960235))) (node (node (lf 113811198828687) (lf 3342687) (lf 8707908114877520871436) (lf 113811198828687)) (node (lf 130304812884133) (lf 1035953271707844708) (lf 1062977062656868446) (lf 130304812884133)) (node (lf 15638012103) (lf 810743597954924590) (lf 15638012103) (lf 15638012103)) (node (lf 958563) (lf 891811143516471332) (lf 958563) (lf 958563))) (node (node (lf 10268893321) (lf 1008913529116033048) (lf 140747018862606) (lf 10268893321)) (node (lf 1466531) (lf 9150341751067296202780) (lf 1466531) (lf 1466531)) (node (lf 134154714497172) (lf 1035937872975020104) (lf 134154714497172) (lf 134154714497172)) (node (lf 8389615675) (lf 1071965570347876403) (lf 8389615675) (lf 8389615675))) (node (node (lf 105563720745112) (lf 878296496611885096) (lf 792718203121172506) (lf 105563720745112)) (node (lf 33539064422427) (lf 1026906484464451612) (lf 33539064422427) (lf 33539064422427)) (node (lf 9003074085041039229092) (lf 693629112828510216) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304359002305) (lf 693629112224530440) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 693631314737446924) (lf 13355835527)) (node (lf 128104447385737) (lf 1144021520219095098) (lf 1153052355081388074) (lf 128104447385737)) (node (lf 1581121) (lf 9298194933431208296488) (lf 1581121) (lf 1581121)) (node (lf 13429734148749317144620) (lf 1112479277846396948) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10403094675) (lf 3342701) (lf 6051225688587089690638) (lf 10403094675)) (node (lf 91277957943850287122137102) (lf 136352529055856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1794255) (lf 9371846808334429126708) (lf 1794255) (lf 1794255)) (node (lf 1859795) (lf 135801497583658) (lf 1859795) (lf 1859795))) (node (node (lf 8043492070650799079562) (lf 878297595318222876) (lf 8781388850795878055956) (lf 8043492070650799079562)) (node (lf 9002839869819446395028) (lf 7822203199355556839452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389353557) (lf 1135023662652325972) (lf 8389353557) (lf 8389353557)) (node (lf 70926889492541) (lf 129754385449054) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 55528894308389) (lf 1135014319756378152) (lf 140747824168986) (lf 55528894308389)) (node (lf 33539064504349) (lf 7084324430306089467934) (lf 33539064504349) (lf 33539064504349)) (node (lf 9076870068535266394278) (lf 1044933528968298504) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260675) (lf 9445471630853560107016) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 9445579717244617195528) (lf 1204357)) (node (lf 125905692565637) (lf 1144008872681259052) (lf 103365099356196) (lf 125905692565637)) (node (lf 106115557187757) (lf 774711502401011752) (lf 106115557187757) (lf 106115557187757)) (node (lf 57731139051561) (lf 891811141905858572) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 900812293645844612) (lf 3227973) (lf 1062926485121482764) (lf 900812293645844612)) (node (lf 26941055131685) (lf 109964249923656) (lf 127555966140476) (lf 26941055131685)) (node (lf 17248559289) (lf 900814490990870572) (lf 17248559289) (lf 17248559289)) (node (lf 69826572574767) (lf 1153057304226037780) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339626117) (lf 3506553) (lf 9529802766) (lf 99516339626117)) (node (lf 4362477615) (lf 9371720692151699734552) (lf 4362477615) (lf 4362477615)) (node (lf 1695887) (lf 8412670166292385923136) (lf 1695887) (lf 1695887)) (node (lf 16980549845) (lf 846773490995847216) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914386186389) (lf 1116999920441557020) (lf 8707754996888236507156) (lf 103914386186389)) (node (lf 2023615) (lf 9371783744745506291740) (lf 2023615) (lf 2023615)) (node (lf 8657838175) (lf 1117018059967430756) (lf 8657838175) (lf 8657838175)) (node (lf 9445881521099734106302) (lf 76974940848136) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 8707908112678497615880) (lf 1409359877)) (node (lf 11745419427) (lf 1135014320159031342) (lf 9445795905419894161444) (lf 11745419427)) (node (lf 139100905971869) (lf 837761897184313384) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108474212521) (lf 1153057303689166860) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 918820095354028164) (lf 3359063) (lf 891789698342109196) (lf 918820095354028164)) (node (lf 33538124849165) (lf 1008923977362178134) (lf 9445795924111591833670) (lf 33538124849165)) (node (lf 127007083520135) (lf 1026915280557473836) (lf 127007083520135) (lf 127007083520135)) (node (lf 70926084202601) (lf 1112516661644951578) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10671546503) (lf 702645114081869848) (lf 8707709957593427836942) (lf 10671546503)) (node (lf 864788446912544936) (lf 9150296715071022415900) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698602707) (lf 9372062987713613070400) (lf 14698602707) (lf 14698602707)) (node (lf 13872528070710259515448) (lf 1044938479656304700) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 105014032031887) (lf 954870333990141982) (lf 90170288537626) (lf 105014032031887)) (node (lf 12953526453) (lf 954848890426392604) (lf 12953526453) (lf 12953526453)) (node (lf 7047258149) (lf 135801497608240) (lf 7047258149) (lf 7047258149)) (node (lf 70926889590881) (lf 9445372551661757775880) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1105927) (lf 3326251) (lf 6493920523659648335884) (lf 1105927)) (node (lf 89464347826477860678565896) (lf 878307492936286266) (lf 1062958370958917674) (lf 89464347826477860678565896)) (node (lf 8523341871) (lf 9298113868637915480104) (lf 8523341871) (lf 8523341871)) (node (lf 16846282987) (lf 9529876494) (lf 16846282987) (lf 16846282987))) (node (node (lf 927837191354310794) (lf 3391845) (lf 9445804899425009385484) (lf 927837191354310794)) (node (lf 1062952877965025444) (lf 1117018065000661092) (lf 9445804950002544263272) (lf 1062952877965025444)) (node (lf 127556839325832) (lf 1116988373153480750) (lf 127556839325832) (lf 127556839325832)) (node (lf 2023669) (lf 98417297309732) (lf 2023669) (lf 2023669))) (node (node (lf 12416393353) (lf 107212585173016) (lf 9445777878926756741134) (lf 12416393353)) (node (lf 93091568025198314593337380) (lf 6641602571436743295004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419007622332438) (lf 1135017065582559304) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980599019) (lf 15570722920) (lf 16980599019) (lf 16980599019))) (node (node (lf 123158188507288) (lf 878304193193394216) (lf 8560136011600552755226) (lf 123158188507288)) (node (lf 105016045559963) (lf 1035913683719208988) (lf 105016045559963) (lf 105016045559963)) (node (lf 1099008067021611172) (lf 98415417835528) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304224751841) (lf 693629115714191368) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1122313) (lf 3391803) (lf 9445426597056309575692) (lf 1122313)) (node (lf 128105521160329) (lf 1008911878976176192) (lf 8781541988576371720240) (lf 128105521160329)) (node (lf 11806492703664705601592) (lf 7822203208151649861676) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139104127639781) (lf 846775146168942612) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14161240211) (lf 3260783) (lf 7305604285601620901902) (lf 14161240211)) (node (lf 131404458762415) (lf 139651063988336) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925315) (lf 900822187572265018) (lf 1925315) (lf 1925315)) (node (lf 2007157) (lf 108856349188138) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 878304192388087836) (lf 9932455956) (lf 1286173)) (node (lf 466983) (lf 9297942725255005323292) (lf 466983) (lf 466983)) (node (lf 6510256157) (lf 9372081013107238862932) (lf 6510256157) (lf 6510256157)) (node (lf 141304224768189) (lf 1071984266676387944) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 88255274378863047984037892) (lf 878300894926897196) (lf 8781695098869074690074) (lf 88255274378863047984037892)) (node (lf 68723570860061) (lf 8264916051025648255006) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908841) (lf 1071931485487259656) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 9127149576) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 8707754990291166740488) (lf 1204359)) (node (lf 8412490009117514285188) (lf 878307492130979886) (lf 108862657576996) (lf 8412490009117514285188)) (node (lf 139100906021045) (lf 6862972514117985091624) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500509225) (lf 9396215820) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 106507) (lf 3162439) (lf 96766418878476) (lf 106507)) (node (lf 33538124898341) (lf 963886881576763476) (lf 1044938474623057980) (lf 33538124898341)) (node (lf 1728707) (lf 8412670155297269645356) (lf 1728707) (lf 1728707)) (node (lf 110621361578709332567638062) (lf 84665818234906) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7822230220957885309074) (lf 3375485) (lf 1071934784022069262) (lf 7822230220957885309074)) (node (lf 4362477613) (lf 8486529178191163850776) (lf 4362477613) (lf 4362477613)) (node (lf 15101190345) (lf 9371900858127027437632) (lf 15101190345) (lf 15101190345)) (node (lf 16443416757) (lf 16577331248) (lf 16443416757) (lf 16443416757))) (node (node (lf 103914386137229) (lf 1144021518205829148) (lf 127553281785876) (lf 103914386137229)) (node (lf 9076653869361316282518) (lf 9298023790048298139676) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15504023779) (lf 9372063007504822370404) (lf 15504023779) (lf 15504023779)) (node (lf 2105473) (lf 9445363544462503018504) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 9445804897225986129928) (lf 2483134469)) (node (lf 15503515783) (lf 900827139937992756) (lf 96763331870762) (lf 15503515783)) (node (lf 9298023808194401697948) (lf 8412580081105698816040) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1049465172316979368) (lf 738668407637180430) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1171471) (lf 3244381) (lf 127552744914956) (lf 1171471)) (node (lf 90673421238059478307602444) (lf 1026943873429831776) (lf 15972810846) (lf 90673421238059478307602444)) (node (lf 8486430125394151096454) (lf 9150620983040286703660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722695729) (lf 1071955127940530202) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13745439023113) (lf 774702708119928856) (lf 891790797853736974) (lf 13745439023113)) (node (lf 105564995944616) (lf 6420223628153316507676) (lf 105564995944616) (lf 105564995944616)) (node (lf 1744981) (lf 9150539933640156676168) (lf 1744981) (lf 1744981)) (node (lf 141303956185273) (lf 1112519962461585468) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15100797085) (lf 86870747643934) (lf 10335109146) (lf 15100797085)) (node (lf 12953526441) (lf 8265105201110486532124) (lf 12953526441) (lf 12953526441)) (node (lf 130307766132963) (lf 135805658841139) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889394241) (lf 6493920521460625080328) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2617368583) (lf 3522863) (lf 8559955859918876213260) (lf 2617368583)) (node (lf 97318121824393) (lf 1035935129162006586) (lf 15838576682) (lf 97318121824393)) (node (lf 12953575583) (lf 9298167911833444024360) (lf 12953575583) (lf 12953575583)) (node (lf 68726792478821) (lf 1044913185855266830) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 3288457225) (lf 3408231) (lf 6493920524759159963662) (lf 3288457225)) (node (lf 8707709976289488437388) (lf 1144039662764933220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 876635) (lf 8486340042399976734772) (lf 876635) (lf 876635)) (node (lf 2007219) (lf 1062947929356861476) (lf 2007219) (lf 2007219))) (node (node (lf 50031738707987) (lf 1144021517937393688) (lf 84672327663636) (lf 50031738707987)) (node (lf 103916265447573) (lf 8264916049926136627228) (lf 103916265447573) (lf 103916265447573)) (node (lf 135254360244374) (lf 9372081006510169096264) (lf 135254360244374) (lf 135254360244374)) (node (lf 17114816731) (lf 16577822828) (lf 17114816731) (lf 17114816731))) (node (node (lf 2886000675) (lf 1026913083346157608) (lf 891797394923503642) (lf 2886000675)) (node (lf 1126003273486450842) (lf 1116978477548830748) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 108203214755541699262988326) (lf 846775145363636232) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 1157564759124410592) (lf 738665108498317320) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 4899282953) (lf 3309885) (lf 7305649320498383061004) (lf 4899282953)) (node (lf 8560118005452542083208) (lf 1035935129564659776) (lf 130853695766576) (lf 8560118005452542083208)) (node (lf 106115691421873) (lf 7822230229749414133804) (lf 106115691421873) (lf 106115691421873)) (node (lf 139104127590573) (lf 12013699092) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46731190542357) (lf 3441009) (lf 6493992582353198022670) (lf 46731190542357)) (node (lf 855780697969049742) (lf 1144050657881211000) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1941709) (lf 9298113878533520130106) (lf 1941709) (lf 1941709)) (node (lf 8121131061) (lf 2023466) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537051025421) (lf 900827138327379996) (lf 1071938082556952596) (lf 33537051025421)) (node (lf 516119) (lf 7379508363183486566428) (lf 516119) (lf 516119)) (node (lf 1567305452923551772) (lf 1026943867859796064) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 1153060609606975724) (lf 1153049056546578536) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 99517145063587) (lf 900827139401121836) (lf 846766893926006820) (lf 99517145063587)) (node (lf 35738221912093) (lf 9297933719155262193694) (lf 35738221912093) (lf 35738221912093)) (node (lf 57731273498665) (lf 1153057303420731400) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178765) (lf 1071931485487185928) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155655) (lf 3162383) (lf 8707655911099364409352) (lf 155655)) (node (lf 95119098552453) (lf 1026927928967725100) (lf 1062939679261016100) (lf 95119098552453)) (node (lf 68723570810909) (lf 1026907583976079390) (lf 68723570810909) (lf 68723570810909)) (node (lf 66527500754985) (lf 806234502648332300) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 110512261111943) (lf 3440961) (lf 8781388846397831544844) (lf 110512261111943)) (node (lf 58827831894059) (lf 1135012668542779456) (lf 8707908134668730171440) (lf 58827831894059)) (node (lf 106115557171377) (lf 9150422824656682041388) (lf 106115557171377) (lf 106115557171377)) (node (lf 9298226494919463764140) (lf 1044933529773604884) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 83418980840616371656237074) (lf 3424627) (lf 8560027918612425900046) (lf 83418980840616371656237074)) (node (lf 1071961176664227982) (lf 9371648634557661675544) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449731143) (lf 9150620990736868098106) (lf 7449731143) (lf 7449731143)) (node (lf 7852564533) (lf 129754385449002) (lf 7852564533) (lf 7852564533))) (node (node (lf 4093878293) (lf 1008913529384468508) (lf 7305757411287486660628) (lf 4093878293)) (node (lf 1515671) (lf 7822257242551085383708) (lf 1515671) (lf 1515671)) (node (lf 53332690001951) (lf 1135030259722092640) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089087) (lf 5239505895649074839560) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597579) (lf 3162395) (lf 129751499767816) (lf 1597579)) (node (lf 3154452519) (lf 1035923581135798318) (lf 130852890460196) (lf 3154452519)) (node (lf 106115557138589) (lf 9150368779262130241576) (lf 106115557138589) (lf 106115557138589)) (node (lf 128108608659657) (lf 1112516660705427468) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1171595) (lf 3490121) (lf 7305757406889440149516) (lf 1171595)) (node (lf 59926403964941) (lf 1035944475614822484) (lf 13288325190) (lf 59926403964941)) (node (lf 178127595175940) (lf 8265105209906579554348) (lf 178127595175940) (lf 178127595175940)) (node (lf 1144045712696983726) (lf 891797393312735258) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5838675991) (lf 3383707) (lf 792711606051405838) (lf 5838675991)) (node (lf 7583834161) (lf 1134990677303492632) (lf 7583834161) (lf 7583834161)) (node (lf 15034073288) (lf 1026926275673751616) (lf 15034073288) (lf 15034073288)) (node (lf 2040055) (lf 1112518862144634928) (lf 2040055) (lf 2040055))) (node (node (lf 10551816850382935736334) (lf 783713205909569566) (lf 1153002877058007060) (lf 10551816850382935736334)) (node (lf 8120639541) (lf 900805694897848348) (lf 8120639541) (lf 8120639541)) (node (lf 15772442787) (lf 1144052852273938544) (lf 15772442787) (lf 15772442787)) (node (lf 70927023808625) (lf 6936615357632695353352) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 9463472261) (lf 3457321) (lf 78074720927756) (lf 9463472261)) (node (lf 57727112224777) (lf 1035935128759353396) (lf 12616957994) (lf 57727112224777)) (node (lf 4362592315) (lf 8486403086197690269736) (lf 4362592315) (lf 4362592315)) (node (lf 7449976939) (lf 792711603165724686) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301985295) (lf 3211615) (lf 1062926485121908748) (lf 5301985295)) (node (lf 130304812916909) (lf 1135030264486920288) (lf 130857722298476) (lf 130304812916909)) (node (lf 4899528713) (lf 9372062976718496792620) (lf 4899528713) (lf 4899528713)) (node (lf 13577380161132323209264) (lf 135800692228132) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1261038683667202056) (lf 878304192119652376) (lf 127552879132686) (lf 1261038683667202056)) (node (lf 417811) (lf 8412471988117571960860) (lf 417811) (lf 417811)) (node (lf 14295908500) (lf 1026930673720262728) (lf 14295908500) (lf 14295908500)) (node (lf 1153058410315186360) (lf 1044943972181000243) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15100780697) (lf 1135014319085289502) (lf 6936768489915630878746) (lf 15100780697)) (node (lf 16711622809) (lf 9298167905236374257692) (lf 16711622809) (lf 16711622809)) (node (lf 134705812644005) (lf 1112467182413004808) (lf 134705812644005) (lf 134705812644005)) (node (lf 116061638510497148122693696) (lf 8707529810309797806088) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 13355786375) (lf 3473717) (lf 6493947545257412608012) (lf 13355786375)) (node (lf 128104984289445) (lf 1135009370007896122) (lf 1062977062656868394) (lf 128104984289445)) (node (lf 12819226783) (lf 9371972902526925963304) (lf 12819226783) (lf 12819226783)) (node (lf 68727060930605) (lf 806229005626982420) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1204243) (lf 3244397) (lf 8559955861018387841038) (lf 1204243)) (node (lf 25841409253391) (lf 1135033563021803622) (lf 25841409253391) (lf 25841409253391)) (node (lf 1925325) (lf 864790092018352180) (lf 1925325) (lf 1925325)) (node (lf 2056419) (lf 1153019921904435236) (lf 2056419) (lf 2056419))) (node (node (lf 85232590957989897410068490) (lf 774704907143184412) (lf 90169885884436) (lf 85232590957989897410068490)) (node (lf 6936804533563976614036) (lf 9297933718055750565916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569883) (lf 9150611997831264501844) (lf 14698569883) (lf 14698569883)) (node (lf 2072701) (lf 127550328913971) (lf 2072701) (lf 2072701))) (node (node (lf 29139809902627) (lf 107213658914856) (lf 127553684439066) (lf 29139809902627)) (node (lf 35738222026781) (lf 9372080982320913285148) (lf 35738222026781) (lf 35738222026781)) (node (lf 131407143526599) (lf 16577003528) (lf 131407143526599) (lf 131407143526599)) (node (lf 1157563659344150720) (lf 8560027915313891016712) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 9518673074317735018500) (lf 3440913) (lf 8560136001704948105224) (lf 9518673074317735018500)) (node (lf 125905424130181) (lf 1116999921515298860) (lf 792723700679311396) (lf 125905424130181)) (node (lf 95509714816837451367415836) (lf 8264916056523206393896) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 62129454227497) (lf 1112485874379390988) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 110512261243017) (lf 3547567) (lf 9395585036) (lf 110512261243017)) (node (lf 90068884532266470469812234) (lf 954873085252239432) (lf 891816086621175868) (lf 90068884532266470469812234)) (node (lf 17248559293) (lf 9150449846254446313516) (lf 17248559293) (lf 17248559293)) (node (lf 69826572574827) (lf 1071938082557026324) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 99516339658901) (lf 3424633) (lf 792711602964348942) (lf 99516339658901)) (node (lf 35737416622121) (lf 756688307798474776) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731087) (lf 9150485886046581620800) (lf 7449731087) (lf 7449731087)) (node (lf 16712114389) (lf 135805658841130) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537361549) (lf 85771236016156) (lf 108861583835156) (lf 10537361549)) (node (lf 1466519) (lf 837755300114546716) (lf 1466519) (lf 1466519)) (node (lf 105784551419033653416149022) (lf 9372081019704308629600) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358985967) (lf 6493884492663606050824) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 7158066364012550996100) (lf 3293467) (lf 1062924286098653192) (lf 7158066364012550996100)) (node (lf 11745435815) (lf 1116988374428614702) (lf 8781695104366632828964) (lf 11745435815)) (node (lf 139101174472861) (lf 810740299420041256) (lf 139101174472861) (lf 139101174472861)) (node (lf 128108608430249) (lf 1071955127001006092) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3020136461) (lf 3260747) (lf 8781496932788888633356) (lf 3020136461)) (node (lf 33538393350157) (lf 1135023663659057236) (lf 140750776959046) (lf 33538393350157)) (node (lf 12027664488512367419398) (lf 9298167914032467279916) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 62129856946281) (lf 98416626221082) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429659287) (lf 3539327) (lf 7305757407988951777294) (lf 14429659287)) (node (lf 106114751783081) (lf 8264852999531353325596) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150867) (lf 1135012667536048192) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 12617932860) (lf 2039929) (lf 2039929))) (node (node (lf 10671546511) (lf 878304192522305566) (lf 9445804903823055896596) (lf 10671546511)) (node (lf 3825541145) (lf 8265096193911231774748) (lf 3825541145) (lf 3825541145)) (node (lf 7315693667) (lf 135800021213210) (lf 7315693667) (lf 7315693667)) (node (lf 70927023743041) (lf 8559928836122088685576) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 11074117765) (lf 3244331) (lf 5682263784414951669772) (lf 11074117765)) (node (lf 89464347790445215167578120) (lf 1135014320561684532) (lf 1071960072789655594) (lf 89464347790445215167578120)) (node (lf 4228341807) (lf 8265096200508301541416) (lf 4228341807) (lf 4228341807)) (node (lf 15906726115) (lf 1112492471583473678) (lf 15906726115) (lf 15906726115))) (node (node (lf 783713206178758790) (lf 3490145) (lf 8781695091172493295628) (lf 783713206178758790)) (node (lf 130303739076749) (lf 125353654616164) (lf 1071984262045827166) (lf 130303739076749)) (node (lf 13490512009) (lf 9371846805035894243374) (lf 13490512009) (lf 13490512009)) (node (lf 958515) (lf 11006271524) (lf 958515) (lf 958515))) (node (node (lf 10268876937) (lf 1026904287253135384) (lf 1044913185855619086) (lf 10268876937)) (node (lf 1466515) (lf 9297915703657241051164) (lf 1466515) (lf 1466515)) (node (lf 16376307860) (lf 9150620998433449492552) (lf 16376307860) (lf 16376307860)) (node (lf 8523833435) (lf 1466462) (lf 8523833435) (lf 8523833435))) (node (node (lf 123155906789528) (lf 878297596123529256) (lf 8560081968405024210970) (lf 123155906789528)) (node (lf 67624059232299) (lf 9150611967044938924060) (lf 67624059232299) (lf 67624059232299)) (node (lf 1062977070778040484) (lf 738665109102297096) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141304358969569) (lf 6493947543058389352456) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 8559982881516640485388) (lf 13355901063)) (node (lf 101716705222793) (lf 900827140743299136) (lf 103365904662576) (lf 101716705222793)) (node (lf 70922862567473) (lf 1116985074618597416) (lf 70922862567473) (lf 70922862567473)) (node (lf 13429788193594314407980) (lf 81367283351572) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14161191059) (lf 3162479) (lf 693632410759413774) (lf 14161191059)) (node (lf 97318524477583) (lf 138547794247792) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925327) (lf 1026919678603984948) (lf 1925327) (lf 1925327)) (node (lf 1859763) (lf 103358119960618) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539944263818) (lf 810733704162213916) (lf 9445471637450629873684) (lf 8043618172539944263818)) (node (lf 9002857884217955877012) (lf 8264925057125391384604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107602973) (lf 1144030862041284692) (lf 6107602973) (lf 6107602973)) (node (lf 8658067517) (lf 1062977062656868403) (lf 8658067517) (lf 8658067517))) (node (node (lf 55528894341157) (lf 1144021519011135528) (lf 1044919782925385754) (lf 55528894341157)) (node (lf 68723570860085) (lf 7379472335485979164702) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076843046387410583718) (lf 1112516660436992008) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293443) (lf 792708304429465608) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 108860778528776) (lf 1335429)) (node (lf 125906229436549) (lf 1144021519279570988) (lf 8560136017098110894116) (lf 125906229436549)) (node (lf 139101174472891) (lf 9150359772062875484200) (lf 139101174472891) (lf 139101174472891)) (node (lf 66528037642313) (lf 1112497969007476748) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900812294652502150) (lf 3260741) (lf 1071933684510441484) (lf 900812294652502150)) (node (lf 33538393350187) (lf 1117002671837872200) (lf 129754989428796) (lf 33538393350187)) (node (lf 17248559281) (lf 9150485875051465343020) (lf 17248559281) (lf 17248559281)) (node (lf 69826438291503) (lf 738675004706947098) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136348821) (lf 3539321) (lf 78071634149390) (lf 117110136348821)) (node (lf 62126769446959) (lf 9371810764144247308312) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714439) (lf 954868681635692608) (lf 16040714439) (lf 16040714439)) (node (lf 16980549813) (lf 891809487940640816) (lf 16980549813) (lf 16980549813))) (node (node (lf 10537312397) (lf 1134992877333479452) (lf 8781541973183208931348) (lf 10537312397)) (node (lf 1368215) (lf 7822284264148849655836) (lf 1368215) (lf 1368215)) (node (lf 193522637217886) (lf 1135032458745348196) (lf 193522637217886) (lf 193522637217886)) (node (lf 1153061709118619838) (lf 630578720930889736) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 8781695088973470040072) (lf 2483101701)) (node (lf 15503515811) (lf 1144021519413788718) (lf 9445804912619148918820) (lf 15503515811)) (node (lf 139100905906333) (lf 9150422822457658785832) (lf 139100905906333) (lf 139100905906333)) (node (lf 136904835670185) (lf 666610813599121422) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 918828891447050372) (lf 3490135) (lf 8560181039900245147660) (lf 918828891447050372)) (node (lf 59927477723173) (lf 117660831318102) (lf 9445804931310846591046) (lf 59927477723173)) (node (lf 127008023044231) (lf 9150611975841031946284) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129856913457) (lf 1062934181702950938) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14429708439) (lf 878287699444989976) (lf 8781496933888400261134) (lf 14429708439)) (node (lf 97318457409704) (lf 9297870667660967264284) (lf 97318457409704) (lf 97318457409704)) (node (lf 14430134419) (lf 9372081002112122585152) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466164280) (lf 1112516663926652988) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 855771350710796430) (lf 963877533244899358) (lf 8707601877799440515098) (lf 855771350710796430)) (node (lf 12416622761) (lf 9150539909450900865052) (lf 12416622761) (lf 12416622761)) (node (lf 7852630117) (lf 135802302988339) (lf 7852630117) (lf 7852630117)) (node (lf 70926889590849) (lf 5682263782215928414216) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1006706695) (lf 3457325) (lf 6936642381429482881036) (lf 1006706695)) (node (lf 97318121824421) (lf 954870335869190202) (lf 1153030364848504874) (lf 97318121824421)) (node (lf 8523341855) (lf 9371900844932887904296) (lf 8523341855) (lf 8523341855)) (node (lf 1126030764565946594) (lf 12013649934) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 7600842271574514024582) (lf 3424613) (lf 5682263785514463297550) (lf 7600842271574514024582)) (node (lf 1062946280693858444) (lf 1135032459752079460) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 745551) (lf 7084387492795500675124) (lf 745551) (lf 745551)) (node (lf 2056437) (lf 135800692654116) (lf 2056437) (lf 2056437))) (node (node (lf 828746454143238280) (lf 1116999920173121560) (lf 9445804900524521013262) (lf 828746454143238280)) (node (lf 93091568025198314593337364) (lf 6862963500321660567580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135254360342726) (lf 1144024264971518024) (lf 135254360342726) (lf 135254360342726)) (node (lf 16980599003) (lf 16577790056) (lf 16980599003) (lf 16980599003))) (node (node (lf 123158188490904) (lf 878307491728326696) (lf 8707709964190497603610) (lf 123158188490904)) (node (lf 855787295844221082) (lf 9150620974244193681436) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1892455) (lf 135798813179912) (lf 1892455) (lf 1892455)) (node (lf 141304224751809) (lf 8559982879317617229832) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1677795335) (lf 3440955) (lf 738667307521572876) (lf 1677795335)) (node (lf 6789194545579406164104) (lf 1008913531800387648) (lf 11811930160) (lf 6789194545579406164104)) (node (lf 11806492703664705601584) (lf 8264925065921484406828) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 130307900350637) (lf 1112492471986126868) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 84671925010446) (lf 7748434236364146507923)) (node (lf 131403519221903) (lf 1135043454868357240) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925339) (lf 9298059835337991585850) (lf 1925339) (lf 1925339)) (node (lf 8389599349) (lf 108863664209962) (lf 8389599349) (lf 8389599349))) (node (node (lf 15944730714125) (lf 864776899690758172) (lf 81370169032724) (lf 15944730714125)) (node (lf 466967) (lf 9371729701549977747484) (lf 466967) (lf 466967)) (node (lf 8389402653) (lf 9298167937122211463254) (lf 8389402653) (lf 8389402653)) (node (lf 139105067180221) (lf 1112519965414375528) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88255274414894044026257412) (lf 837764098019508268) (lf 9445777885523826507802) (lf 88255274414894044026257412)) (node (lf 35738221977645) (lf 8412490003615593103390) (lf 35738221977645) (lf 35738221977645)) (node (lf 62129454243941) (lf 1071955126732570632) (lf 62129454243941) (lf 62129454243941)) (node (lf 3547567) (lf 74773099266056) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3326229) (lf 8781541966586139164680) (lf 1335431)) (node (lf 8412526037914533249156) (lf 954870335063883822) (lf 8707755005684329529380) (lf 8412526037914533249156)) (node (lf 103916399599773) (lf 7822203205952626606120) (lf 103916399599773) (lf 103916399599773)) (node (lf 108807456308923179341512744) (lf 16577036300) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 122891) (lf 3211591) (lf 792710506539778060) (lf 122891)) (node (lf 24741897609229) (lf 1008922874092453972) (lf 1153024867290562620) (lf 24741897609229)) (node (lf 1859779) (lf 954857686519414828) (lf 1859779) (lf 1859779)) (node (lf 110621361574202983892762670) (lf 135800021139482) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7822230218758660702340) (lf 3391869) (lf 1152999578522697742) (lf 7822230218758660702340)) (node (lf 7583703085) (lf 1026904285441196056) (lf 7583703085) (lf 7583703085)) (node (lf 15101173961) (lf 1008911877164236864) (lf 15101173961) (lf 15101173961)) (node (lf 991351) (lf 96763331895344) (lf 991351) (lf 991351))) (node (node (lf 846763051944411276) (lf 756691608145297438) (lf 129752305074196) (lf 846763051944411276)) (node (lf 1515577) (lf 9371810766343270563868) (lf 1515577) (lf 1515577)) (node (lf 15772459235) (lf 1117019159479058534) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841401) (lf 5460875831733246869512) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 106501) (lf 3326245) (lf 5460875833932270125068) (lf 106501)) (node (lf 8486285992611741450374) (lf 954870335466537012) (lf 1044931877552914474) (lf 8486285992611741450374)) (node (lf 9298023808194401632412) (lf 864783494948585512) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9150634525732254580904) (lf 806234502782550030) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2080497671) (lf 3277149) (lf 129751768203276) (lf 2080497671)) (node (lf 103915728511141) (lf 123158389456992) (lf 17180917854) (lf 103915728511141)) (node (lf 8486466154191170060422) (lf 1116987273641852972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 70926084186161) (lf 1112519960179884058) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10330428896601853558792) (lf 878296495538143256) (lf 8560181040999756775438) (lf 10330428896601853558792)) (node (lf 1466419) (lf 7084306414808068325404) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 9371900862525073948744) (lf 696403) (lf 696403)) (node (lf 1153058410315284712) (lf 13288128563) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12953313433) (lf 107212987826206) (lf 84668703916058) (lf 12953313433)) (node (lf 12953526425) (lf 9371909845535072895004) (lf 12953526425) (lf 12953526425)) (node (lf 128108474425509) (lf 140754065293363) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926621089889) (lf 6936642379230459625480) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 4764852231) (lf 3309873) (lf 8781316788803793485836) (lf 4764852231)) (node (lf 128104984289447) (lf 102263910432826) (lf 15972810794) (lf 128104984289447)) (node (lf 17114341567) (lf 8486529186987256873000) (lf 17114341567) (lf 17114341567)) (node (lf 59930565189677) (lf 1044933529370951694) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 3288440841) (lf 3424615) (lf 6936642382528994508814) (lf 3288440841)) (node (lf 1433647) (lf 126453166243942) (lf 1433647) (lf 1433647)) (node (lf 1486246157188972554) (lf 837768494254080052) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 2056439) (lf 1112518861339328548) (lf 2056439) (lf 2056439))) (node (node (lf 85231410240267290920763402) (lf 711654512359882780) (lf 8781343814799604269076) (lf 85231410240267290920763402)) (node (lf 101716973625493) (lf 8412490002516081475612) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 8412724220483030745172) (lf 1794139) (lf 1794139)) (node (lf 17114816699) (lf 15973376110) (lf 17114816699) (lf 17114816699))) (node (node (lf 11208532131) (lf 1026927928699289640) (lf 8560181047596826542106) (lf 11208532131)) (node (lf 1126004372998078618) (lf 1134992876326748188) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 131407277777123) (lf 1112492471180820488) (lf 131407277777123) (lf 131407277777123)) (node (lf 1157564759124410560) (lf 6493992579054663139336) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 40134926082057) (lf 3326269) (lf 90169349013516) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 105562445316160) (lf 140749300564016) (lf 8560118009301034123400)) (node (lf 12953575613) (lf 9297969755648862617644) (lf 12953575613) (lf 12953575613)) (node (lf 1135037413930598604) (lf 16577101844) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46732801155093) (lf 3457393) (lf 6936714440123032567822) (lf 46732801155093)) (node (lf 1071961176731410598) (lf 1144052853146370172) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1679501) (lf 9298167921729048674362) (lf 1679501) (lf 1679501)) (node (lf 8389566565) (lf 12013256746) (lf 8389566565) (lf 8389566565))) (node (node (lf 1946378253) (lf 954848892238331932) (lf 1153002877057581076) (lf 1946378253)) (node (lf 93696104730989123072213014) (lf 7822230220953321111580) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1567320846489042972) (lf 9298185957018279116896) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 1153060609606975676) (lf 1153057309863182440) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 125905424130211) (lf 954870334929666092) (lf 891802890870800420) (lf 125905424130211)) (node (lf 68723839311917) (lf 9371720695450234617886) (lf 68723839311917) (lf 68723839311917)) (node (lf 66528037642343) (lf 806222408020246540) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244301) (lf 1152996279987814408) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p40679 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10945338a4d0232056c07d9158a88f1c9c3a3544589d213c429293c914ce02a405281c90386265c4e2815b238f471c0c49066a887166429254418b324f1aa1fc95f018625aaa1ec1c90a4950ee17e823b0d494fbe9f7892491cb246c47253238e4e4c8a9f8d3f1138150e61e39322a86f19fc16b4afb8986148a579c79f0f662bca4cfcafb0f422baa1e9c34302b60f4a491c34307a5243e31b8522911b50d43ce80a527da1f3c4d689bd13821d341f4871f075a1bdc2398887111a2444447890f12461ccc3b986190c161964333899f1372268c10482d6a86b111c22689ad27da2722a19c927124950c653a8a82a85f15940d281609127246c44953c789d213c42924983a78e260aa16c16128574bf43fe53638c6e4d8aa14c8051102226aa13c88d111e248a432c91110c9509607f835690e7249c439542388ce0bf2a0ed41d14295086054941f883a4e32a0ec9f90f562832a0dc2330bdd50661068682a82f22142385415815e056c827541388b6502aa08c5bd0de5503e9e88356a76b1c9c1e293b4a81b03ec482c90506ad502e117832f05f9502639386330e81501e11782fca7a71c7c1d393d2a80b08bc18354038dd21dfaa00c4690d5122d638f86fb0aa61cdc9f788b4a7ff1c5c1b653fd8b8e087a9fdc18923154fe63d98a08a7db11949f6435786820d5a9fbc7290ea61e4a9fac9770f82263a9f9c34908520ed438b836aa7e326c43e089bca7df249c4854a7fa7de1edc3d98a7ea7df2bbc3e08a86a7b30ec438f93d8908f240442353ed81524fae1a5875f07bd28ce4cb87b3131d28ae51587b314654fa644393e79222243a9f2ca670f66297a9f1c7130efd4d9e0619366a7c3087c16d53df828a4f763fa891486df0d241b753db81fe01e47dc53c981520d2c9e453d984a61cdc9ebc8471202244a9eac349076a0daa9e9c73706aa4f46431890c94eb4f4456287b714e94f463da87c3150d280650087b514214f3e373877ca78f11ac9e3515b82fe456a9e6c7170efd1fde3fb888ca79716742e548239222208a9e4c45907ad4f1e05480a7278b04dc0db53c380f205129e0c7270e1a4ef41c28740a77f1c9c38883bb0e8124169df81428ff31fe448286d2a77f218c41053bd8b3a17ba9ddc88510c7248443153b98ebe1e5a435c7f910d60dfa9dbc887108b244442248db924e236a9dac70b0e8123fe48088fea7671bac1ce53b18ea61bca9d7c71b06d94eb64418470a7571ca423487970f321bac9d4c2f107394e9e3a9877d058e1dfa412c13907391fd63fa8824a74b0d2c394875f0de50da61a4836886db0d241b653a3814a0094009821f043a10cc16c5399814a4e649d0d39f24820ae4844539f853e0a84851539d95ee2bec3d28a82a4730aec91c539b8e9a0f461a183d0a73302948fdd21120f20a9c8fd53978f7a2bda9cac2a70c9219ba9c9c92711694e463a9879486070a7c7fd430186020e44181538f83be08fa40dc8970f0b23dc40d436786920d9a3c0c7850dae1e029c6c34b0eb20f729c5c7270e1a4d6a9c4c34b07ad4e0e3939382a70f1c543c15313889211e41bf931311054d5e3939356a70b1cac11b85a50bd9175636b86e90a91173e2e786d90ba94e0e1e2870f0e894e066928d890f8236329bfc383072209f29becd2d1b461e946d2537b8e32172a9bcc7d308be1e5a9bbc3c304fd4dd602792f6a6e7065c9b8c0a5009a02d2470c49309060e7230fc8990c3e1fc63f888e0a6df02941678501009e02da9b6c8e7112b242444a536b872212629b4c3c10e8d4d9e176837f10b6244443744bd893612f29b2c72726c70f143a3535d8b621aec6ca454fa6ba0e4c3cc45478a8e1b6c2a753618dae1ba42a2535f858202da9aec7290ab21ba43c94281846617c213dc27b070a0a029adc3c50e894d661e38746a6af0f1c3a25355814e034a9a9c23b0b3a17b29a8c70d0e7d4d3e05380d101a60254049813708ce0f0c977534d8d7a4d0a97bc0a525ed0a2e051828aa69724644255349837a14929a3c5f509a94d162d88039094d4d0e2d8866ca68315fc99fc801267b23dc45f533b8b72129a99cc5b9008a129a99bc0d92185214e3f88852a66b193427d53338b264cc627e8524a65f011425381f7265b226441ec8cb10794cae2898515060d4ca63268682909b246c42652fba5f62132993c5150a454c9632582e305154c8e3858742a643011412285b503e94c7e00f8017263b09cc04a531b878a09da44ec91911394c66359866ca62f1924336531586fe2184989c92710d54c4626392aea61f13fc291530d84ca0252985c84b12321ff2984c26d01294c1e27e93058a26148a978c46b0ea64bc2981c2c30d054c063fe88079232201a97fc14d07394bf648c8826905320a497dc91b10114be647588cb10054bde27f80b6a5eb1ffc41dc909107514a628a80d28a4f149c2708528a5e70ddc1be8474919f234446745538a56154a978c7290f961e5a977c72b04660e72976c4650ebe0f6a0ffc1ff041e00ba975c7290d464ba611d85f2a5cf4b946cf860f18d54b962fb85fd18dd4b8e2fb85fb1aa54b8611985eca5bf08cc31784b30bdd4b762fb859b0b7536061d0834103de0fdc1aa4d7b9b0235ec2ff8d7c9b03182c2fc8d80a5b704bc2ac52d984e2097c1ce52d787420f8c23942078b36176a0fdc1fb040e00ba398c71f0e61) (ReplayFast.packedGroup 6 0x1154446541b8e56506a4d3c537134d4e463949390a8130f14a0453c18c4a4f029dec72b27794de63949378a6a31c9c9a853698e4e4da29adc72726b54d4e395935285031cac140416f815205ba0b5c0a902d505c6054817082e702a40b9534589924d12260c49b098112e624d84b8819f029c06740d7814e035a3c9c7290f250f7e1a583de87bb0d2c1ee479b8e521e6a3cac7290f2905b6054816c8a77127429d40b9814a02e205dc0a5017502ce05280b28e8b1c9c3a247418e4e1d0239fc7270e7d1e66394879881ef0d3c07b436b86920daa2f7c72b0bdd4ba639592e88be71cac2f945eb8e5617aa6c0c7071b014b8639592e08bdb1cac2f645f18e5617c225dc49b097516a624f85a883c70d340f152df8e5a4b7a068c0a701a114a60538528816f029405b40b5814a02d296dc72d25b5155e39685568ab31cb42ac455d8e5a1572069c51b01a544863729120a71714545fc48f7889650d247ac6332715232634e859111ea23dc464542d813a05dc074942d0161526e1ce815106be0462a4cc51709f5525e0aa826f0121523e0a7946904de09744de948f03995256177839c91f3232c47c54938f121a72a48c2f70d51523e4de80a709020cbc1ce8069019d520e0a79482a91b1244a43548b80a20872a43c063290d522624082f50675521e032839ca907520c08d54858c8e1a72a41c01d012148ce253936d0cd91fee2d890aa89b722043fd409984e6025e04b80110131088e26d84d72465086e135839c802f088c00b821a81a7029c03582f901a552063898782a8ff0ed41df8118a8fb14c42b5547b84ea0e72a3cc853105d51263f194490fc951de014811ea8eb190c320859d0be551c61599470a8e7082413d54718536422a976c34b25d951be02184d70a86160425288bf917e23dc44b546d81be3ed2836c189030241b2a35c75d0f2d515e3b8866e9097515c425546980c2012404854678f220bec35543db8696118c1ed53598e4e4d62a32c4ff0a49518e1a583da87b30d2c1ec455b8e5a156a46fc91111bd518639e839ca8bf007c10e545d803e086241bc8d1106d516e11d8afea8b308bc17f481992122062413c82728af2464448545580c24d52a29c061008e025206ac0a701a948ce91983cd10a220b40b1545195fe0e7439e87e6a89f087c1af839ca89b012c0aa82690131512e36c86e70f0551263858782a88b1d641ec5431893e1bca9dcc84b123221ea9cec5950afd48ce26d84d924654e5e23482fea6c74d2c4715313829e024a97cc5930a49201644088049177246c45d5233879a0a325fcc0a700c203425f7cbef09662fe2895c5b10b6a48ca890c38d0dde17b230fc61f094d20b647b882c86670afc1994e498332046a57fc485092a0e7257bc4e309d227261a7834d005d271697c866e90bf232c42f44bf89364bbc1ce84bd097e08b4278802f0a6e15624dec1af03620e724d8c229040d23ae46588ea934f04cc2ac49258e5211949dc47978e521e5a446c74b0e421e8434a878a8e8f0d2408783b906d51d0e05483d786960f5a1cdc013004605d4724912b07360d740a88118873739241f08747014e0e6c3a1879d15ee26c44e2943508ee220c493892515fe22344de89c90e421d2c3c5868b0d2a269a57fc747073605d40e94af7a24205fc05280a720862a2e0d2909e8e870e6c890874724fe1d0c4e0815b15064fb45298a8794ce1edc5314a83a73a2bdc543879f15151d0e8958e4902ea004c01187270e860d8c3878120873744ac72481750e8e4d8c1b1839b072a2a0c1cd846b272d2bde3d587b715fd0e6e724912b0e8e05d49b183630152029c0db839b26262a0e93f874314ff29fc5418af70f762baa989ce4922561d1c0ba80a526c60d84989843f05ae029c05481b7072e0bf41b184f909d213c433f94310d5216742e88625281550c68958175014e02a40db8149272e008c009811b07364d843cd540b8b321f9a9f2c1db15814e5e3a385990fc54c4e3a381751c9244ac9b1834901520f7c0118013014e06dc0a4936102350b9e1739312a6c702a40098023014e10f408c8463029206da560c5b5265d29d6a188a75272e2b02895d121014a44ac0bd9054a38f02a40538387070606da4e0c9b1138a1edc4e0512b82fe448605280a920ce029c8788e4902ea1d1c009801b004606148ac80d91f9e053c04981cd02320244269835d06c209e41cb8391036d22ce45984de9c933924052912087af118c1eb5121830205fc84d4e49815202948e34a4d88be1262519c7270e8528be21281189457029ca0949598e4e4d8a3a3c4e909e214945268959288249fc27c84e90152029c0e48a2b1c9243c43b7876b02fe44848958a331326122433f87470b861d0a515d44112b229340e481cb038613c4274852324fe02a4009801b014e0364a228a2f0f662bcc51989bd27da117c06193e5281628aa517c0a90026006c053899f132627049f6845f0186298c517940b82b6502c0488fcea88b49fc27c84e90e4e0f043a384d30c6219fc3b59006949b2564a20927f09f213a405480a50026008c053906720864f1c0e481cb0386427c0d2876f0ed6257c84d90a302f6415408c84250d09269e18089a692b313a427889590a4a029405390430152419c0e1909f034a27124acd4450152004c01193c70392072c0e1899712b227140578a11082a)) (q (ReplayFast.packedGroup 6 0x4c8499684a6ab9716c435e9232ab93193435555b38e3656caae3c0eb073952dea5b8870aa27544c0b2549d8d7a5272a31c75928c5571615695c4ab4b0114ad255c58c8e56f4acb55a981421924459883110aa56a2ae1d32d03e94d3614d934caa97141caa555c1803a047aadfc59d0de556a6ad48160ab7b23ac43855bb808a16e425455b98c9221baadbd36107b156d645088aa832701340c980b4ab67084c1b455b185c20a22ad7c64905360a2aad6c2e12b57192414549b18a32019c4d855a9801a0a2aad3c3a70e655696a97932d2641568e3f9889b094d5686236833aaa53010ca94559f918a1dcaacec2c9016d566e99e84deab3320b400755978b724c62acac061292a4b8c0a99468ab2704dc2ae53198c8e4c62a3dc26128f54d36324934cab23142c437558980c25624ac549b1897626c425e549581a252549aa558f87720daaaafd55f0161563623083d8ab170184a52558981a24d540a9814b292b119ca4a558780960184986558589f605c43b083d8ab07080c01755818c960a2aabfc51b01a155f6034806b073952be28394ae88cb11943af83d8aaf7054ca435579803e087aa4cc49b293155de038839caaeb191c349866ca64b145c99255738b2a15eaab8c04701691fbe42987eeaadf178c31e40bb8a020b3c02780baa9331934a4c556d8a020b2405c556b8f0a2002ab4c819105555063889540aacf06944cf55038096540aab2c3bd04f1558e08c871d02352fe628d80d3137a2fe2ab0c3b706d1527e28d949eaabf50a4253555d8ca2556e32786f2aab3046408d871d06d1555e34284fb0ece157c2c055558e360dbaaa9c219043a17241b5555185be175c354554f853e532632581db29915536011811aaa97192c45455498c222d32aa3c8a9118d55162f695438dda1562a85c5072a1555061dd8a32aa7f03bc29d548b80520872091d48b06d504760918015023954f60d580d6aa77159c3795539a7a60bdc06981b1035e26f4a9bd2d909220cea46ec8dd116216eaa9ac1ab299954ce230888ea607193498155318a324d52a97c4c52a55213634d88f111e6213445088d9001212c2a96d2e3012154ae2da84a6aa53150c252542f858650baa93c5350ab154963cd87e2aa471d9c33f55218fce1f94a8fc7530f355476232875f0f3550462e19410aa3713842778682aa3326f406880d500d20bcc1ce551781a201a41ce55158a5e1562a89c82d09bd54462d58682850b0a140b2550f8ac60592a17c04b04ca0cdca44833d05e250bc97fc15525fd542e2da84c52a15543644e8890aa17129c2ec8891113a12c2a84c5c50d05541e38a877ea9eb53d4a7f5505809e0b04059550384da0242a80c5b903b619c49b1828aa9af010ca6b54ff81d205ec0b054fd826204d401752fb81924bec14554fb8ed61afc33954f98e32174a32ec65d0b0153de2a180430cc2197c2c088bf297953d641394bca9e7007404954f183b60a2aa77c6ed0ba553b62f184b8a9d752d444854e98ed61afc33754e7813e539632488a8a9c71fcc45954e189c202d2a6fc4c70949537600880d0a9b7535414554d9a90e0242a6bc66d26da52f2a6ac8551165534e3c686d31251534616d833ca99f125c0ea54cd831a528aa65c27306755326174828aa98f13b43b180d505e60f62a62c5611165530e0ef802ea983125c19d54bf830a00ec058535f831a4d7aa5ec543095152ee2ce85cca9730534971549b80a2526aa5bc8f90d3552d62b1886ea967158ca58c0e902c952be2ec84b0a95b12c4a55c69b295323e445154a580965292a53c265067952961328090a94703b40b654a181225236240948ca93f0bdc9aa5467a5b20ceaa22c565133d50bea468090a85b05240a8839ca7a70bdc9cfc51b01a94d7e076811a847f179411f534f85260cf2992c5e309794b9600480c8a5c70974137839ca5af146403680d095e7099c19e49b180c24d3a4cfc03b2859249e158947092431bf49e9491f8f3a28ca48dc5132885246628d946692232bcc4cf4909814250ba483c7231361240614a939e8a9f1ca42a748ef814a4d7a144c0a305110a3e051828e840f1c8c10345dd8e4617722edc7230bb50a460518290851b028c14648d981464c922a9c7250aa51cd638f87348e731c7c39c47338e3e1cca39bc71f0e6d155639285548f1b1c843c6478b8e421e2a0b3c0a102cd057e050815e82cb02840b241638142058a46bc5f925c923562fc92e282c302840b0435586820d521acc34106b1032604f80c891a3111c96b40b1813a02c2447c34b28892176447885c9093223c4244815911e2052369c9110da521b6488886c9103244446b47f391021fca43fc88110fd21564408854907f220441f4831910220c240fc881103d2036440880c9153246c45448b791a222da453c8d1114d204e46888129197240446c48579202215a408c90110212316490891e9163248446a4875924221d2419c921106520d6493883490fb232c43e47eb92121faa450c909114121be48c886e8fd324643f448af923223ba456c91911891b4e48386d289bf22bc26f48ab915a137a454c8ab09bd21c645884de90df22a426f437f90e20dfa436c86f06fd1fb6436837e801f1fb400747f38fe6003a3f7c7ef001d1fae3f5800e8fd31fa4007549d899216c401c9232a873063c05a84e502d950d63939438911b) (q (ReplayFast.packedGroup 6 0xd9ab9bc1e3005d5cd632581db053e1a6c47d828aae67019c04a573180be52baa5ac0a10c9652d2b97c2f72a615cb615a80b0ae5703b4a6685672e53558c2a2811aa8bf0044a2f5727803e4e1425e57258a0e12c2a55c507295612c2b91c69b11f7215447d57218a22133cb8fc06709795c7609d859303a95c6e0308528ae33011c97b571780c209bc12e89bd019d5c563b7840cae2706b40e655b7835a56da417c82f2e23214c147570f879a06040b240f181e206a40b6570d876e0d9ab85c19b01655c261b08218ae0f01b4992570584b2077c10c46998c961a62b81c5c90b821bca464c0d126aa068416f88c8ae0306f496b55ed89ca57b2b7fc3a706b15bf628884d4adf71dc432389c4adf30ee40898156adef01441b0821f2deb00a41a681df293517762cd85dcade710b43c054d38a3652423a7c4fd0a45162e324949c88af1d3c22b858b29a55bc60508649054a0f3426f8871105a214c0b2800d29c15bbe28082d101715bb627f88eeabb34bf49a5816305120684aec56eb807e1292258c05909615ba626c82b90cd95b9e2678522adcb1294b71c8bf0af55b8622d82feadbf2264475866a8a5f14bcb6ec1370ab15b6e36c854cadb3171434056d783564b5a07ac0f50a75583644a84a28aa71de43404487890e098c19e4377874a58320a3c1290aa505060a3837702815b561d38734ada713fcab8557780de55da34cc7890d3151de028947704415b4612696cfa7ae1cdab66c61327b15b2e0368519097553b628b94ecad9304bc2ad5579802255e2b63c051023e5b16014821eab830124ae08090ad871b7436a89bd27155b062888522ad7f1454a4a56bd8df61cd2b5dc7150ef95a362358798a0ef41dc88385b1221141de2da85b922a5320e38f83b3024a21b2201c3fd08060fc466b4b55990631ec5aa83e316b131ee64183e707da31ea625c2bb20ed311eb468c4b0bfe311ab5cc2c32c015ac664a8c930c16325a950d2a124ce0aec92552a1854e0a8c950542ba85602c2b4fc5590981320e5ab8c7907f2320a920c2a3055e48e4920507bad3e5ac483d569fad3e426e91c909b054a4222b4fd69f214531fe63f8ca30e0631f263fc7090e0231fab5bc2b9054e47f2648cc89192241dc842829d212941de15182b5240d324664482b7054a0aec83b4c89ad6e324463f83e319115adeb5b8c8307de31eab5bc3e907f631e2b5ac2b105360ab48fe56b3a556131c8135239854e48e2b50c1132d415ac6159969ead5f09141a981f8a6774cecb56d42901615aae41e81f0ad534cb40fc56a7907a5a9640180b0ad47179c26056a18e3a0db2b4fd69f24e20ad4908569f855e0aac90c507ba0f642b41549084826304c4017569da10616e4866569b87021d12b4cc05f0a120322b4bc40707da33dab3ed2bb034a4522b3dd67d2cf541ee15982ad056241eab4ac4f709ca19faad3c6fd2b4d5a4e9f388fcad23181c5ea568f90e62472b46c6190c06353ab45c6010c2e186c63556898e561ca4352568780de12f2b42c05102315a0e0758118ad03189c9de55c780a2047408d83492b8d59fe8a492bb233e559c8f4567dacfa59fc30d860d18c559feb3e8c6f0c2a3652b3ec6170c3a1844630567bacf659f46a386131aa559f630786191a9159ee6248c4b0c163112b3cc40f081a0e841ac567782fe158c0b0567583420752b39d33f0af959c64499528acdf019c25d54e581465392b36c05f096159ae27f80b4acd31d64b055667808e5672b32c5150a4957be0b895ef02d9598e28a8520acc31e242c8565f878609f24e2c9c5016159762458338acb713f434144af80be12bab2cc1c10a4d595ea59810907de1602b2ac7710b0153fe2b194fe91870b7c2944223917e1602063c4cf0a41031606380c5044521fe43f88c2aca7123c0eb565189fe4dcab27c8311185593627e82daac971ff40585649894a22fc2be5647835a06a4b22d639290e54b2b21c14f0092120424584912ab2521c075952cac8306ccaca563f8a2a06ac068563d870a055ab1dc1ab271558e60a9835d02315386324828e8cbb19742545455808e5384a2a559d8a025672b1bc061293d58d63cc879307061b5c51946898c6e4d6a340c68109ce1a22b19c23b0bd958c601789c9046a0e729dbd3b708f158be0928144ac5b1d543ab84faac5711543c556298bf2081ab13c011003e0882b12c2fb2c4706c406a562185c60a32b0fc4d100ce4c92b0ec7e50fc61c2c9ad561b8dfa1cdaa98c06d2a6158663a5878aac2f1c041d583fb2849585637d814327ba1cd2b09c44b08e9584621a8746ac1f0494b06c0ff0285582e0b483daac1358246258c470bf23112b04d6090c26181c6a256099a9e17f46a45607889658163db83ad0e6a580e9f48474ac03193434255ff8ea61e5a9cec561273957f6235879aabf714ecaad55f990de160432287670d09557629d955cabef21bcafac8e30cdd23be02788eeabe7193433f55f1908e219aaf5c24d2bd616eaaf7c463111d57b627b8682abd722c442155e98e664fa423955e789be579699e857aabc71c9c31d555b8d121a0c3aa955aabc3099c161833cabbf027414f81db2bbb02c43f587feabb71bb432b55d985be0352476c497067920fe41f88ecabaf52bc32395b4abab076c0fa55d382ea075aae8d0ab054e492aae7c04510964ceaae6c0450b6a) (ReplayFast.packedGroup 6 0xa5485f909d091613e427484f10a8a0cf429186830dda18d42e85567a5ea07da9fac17d030645729f8c6f72c09026e212842901354f964b1861913251e363a8878ca76f0a64bad4e59876e1c6c106836c958325dc4c787c12a82264a500c7510b121e324f8c4cd26490176388893c80b7016c02e886c935b0ea49db824c92ff0eec1b5493d87761d120eec3bb0e220da209ec4350866259a056c431083627da04dca01141901de1b1801b014e26b4056911500ee04f404d8299053e4494a529102827b00ec01e90e306c2440a04dc0ad00ee0d8c009801b012602444d6967d01621ffc44a84c309f213a405384d3099e451c89d952f094e440c2d585b1040a45244b384350d0d01de05380ad222a26b49f2967d06c60d44bac8fab224a00cc04d910303b60a7c03b8431058e24d48a480792ea64bd40f84077814e445414f803312ce24f40cc807721c603a4aef409b935a02b40539759224a3eac24580331cb2445472a83e127ca59f41b1809b057e0d8487180e912fe27e44b3893d0756106c03b813d13ee111ca5f84710ffa221c3f481dd10d925fe05680a72eb244944d682bf0916445415393f1229102b64d6967d06c6036c06c89f1052602b456082a7053e25fc80190271fc6122c9f8497f86c613e42748013003602449fa927b241a0d8410691830a8e1a1c2a1843512fd4fd600983630036024404984f909d25294912975f0d0a122c4ac9229086a4f269fa899295830a4c27c84e90026006c278923b1fea529424580930122134c267920104ba496c92882b900be4974a85975f0d0a1a0c92f83390eee4ef417a8a158f2e1a924f8c0d901b659f41b18013003627c491d8ff5294a024c26984cf2402496c928803d2d5a54ba4f8c0d9135a59f41a889f1142a3f8c01e96a5007a076c06c80db2006122c41e885303e2090419e833b058e0b7cad59026942b26b406c93e506c23f0c2b19567204527c606d967d06c613a4009801b0126024426189f109a6133c93c927300be142401f80b10ffa1ffc44e8895295e59b4a9784a724fa48342fc891b040a256450649f180260d8c00d80910482024c261967d06a213a4a52827313e2488c267921d00be142401f80b10ffa1ffc44e8895295e59b425392270bf217dc48d895915d527c60ed803d2d4e07c24d6c36306a2004c00d80a7135a44c492380db01b249bc8058093294a134c2619215252a076c4e0c29f158126b61b1801b014e26b415182b5055e445491d920101b252947fa49ada7ca59f41b180a90026006c50a80db01b227c4bb180911fea0f344d693c928421d0c9c483dd03aa0e0c36b8599146640acbae89c0935b13a427889730a4a06f4bae89ac93e30d8c009801b13e227dc1e6923b1fea024c04894a509a60edc900836924b61c6c2da8a0493e302a43a193891346118406189f0942b4f941b180a7222a0f34bb2976313ee4fb49e494210e8628544fc8a110f4a45342cc81d4aecb02a4009801b014e0244bac8fab224a5d9c03c976512895d9e05489d32ecb4f249c4846106755d8e27c84e9014a0edc10282db06d21c6c38b867ea8330b7c19d53f189f213a4a0c833ca7cb0d8c054801b014e43dc8de93e505320a7c8e591b5294a4fc29f2c0a9237a029c87b836306a2004c00d80db01b2472c7e98093294a134c26191b527ca479a173c2e105cd59f6054817f237a06148ae818923a60d848da81db2cfa029c87b836306a2004c00d80d91fa6024c26984c31582479abb0c6e70b952abe20993c8953f2abc5628579153d5d7e27c84e92eaf1de4342567d853e0a8c8da836123a550fe150864b05d254021b1d761287e02a405280a7029e0d8c87b906b27e303647e9436389d213c4292943f014a59f4bab818121520d8c0539047077216640e590c3146642ec0d293f0aeaf0294053967d208e50fc0879756acfb50fc087814f014e5d642b1817f278e257c2c985992ec65d7c4b3975d1f5644948a680330162200499e857f0ede1dac89882c72cf95d8e0539115034a4962bafc29f05465d7c1b09131034a4a4abafd103034a4882bacc0db01be3eaaa1fd76101525d7c8ae80a721ee5d54bac83b9030a4f1c2cc81cb287e036c06c91ed12ee472c7e9814d2756266c3d587a513264c8c4cb575f814e5d7c871975902ee04ec1a8803b01d2040c40c88bd0f0a200440b92fd222a5d549e38599039645348a28563296652fc9ce970f07960a4c3b3843f22615d7ebaf976183824f1abafc3b92ebe5d54bac817f12be4f1cbb081a5287e16640e593ab257e25dc4cd87af131d5d86baa975912be069406d9276aebf0534bac975f02ee03647e1575f825a0534baa975912be5d760d280d920455d6e159925caeb30294054906b20b605ec05280a920d6029c8239755278e0704babd0bb034a257abaac1c7278d5d4e15380b0aea305ec8354aafaea215d42bb8aaeaea325fc2b98996ae9f225445556c989361274b64574d87821f4452654398356063ca1c80b5003a5d2e27080d0ae931c3c9ab4909a6b24d9404b4829834a24244149698a8f3158c1e6970f28f25882ba3c39705fd5d164ac935901211f1e237876f0f8d5d0e023970a91b3076c46c574180da00bab9fc04f059602dab9ec04f2cd557662b183cd2e1e0034aec571588de5c52b10c64b2c41230e02a88c2ae77068406a57398772)))) (q (q (ReplayFast.packedGroup 6 0x11b405480a5004a004c19589dd159e0e6c5699541286a0f1c10f8a3305b61b5c3a1c43d0d9711841ef439b87521f0430c8479110e4f9cad3873314861bdc56b84330f01074623684e909e2288c1cd86cb0a4a148c56783390b320742365ca232b420e6e22480e50baa009400987430d960e6c10e46cb81ca1754a20927f0d96550456987b70f562b5c9fb8ada8d971d0c0f280a5004a004c52183a10d96088416c83e108e24eec1aa4743814a4e6416b8a048d971bd437e8ad3078a28ca2eac0a706120c541808a2281cb0394567836386320c9c192893481cb1d0c274891b0d1613c405385250a462b3c49e86cb15ae03944c49755039206f44a78a79137223dc1d587bb08f2220c43994332c322b6c9f68a5907d21d3449185d5057e0d8a2ead139034a4a7a072c68b159e1b2c56b80a9014e1754aa08ad301ca29e40e1832d084a2abc4dc8a2314b2030c0ad83f521e5039637b87b308020eb423d8887110622249f3887310221ccc2fa86190bfe2774565832b040a0edcbb182331446106413e844914b201d43a680e502fe248a2eacad7159e290c203896b14f20e844af93bb0ba925ae052802500260cc424593e092bf1eec23d45d595ae290c203870302ea13e405480a509e20d541ab81e501f2040416d8aa30916175421e93ed07be251623086aa8d97068cb79878114b229e41f08433086e111c5218989074211c4443888310ca50cc4a283570d961bd49d38adb0f5e1e2a4a2c0f902022a8c2ea96ba927b49fc1cd895915a61f043d98a792de62b5a1cdc0a505ae0b640128013043e4e8c218839b131124d65118a79145627723a1ca0509d2246c27885250a462b3c48f83af875e1d0a48fc31f014a07240e18989137202bc48f848b0f022b5c33384092159247e05480a5014e410c5459066875f2814567831f004a004c53c83af0f824e64569954104411d0e05290c324c20a9c96443af959e29e419e87c112b22b4a1b1c4e912360294278829305ae0b6c2458523159e29e40e8833b05be0d8c3e087bb0f5e2b4c56b8adb0e164e9a1b1c0a9014a029c86192612592453495f91ed0a1a15940d282e782fe56a20e8c07714860e84184895906562b4c51186fd0f82112423c93e92da9068e0548421271902b63869356813718ac352407789f213a405480a5014e0d4403b908f208e41ac49e809b02ea02b41f083cd03460b8409e887b0816103c236846f0ece430c0e887e707761c443a281dd0ee242fc2e2867e83a301dc05281a3015a24f41a8809b02ea423c054906b079a029c82382e1027a21ec205846f14bd068e0528077211e02a483580ad079a24f484e9441218655040d181d127da508454141d193ee294c5318a870f561c5c9d38a6a8347029403b908f015241ac05683cd07c224f41b1801300362abc4fb89452ec6274c0488ac0827b4d2c97e828d051213740068164815b026c0ba893d00ee02948548431027a109c0568a1113f2111c9f88199141a0eec388874506da068c579909c834724f404d80a500ee42a4218842713f20c9c504409b813624f44b380a500ee387470c908f014e411c054906b06c624d44d18997034642a42128977083225cc22383ab27e2264c1dd871114661e7423a88832866074484e82e112d60c043459619131e266c1918469280e258a0e8c363013624d449e8967014a01dc70e8e19211e029c82380a920d6268c4cb81a3215210944bb83ab083225cc22393f113261c441dd8a330f3a11d44438823057e0db407c891f02861f8c0e881271305068e05483e1079a5d8c4b9896327da2abc9c48743075e266c4bb846112be1e944b581a305cd268e04d893d014a02a403b906b211e508409e8973079a42a204dc0a5015201dc835809b14ce268c1b181d69347026c53a89a3014a02a403b818120d5268ea10893d014a02a403b906b215210cc4fb815b13464bc452f879d2a82507253ac09b014a02a403b906b14cf10a4b02409b8136247e0528077123e297e2cc90c2923f24f405280a900ee41ac847879d2a8229fc557891f084a42a41e68a5f14c61ecc533491f94224fe4506409b814a02a403b906b02f6060454f905b21521c741ae8077014a24f41b1809b2ca6430a04dc91f013629d2560c0791f2924f603b80a5127a2b0482d80a920d62bbc861954127922bbcaa08077014a430c84795ab217e0a6c84e893d091629fa577d75b127a029403b908f2b5642fc14d909d091a2b04149975d15de19a4b3e8aceaebb24f405280772b5642fcbad908f053642742468ac10526199c332967d15ad5d6e49e80a500ee423cad590bf0536427424680a920d62b0482d8293086a05ec4c78665131259f672c833cab5724f414984f909d21a143bc954100ee0294861893d1582416c14980a920d613e4274868527934fcc21a817b279124f65608293014a02a403b906b211e13e427490a9053a0a941e6907f217e542485e86850d061c5ca108e59127a5d6c52f4ac1814a01dc847967d217e56ac14984f909d21a14bae90a92ebe10d42148ac121855d7627c84e90526029403b908f2cfa42fc34294210e2e1a0c054906b053a0f3483f8a5f2a12083485e893d2eb7274c30c8a62acfb0a94150907f06c242a2ad5c0a5015201dc83595ab2c0b060485455ab80ee0294011801306c605d408d95630526423c1b0907f0542) (q (ReplayFast.packedGroup 6 0x19c7a381d11e2d3e069fc8f809e8b00fc0c28543001e4a9402a8819117a149c2c9857d0ac23d129fcd3f91e5705fc79553f9807e02c49f093ed85260742795c17503123cacb0f806727c32bcc7424f2b867e36e473c8ea71e562bcc02480ed216258e4a4353d18e36172a9d3d42d02313d167a293251ecd3e0678b93251e453d360248af3029e0634856948d2e253ce6024814f26bd3ca61a383432a1d38b6a0086a49beb3ce47c08e2d01b237d406d8f2903a23dcc04f803f274e015402f8f4d0a22133cb938af31d1e06149528785112e52f42d585b51dc20e6e025839aa74f00fc0e88f73068e0d143f48817274e3d34267806715e63a3c9e4c18525490746269809904e6074429353a7807e0d1c1a287e9112236f419f93a7098a54bca948ee11d1e529c132814f29414eee1a38345007e16c426295a2a773224425353a7868e0d14018804b0fd23b84448952ea7470d1c1a0803b030a04229cccf0b053e3b829c6c0ed02e2528c2318049029e03c4a96531380a25c22986c36113f250b4b4252fb868a0d0401e81f6801f0d1c1a292a50f0a003a7c0cf39013e5c6427f8df525ee02e402b8031009a3e0474752a5868e0d042a181089f030d1c1a287eb10560d0c0ba818f25f53ce679c8df500ae4a94794809f261a0a4c1a38343068a0b041648ee11f023c2c01b87ef29c14c3606c8e2c9e734a9479493131c5a36f419f930d1dc24e340ba8189030a05fc79c8e8f1d76122c0a7804901da591c0e6530d85260d0c1a282bf05863c2c79c8f8129c24ee4986538da54a3ca49898e2d05260d1c1a18345007a02c440188531e160a2406095dea6270a4c1a183450682599c1608f811dc23c2ca7085b9109e20ec02281f6a61b0d0c1a081890ee2103a984d56b02054a961498f0b254a2144416834301ba036c6fa8e2d2da659440c781751d1e4beea598ebaa54b0d0c1a295b0a53f1444b8f5139855a565a858c19107aa06b40b550ada15a024ca5c8094a15b019403192ff25c6025a80ac4170846073270ec64d0d5138662ec869a95e701249894aef829e529256dc04b26192b5e9c5971b15a7119c17f4acf80964c22565d429297d2b061e38a32955f224c478461f8bb2187a551c14f28d209a45fc4a8b8a2212ea543c16d09da0342541c83b109d29e6086802e94eb4b6419e4a6b893a50c2533c70f0e7d298e2b0850510dd297e35486a708d619543cb4a59ab86129a257c4c7095d294e0e0809294871584ac84a2b838e149a414c0e91051288e28a80d48d5b1084a9946a78d5a13bc3534a118d8a4f44ad34a0d81420f343259512941359ac28a94dc940b03b40b54a01831a05240d4972a93f3126c03894c293ef1e64492845f087d277637f874d0cc61dca4cdc6ff1335051e2c3814693a71c74089958e840f08ac349820693731be430989a387621cca4cdc6690e9a0fcc3b9498987665af24c1c3b10c321ce24bbc4531401253e37b873489f313e427880a728760c0249ac127028524468ac817f20a920461d486190dfa1f04af446898e1e1a22347c6f70c321cca1b1c70306ad079e1d686f707d21d3423a81a3a84e1dca02dc05b03ce2b4c0d184f909d219fc3ea93c68347079c569868f0346016c27c84e9014a009400995410cfe1a0c99182d3078a087a0f3c05b09f213a433f868f034602a49c68a59014e2b3c1b1881124fe4f1c3ec87cb14f22b6c1d684470ea211e4441943303ce1e2c511868b060120463ce87c10f4e24d453c468f8346016c27c84e90d1e20445698911159e19fc1b1842d24fe1f0453c491189f213a4488481180b613e4274881112231de433f481180b613e4274867f2a82290c34781a30026006c0118437085a4c8ca1a8acf1312046453c83c5129e024419380fb13ba01e47de41a380b613e427481a30d051b1637e83548347016c27c84e90cfe016c16182c70d8a27740d18a59102229e449e8ad3122225ac52183ed131207249e3496b876a257e38b8368927b1f5c1e0932292232b3c30c8acf09d213c429285230fb224443d3893595b6247e22f95fe9223029405392a5227242c426980d9202920460d18a5900b62b3c36289dd061219641d484471022244456987c10c321b2423987f71205244638586c508da0cec27c84e909e2029c29285230faa4c8c39f8385070618ac18388f7a74e1a92408c3e300ee290a362c30900b613e427480a90d1e0cc419582c714f2288c567867f2ec64e342248a4314b20e841f1847111062224a1988ff03ce2b6c27c805b09d219fc567865909e21494291859912b24fdc569868b0f821b12347c05b09f213a434145d5854e43ea1d7c6fd2da90e6e132821c83cf1a543d787512c5507460e5833c81cb11a43cc405b80b629e49e3859901ca281448f8ace81cb016c53c93c7038626e40e5894f0b3203942748013003613c405396f315ae148c5678363127a0cb4198848112d6288c4ee80910f325504061807912223ed202dc4e909e2149407280a703a20c0416f85d508da02a4012801300361664408894f07560ebc149832b13ba0244567807911ee0e6c56995412c6a290c10f8adb06821c843d784791f6a40cc81e8fff1fb63fb4443805b0a1e069434781e725f523de222844d0f322b6a408c59901ca029c0e883010baa11b40e081c711ee20441d7ca0509d213c41d785229023) (ReplayFast.packedGroup 6 0x3c40d8dad067e4c1c26184d31cba39044e0942f1c793a3e28594929d1715847b3481b8a2a206a678c4c5094d206e030935505de0b7c06884672a1633c4b1b8343068a00fc27e874f0a4a130c2678e8f0be2206c3258291109e225425385ab0d061a04328888f25e2339438b877f0fb20cf4132826f12bd33961a1834119ca337c3488cdc8263018405392e3011a04c240dc33f1b663a2c40d95891cdd3bd642996a49dc31c4c2e84cf1aa1601d4184800f06e20de41f0848b1d42038c19c94a704ba09bc40982f3111611c49c5833f068606ac4de86d50dbe1b8477083df0ba233c2770cdb10b6a36ea745c03f1dea206c74594f511224bf47c04e8fac6e0cfc6de8f731e16270440d8ee12b123a3a4e0c34506822702a87c84f107607daa85c5152a13134c3a75501829651a2a7bc361002d53d603080d126aa119c19f8e9d1b6659047374a59808a2962a6ec18d2e55530e15d96faa97b0104b5754b9807a577aa59c04329e951e6150950093ef4fdc4fb48118646204263dc29728f1079e3db81e68d33142c34c4403880631eaa50c3b32c2951061d2960ea8631bdcb0354278146552aa10c0452a15507626e94f6a63b134c98e44af8a1212ba508c3a71421502627f9442a803158cb874a9f82ea2a7a347c7b30d1d162e14d858aa4830f849205239856648e2623d68b188d4fe60249638a7c30aecb5b53c9808a54ba9ddc2c32a114e3602194bc92430d0449052a589a64c7a103c5f7040d1b161d386c4a53f012cb824f6f8a1259b23c6c4530f193cfe37e96fe9e53145cb514f2589fe02e2791c3a72c353c7e28d96249e2f05eca5949078bfa241a4b5c42912d53c063ea94349d970ee4b504ec98e2e58424d3c72d134d398e38694089beb37d47314eb789de1a12754c343068a3a9e325828e9d43122c19e41238246005a6dcc64b1b713a2e780952f1d853a1615182b51d8539ee26193069cf3130c2934e73898a52ba738c067099e2b6a734c8030c965c426f1c4cd04e936e61a1834505460a3a6dac5112dcd09d6288874e817f134c293400f807e027c1a38345001e224444b87e90f0a015c13a8f451b92036c13a800f112e1e147a280bf007e027c1a3834511221fa402f8e7900aa226441e80af099e14449f0874f25f616e474540bf801e225c3c28f4504ea00fc04f8347068a22443f480db017d09d601f809f068e0d1400788910fd2015c6f1803f013e0d1c1a2800f11221fa402f805525fa3e045798275099e3a9a13ac00f112200fc04f8347068a1fa402a805f01b62bcc0768049067e133c78b8db9029e063479c9563271a03062b38544801f3b2c06d8ea1001e3aa47388e6903ca03b4024833f029e063450080c1012e558c08c8db51e4609d4a3d90b106d139c619f8f3915e614f403396eb098a3c5c6dc8f4c9cd303047648f23029e2076136809681830cfc0a78f4d013236ea007c0db1d963adc6fa850f007e027c0078185031202bc7388e7301823a2c323881d0b7216c47348e85057e074240ec4a90ade15e4437881791c619c2060c48b058e0744a538e851cd20304a95400f801e39ea060c4c3098a1d3c2888e78817f00fc02a805f1cf2144426793e10e9e3a2c15c85b901624bd49dd400f81b63b2c75b8df50a1e00fc04f9529297a4a9400784c3103a205c3c2805500be02fc06088f9115a2004a5f8f291e2e144494f84bb0bae154479f8f2509fa148478f85931e8f15842c74f3f8c8e199434d4f2989862b6c14984c303a23ca42da8ece9e533d1c911851105721d3c7b74ea181b63b2c01f809f1e7e3ca47328ea1030a54a4a5e92a5001e130c3c2805515b6200474b94bf0b6a0a4c0e88eb09e533b2c75b8df50a1e00fc04f8347068a05fc2b18f29105620b440c87eb09be4a9402f86471cf23a2c9d1c511099e1d3a79fc0db1d96027c9d18ea99d9600fc04f8347068a130c26784a51d523cfc0bf8f2900be56629d1c14f007e0d1c1a28af3012e015403387eb10563e047508ea701320994758952f1d2d3aa629e8f391d514c3645685909eb3019c5794f53853e536a7a2c54327453cae2ca96609db701449864ecb81b2378a75bc0d91bc63adc2698f531d6e133c26180db0a2600fc7658f590c9a13f4b448edb1122129c2d585b51e324c0c7674edb9d6e133c261881b1cf6012406d803f013e0d1c19f834525fa1fa47c0805500be3a9c78b8a01031a053ca9681ad2e55206e01f81852a52206c9524ecb807e027c1a383450b62129c44888970fd21e1402a805f1d964f2473c4ecb81b600fc04f8347068a16c42538899112220f43f493bb00be3b2c5778f169d6f036c01f809f068e0d149838f2b1db63adc44c8891107a1fa402a8f450b624eec57993e19ce22b6c73453bb85724bea75bc09f01b64c1c7958edb007e0d1c1a293f90fd620ac7c08eb72776019c9f053bba60e144c19f9401260a139cb448e791e9a3a9a75bc03f098a4eec2528e8b1d6e501e29e8f38a8033c5c9dd8f24a7f301549f0caf31cf53d165798e8a9db700fc0c292a5001e1e1402a8897297a16c42da8f2515b63b6a795c0db007e027c1a383451e56017c3f5882b1f023d140c2800e9f0305fc7944f458a260cfc98284e72d123c6473d8f4d1d513cae7a28f2b1e8a00fc1a383451f021ff43f4805527c2587c5798e789f0300fc05882931f02))) (q (ReplayFast.packedGroup 6 0xcfe2b0864b2b21059e02c8e72826b098c09a40f3869e0d2c0b8400f807e0d041a28343001e03cc1498167067e0d1c725840f0162200c429887d08160c541448e40881f06247254347867e059c0798293001e0d141a0803f059a390471e83470162337440183112d550d1e0b3800f067e037c6e180f3052606140bf8e370fde38ea19fc16701e6003c72382c71c9606240b3800f1c8e13f407982c31c7a39041638e4b05260d0c1a28341007e02c43f588030b56214c43e828f081e1914a91416781e60a4c01f88190612037c0b3881b19ca376c6e6818928563e020b3c81901be14540798347059a059c5518dcf067e337446194b8867f36ac19f8175030a05fc6e48dcd035603b450280d121621064008806b274d2a8e0b388190a2a4e2cb8d950b2c7606c416f8ce119b9059e07982cd1032037c28a8ec31ba64e2cb8d950b2c7606840d88ce102cd206607982931b5a3c64796803f03122a8c40c80b09b5b03cc1638f1895470d1c1a2803f013a062405888030ffa214c97e87e91f02015474e949f1b723aea40cc1ab068e0d0c1a2803f013a200c3fe87ff10a61fa440c80551e8a034406784ed05be54d41448e6e81e7003c0798e548fdf06446d6833f068a03b40a7804921624fe45008119290e53641b08af328f638f426195cd1cb903ce3f780f3007e2a8c06f8ce5103637346ed8f8102fe0abca15481b81be339401f971b2a160b7c6d78cdd10363a726d9c269012136be06f938b03625c6c672851519c1339628a8347068a00fc04e81ab2c7603446ed805503120abcaee4aa381e63c6240dcf81105a200440d80b08fdf03cc01f8f1901be1fbc5518dcd1f0205fc416880101620a646e94aa381e63c643f7851527165c6ca8581a103620b7c6708167154633761a18345007e3372551d38b03625c6c19f8e9d1f0220ac40c8f451d9e39bc6d9836115464a7c17f4167868e0d0c1a2803f0556336c0588e8b1d621ff497e816699c3018419f8345015e06140bf8e651b5e3ac4579814f098651a4ae6822f1d2e09a49dd47ef81e63c6406f834706860d1401f809d03561454b1d80d501a2374c16f805505321fbc1444cdf8bb25c9266ec2991dea0a2266dc03f05565a9c9904c8581da01441b08120911f15a4a9d481b90360abc14c8eee90373c541518eea8fd700fc15a96a725f503ce00780f31ca91b4627e93070c6a4ca2367c5d929550de600c802d0431068e3c48d50826b0d6c00b40f3867e3c2c67280f3066e0ce41de8515068e0cfc1a2803f013a03549aa845d026a0154035839d0fd63d9c7b940f399ca0cfc78580f3007e027417782f319b616ac0d1833d092e12441bc86cf137a3aa2367c3431b6636ec6de8db71b7e0a8c35a8c8486f3223c67043718e360da20d1c03f103603cc19f8f0b19b616ac9a982f305de33941848343068202741978cdd04c608340d1888f18f202bc5bc8515266206f475441a386e21b441bc86cf067e0d0c1a0865919c2338c66f8c7919ae0ffc3dd81a308e1338680a83d899bb0d0c1a0827d2a1e0edc1e283d919be31e46708cdd1d0a17fc7994cdb85e60bbc672833f01e6206c340951b19b60cf424b849127761b5436f877e99b70bcc340888f2a360bbc19f8cdb04c64eec36a86df266216643bf4cdb86860d0413e83b7078a337c63c8ce119b63a143058f3299cb5974750803f103603cc19f8f0b29ea16ac9a982f305de02741978ce5041a098c9cc87770a2a4cc4a498ea8a73310eca8990158dbe1d844de839d0d0a01a4ba54ce586860d0413e83b70786543ca8987792722405463c8ce527314056a898423202a524c0eb5513888610ec0c883deaa1f1b5c37385d0a9eb3a8434087772a360bcc177833f1e1603cc40d832f09fa1d3c99886830c9e4b84a7a826309aa01b496b8e51098153d613e83b709aa4b5ca49c1ab037a0f7c21c53bb937a545a7b9c33f1b7a26f2785c2f70a361934a69949f0d560cdc19c80d5026a11ac1de92ee9d530d1c1a285150e9e034426180552b4539463968137073936c63bc95fe81e70cfc07985c52bc2099c3408017066e0ed49f982ef00a2087400f8291137a034427084ef27750a4639595e281e703cc19f8e5105220cdc19c8a2304e2097c19f845d035e06ac4de93891b610a46079833f1ca2029c1a38343068a00fc04e82df05e63aa496b851509fa1d3c99880d1098616643cc802100aa1fac3f4884f1122129c2d586810d06223cb1686450c9e1dfc14892e90e2e33947854f67909e36cc6dc8db69d530bcc19f8e51019a06bc0d593892662070c19e92d91b6336f419f827125b24bbc36a872906d23392079cdb1144636c4754833f1ca2206c1a18345068200fc05582df05de0bcc0794db1acba3aa419f8e5106860d141a0803f05be0bcc24581af067a09046d892d881e7122c19e824101e636c66d98dbd1b62192c148829f150607c2079c48b067a3aa405392d900d2034427084eb09de1a14341877b0eee16f437981e301e600bc0298199285a0732754c5c52bc2099c3408429002d394617b851b0c9a5a24a4f86ab066e035409a846b25b1270619b8339077a09f240dc00f06860d1401f881b138237d4720864b03a239747548e3d04ca39c419b833d1ca20b7c2628291109e225422d84a7060e16ac11a839a9d530d141a0803f053e16d4a878ea89383) (q (ReplayFast.packedGroup 6 0x201433885710161038eba780e3092e00fc7f185b926722264448889b11d6201c44e8805016205d42cc81d703a63fcc0d0812d1ede5a6416f9575067637dc6fc863725b211ac3f24ff3807e4ce444d8805016222442dc809d099a407c323850f2b0615c443740e381c63f8615c82a71fb9038ebaa974f0b32125c01f80e31fc616e499c88991122226c41e8853100e227440288151ede02c42eb817503ae074c0d0812d2d320b7ca6086a704be09c439487911baa0e72071c03f01c616e499c8899107a214c40a84cd1fe5205632494f12baa0b7c12094c081c713347f0409bae965c3c7d085b905725d3c26184cd26723ea404d97051f65026eb878599092e00fcba58fa105725d3c261933911362014058817503a6068418480e3102a240c44888ad113223ac2dc85f50f3a1a2c289891b0d8e139c91996e90ce6026c26e85770f0e16447d6575b8ee238dabaac4c32e9f1664293574b84ce125c9a782672e1e125c19e82bf0b32149c26984cd007e02747fa900b202e408c324818914c6592a268c4d12e655ab60c496aca9870afc19e4e4f8312530a726c175031205fc7d390df1c9e3934879804b029e537407681a92935552e44a954aae8f190c320859d0ba55caea1695c6ae4b16e4338400980124e62b8fc3cd02fa04f4b25541984825062b87c5990a4e133424b80d922765c3c14982b9054e0cf413390faae1f166429380d9098600fc04e91451036438cb878a632e27192488a409b81361f92b87c7fd112202c4252933902ea05fc0c4853d220643dc6429130ae1708e4b18570989d6138c29245bf8b8e16fc3795705807e226c40280b11122027432395330ae2560a32ec03f030a150ca6b865d297d5bfe03684ba8cbb1374400933d0ffe225432e56fb898a4b0a74bc3611d2d5bde153923aa95700fc25396eb0b5652aab6ac17f2d595ade0cc96f6ab2f05dcb1a964a9cd301846d9804b093636f47349596ad5f0f3409e56aba5825a9e2da9224a687191c35793428c3f16c430f4cf1807e16c4678461f807e1abc262861eacab150c2b09654ad4b06143b589c4868b14141a256a3893e078401756a18692047ab45c23b0be159f69f7878aacdb0ed41ce56538b6a2962b27c8952271591e1558299240d52ce2b194b28597013c165564180da146425e9439aa6208ec5694a87950e50e2b1cc6472c6b142c1a2562581de1512b0dc647296d5856b03964f29fd56be32395aeac2354a445f9606950f004400a81ab031e2a1ab07c0d1003a04641da81ccac0f158c2a1817b0af958161af811cabef0b7ca4542cb85965c2aaf1c3451121577e171864b03b6536aaeec35d0791576632594b68fdf16d414a87eea8f751ec97f8096ab9f1594ae1c8a911e156c605195b8ab5f5d3c99c55ab8ee206042bf55a3879a2d5a9c8c7cd2721565e053849b0a3254c496b81b1137a58c411d9591934e13026d9c04b02aa36caac7c45b093156267118e211379560e253936d0ce15606075802eaa9714f4252553b8c8e290a040c895094900260048080aa67191c283886eaa5f191c28388a8aa570604aec55198c92298a1eec76107b9545e2f484c0aa2710cc08e54f58c920a6c337433f81460cfaa55c53d2d8d524e323866e91bb166c46e85da9d773aec44c548bab9e3cb2a2bc5b91d753c2e35e8f0a9ecf054c7b3542b8862087a9d3c3932e8d4e662dc8a58a6c71bb42e5533f8c9251e2990c5b924654c5e9eb8732a5f70d241a6821ea43708141db843106cd44e6022952aa02b0d241a686dd0dde172c10f501381d65a127c0c26904b20e727b9c12d07393d9e1af96849e8b118c21e4f33913a52ba796c649054253c2785c5b10c920a6c785800524653c6632392329e2b158c0c096f09e174d349b195ae9ddf118417f4dbd8a3236f275dc2ad11d6192475d8ec29dd70ac4a2b4ecf934e00ba761c29b262d3aee429883d2baa0c4ca784eb78c92575441f86709d63191c35995f68437096c10d41f5808a16e489c883f03e917962f2938e9d170b8c14d8e8a9d5323ac3384e9d924621d43f64e9781da0654b42434581420d12745c40f26c644e2742c5b9055a19b2569d2d715a654c2737c04b05ad39a6053806100962722732c06100da135272ec2f301aa117419c4e55842e560a725c01727e60cf2723c015291539061a4834d044138f697484cd0bd938de01f817f1c6e38ee99f80b09c6f158c0bf857e9ba70d846e94ddb9ffa0a8c8094dd38332373e24584429b9b139427b86849b9301446e480172c4e088412b82631b5e0d349dd4dc986920d7ca8c83971b8701aca4a4dbf80da4b5c0d794949b7b1cac396806d098136ee0c4817f23b136e60589429094936de01f817d079a39a40584acb9596486c15192089b5f0bcc0d880ce9b5b04c404b4dab8ac615847ea4827aa52209ca7f4ce5a5b61bc497f4ce18916337624b929a95970ad414f924e95471244138833c9363150c73e48c3829e51a240dcacb2a5120662da87ef83b629623f5c1312a620bcc17792d70a32126c03080a700925404a3489c902a65654728872b098104c6a9882f325ae1464b1b806104e609bc098808d097a12ec890813725dd04c613782732a620bcc17792d70a32126cb1b8061014e27244d88e5109821cac9c28130881f076cac0440b89c23ada1a3cff90546403a1a2c56510dd) (ReplayFast.packedGroup 6 0x41dc253889911d620f44298d3d091655bc7b1916d290a5d2640d90eaa90b196483b86bb29093d8e69e956f007e19642ea9077094e226447585cf00120ae47b19107221a43640ba86bb0ed65076a0e866a9a7b00fc32c85d520ee129c44d8805113223ac0048d3d01625d24ba5975583124a6aba5c03f094e226c40280b10d76062489957498ce65ba63b58771253555be01f86590baa41dc253889910a620f447585cf0012122c0cc8f6322da521435d910d2832447aa42d107283244628b6c66d0ce619243b5911e9ec70ae4883910d0d7602bc5e64d3d85720aec87f45d58baa34f414981d122da0ae47b1516d85260744133809b057655d26fbc349069610e269ec5d5001200fc69e916d2ade5ba4a4285b9267203646fb903cadd309cc26981d10a4e025c0e3814d029e05540e594cb05be5ba444c885329263cb4b89c81b22fd524e40d916ea90b03647f6516d807e55bc8b68f630b723c64a49516daade09cc26981d10a4e025c0e3814d029e05540e594cb05be5ba444c88eb11f2214ca42916d1e5a206c8be570f89da139429154858d62191c28794851a1a1e94337516d903645b2b74c659007e02ac25384a50b5626c4148863d0c8608ecaa09323073a1184ad0c43d05b555be32c803f09b655bc2dc933901b2226444d883d10a6201405881892016122ca0c8ff4aadf196426d8f6381b23f8a26dc51304e6134c2938097260a05340aa81cb09ce532cb4484db0dba28ccba34d3d8baa002469e8f6327fa55ba7b1cf632adf03648155199899a55ba8b9c81b23313d8e13394890a26134c5678097260a019427396891ec64bfa69ec26701361754004803f1a7a4ff4a4991732ae9524e06c9028a7fb099c26992a5009639c45678527289a025c03281cb06760c1c1ca94752a824ff45194d3d9a7a099c04d94932aeb0364805549381b234f4a4954f781da526aa49c76d007e06240588801267a4e7481153ab89ce149269ec51304ce52242698acf0a4e148ca26809700ca018c273814f03965a242a3833b25fe4eac36e89b1146634fc69d87a71a7945ce3588e4e8bab45cc2ea9173292600fc3b591030b725c4cac154c38b724ce444c883d10a6506679694192ba9524e004914ca72b225c26e95e4a2e7099c04d9173054e0aec8885193829e0262206c0b1100621f4b8f83cd05be568420651878d62524a8b9c00904ce026c8a691310eda00fc0c480b110024cf49ce91449fcf4e541e687c508193c663588f189f9b0cdc24582da9c73060c05840ad857e53da04dc48b29850026baa80090136125c01f85992e9e133c0568e3905260ae415394a7067a0ce404782df299e068491185b1094e2244403969923fd38e624b85992e9e133c01f8e391fce16c425388991122226c4298807100a02c40ba8fcd03ae074c0a78155010a023c04581a10676461c16f9699103645948cb94c922e53f9e71c974f099e16647f3814d029e0554042808f0116461c911881b0b724ce48c997052355461e24b833b0b32407c48d8af709b5407e39387290fc93f9e24b803f03ae05d4726c0b10ffe225499c92229c735d3c2678599092e00fc13294a706760afc16f881b1c7216c425388911136201c40280b102ea06240eb81d3029e0684b4c91869c730b7c94a8815903600fc0c480b10ffe2254252853d24b64674b8f8f3923cd02b60048497015a0a4c15c82a7294e43ea056d74f00121664b84809b092e196401f8e4d0b9e41dc02d84a71132226c475883d10a6201405881751f9a075c0a78155010a023c04589c906760b7c40d80ad102a436471c86730d5e3cb426d911c9c9b0024ba784cf00ea026c24b803f04ca529c19d82bf1fce44cc888912f0b621924678923311361abc402913701620bd417881851c993f9e04d8fe1807e062405887ff112a129c2d891469db7206c87340098136002476d975501b23f842cc86590b9e125c01f8fe70b62129c44d8805016205d40eb95752b063fce3248ff49fcf19642e78497007e3f9c2dc933911362014058817503ae55d4ac186491ff13b6ebaa809b001237e42d88497007e129c44c889511d61fc42cc8edb05260a9c19e80d904823fcc7fe8293067a095c131833905760a9c04e82f51bae37547f8839d1fee14342b088ab1f9a05d40cc941d1f753f3680f81d69db7166401f84a71136201424b80d9016252fc0ba817f0312075c05695830c923b6c3238ffc9db71664ba7851312364f1c27396891baa3fc47dd8fcd01da42c476d84d4815b1d9caba80ad0fcd4ea606c8ff89bf3036481244dba9124ea2004cdf90baa026cbaa8df9007e196483b84a71136136c44c883d10a6201440a80b1092e05d42cc81d702765ba401f90fb00123e8ab74c49702ea075c32c90770b9e1924ac195758ece15e42bb87e72e92357a40ad1070572205488c4009848e002280fc12d03a53fce32386af0c4619ac39787670fcd37e66fc82a7222937e6baa809b092e00fc8a385b1094e226c40280b102ea3fccac186491c8a390c2cc93c72e9e075c0e9812d103606240bf90db222243bc028815101da42c46fc84d49fe71d9c0ba81890b32125c0eb81d30fce0f1c096815722620afc6e94df993f20e722eac2b90ba9026e071809a9bef191c287857081c7134cba7409bae965c3c04d8fe12eaa038a2b8c09d1132224444d88eb10de))))) (q (q (q (ReplayFast.packedGroup 6 0x4ffc21c54199f66404c7d651fd81b244ea75bc0811efa00fc8fe80d900fa440c2dc876b1d6d4ea6286886ea3fb036488a517181b245b68a591452027142c2ea4fe78ed6461a7f0c8970f0a042a31fc5d30c7d3df604082b9054e3df426484c524023fd473892509efb0aec15382b905263df492d4fbb84ca026a7bed24709160cf413392009ef303648994e4581b2451a40ac50d0ba9137e26f86d3a67a1602311c04b215917563b58647013a16542b08a432bce238c2508f6287b71ba43be43cf81b23f72040c009007e0f3c1ed80810b62129c44d880501625d5401f853e81030f3c04085d50b5f206c8ce43db879e02041ed8009007e122c15f85af0b62129c44c88eb0fe21b4c06c94a70136090431186bb10363f2a311c5b1246619cc64686230c921edc7ff46d3807e16bc2d884a7113223ac1e78081001245b435d97488b5f0f6c15f848b294e0f3c36980d9010217542d746d3879e02042ea8eda8b5f206c7e243cf81021754004803f054e0aec1e7929b283216c435d84a7113223ac2d79170879f00241ed8081079e1b4c01f85b1094e2264475848b05260364a5385b1054e3ffc40a8fba990b0b7cb4c48158d7616ba369c2a70baa0f6c1e7848b0526404a2dbd4eb2a510f3e1538009223e00fc1e785b1094e226447582a701021aec86d85af8ed60614a0e440d8276042a1e7c2a70baa4462040c3db0baa002401f8e451fc20f3c2d884a701b2226c40280b102ea16bcbaa848b057e0d84206843926ba1d9c1e580811ffd16be01f83cf0a7f16c48fe440d857e0d846e743cf83ca00fc6428815081a4a6c9358649079e1dc4ac143cfa4d63df47bc929b0d1603e4184803f0b6e16bc0c480b110061ffc43e8895094a14fc3b88649138a1b1c47e88652cf20f3c369440d8ed600fc40a8c85275205d40c680b10ffe2254252853d01b240940a7826515de5704032806306920d7c7f39489290e3cdc2068eb4a753205402880d9204a053c1328aef2906007403280632d0a558c1a494892936482e37185449fcf3c14a44839c9e230994a2f8aee902b3214788929b25aa036481c926b05d22052788c76b007e3c440ba818d0162200c475887d230e4a8c8fa8e371fce49a2788d2c300a200fc8c38f1111ce0994aa594829e2300fc32386b1138a03647884c858cb2122c15f819906c2373c21c8759190a00fc15f819906c2373c3b3848b08720f2c040920b0b56560c06c864726ba40da905c0ad04ca4ea27f0ce45001200fc9058fe10b62129c44c889b11d6201405897550d7619b433986490eda44427f0c5d51c8a482c7f09132a41739141ed85d5001200fc24582bf03320d846e784390ece0f2c04091190b62129c44c88eb0ce61aec88f408180a21924ac185ab044200a40ec8121051e14f4040884e9c8b0f6c14982a7057639149058ef31de203647f894a7029e5234a5254198cb24a82905ce4505260f6c0048659091606641b08dcf08721d649059419190b0ce417a877d07be1c5464254198b620a4c1b081991b9e1d9c01f84a7113223ac78982a701b23ff49aec051029e0994a2e94a4a417122c72282a705260f6c2ea9013a94e4ea27b1c6470d6219aa722c2bb054e444401f85d507b60a9c88c85b1094e2264475829300a2002432c848b03320d846e784390ece1d641a58f13223a391404d84870672095c17a877d073a50b407595629e27191c357866a9dcf50b4809839c87b71754004803f07b63b9cab784a7113620140588f631e26122cbaa803f23fb129c44c88eb2e9546e62a38d649e273d8c01f8ee72ade129c44d8805016222643f888eb0cb2173c05591b929a20904baa86bb0ce63c4c69351b99dce55bc7b1803f094e226c40280b102ea2264429883d11d619642e791b928325c4c8e2c6bb0ce6349c3b387b70f4a4d746cc93bf124a10f28dcc03f094e2264475974b29253d8e01f8ee72ade129c44d880501623d8c245881b27f53d8e773956f244600fc253889910a620f4a0c881b22f13b9e7738ee989164f82773d3e11ec60a9c15c86590b9e488c90580af007e129c44c87f1054e0ae414986bb179a064419e8d270482188c8b191b10f86584269ec2a724150f6e00485d51a7a00fc8fe8ee72ade129c44d880501625d5400485d51a7a3ba401f91fd1dce55bc253889b100a02c444c88eb01b20f6cba58491090205d4788814f0092556400e834f01d60244b2192ef065e3fb639486a687b700242ea8d3d007e47f4773956f094e22643f888eb0cb2173c05583db0d7619cca688d2704823c4e3db862287b700242ea8d3d007e47f4773956f094e226c40280b102ea2264429883d01b21964055922328325344120878103f20d44788814f0092073408e811926c203b41ed82db1922492a788c189201d3ba601f91fd1dce55bc253889b100a02c4baa803f094e22644758f192eb93b9e8fe803f09160664ab784a71132226c06c883d10a62014058975f1dce50647898f111ffe053c024817f2c8a4712773c1991dce3ba47f6814f009205fc8dc964581da42c45009644aebf00fcab784a7113223ac8fe974b007e129c44c8853107a122c911941924b55d76961974b8d761dac339556f8b7252162d89222a3fb0ae415382bb23fa0a9c15c86590b9e3d8c05792232416066435d8bcc9ec716c415c92229a7b175432c8009007e) (ReplayFast.packedGroup 6 0x4b5c0d58dbd0c8e37247be8767201a1db47f9500d9b7a122c09a8dbf06920d2c21d4ff3a53a4754acb918a9efb1ac43239187138a238c4578e8f234a05dc8f74d97854e497c5578f7d05760a9c0048515010202ac6cb852901aa01ac0d88f031e0a57449dd82630665365e15d82a70526002428a808101560bbc1798f031e0a57449dd81350b56365a7bec5b11b2f1dac6cb4f598a16573c7474aaf810200fc5578f590d621aec7d4876b2b0619249344f59955e020432c85cf007e3bcc7d484a72466226444d864911d6201433980b102ea3d363b692690f3a493c24591c49de700fcab78f18955f3bcc55786b10bc13bce15382b9007e3bcc2d884a71122178444e8fdd02ce47fa779c2b90102488a557c2a70572020400495310bc23f74901920505be191c7478aaf26893ba60308daf2c6e14646de95311b5a12f4177912125fd187e8ff861f24093b960be96f09d7f0ec4b6845e185720a9c90440818f3a002432c803f01561dac04084c30a2a19c421085270b263b946de92d72a621784b7f9701035606c40d781c305de099c4d38559067a026c3788293293638dc75f91ea9dcb3b5c8099029098e4ab276bd023098e4a9a040c76b0f3a002432c809d08420204133809b0f023b5c77292bd0ac24ab492f92990a0a19240c4886f11724e72772c4cd25ae149c0d597011b762eaa76bc0090a2a099c04d8eb70cb21e743c0876b007e1ac4727856f1aaa141c28584cd251d3ade14982a70576397455183371de63bc417793ba810300243ce84210cb202ac47380811d6d108628a84209d6f3adc3b5803f244e16e48b495829d6f00fc78c856f0b72141c90e40818a2a0a4c15c80811cba2a8c722825f1d6e3b5c7728ee327753b5e3b5809d0c8e290c45c80af27393ade76a8ed7277539161498ee90679239e26685e08adf1dac01f809d0c8e1ac48c389c511c6239c43788950ade12926cbc03f094e4db47b14cef8b72560a2f0c5270a2a148c2718671014e36f496b953100da5bfc25e9701036206bc0e082ef134e1564a8a85e10db61bc40f185d325b200bc321805315b7550408e433389160cca210c2f727a6108427393050a4a070c52f862f0675108617b8f1f2d121084355467189a64e2cb2c809889b7122c24881bf2ab11086a9c86eb0f2d020614982f71dd20ce2004c00901023df421084db0cde19b42d892c48cdf197426192c5098a468c7ac92ae8cbb4b14264902a8a8316e42d8923089b710847be80810986002432c85272e1e164c2a08513260a139cb4491770baa074426d826515b6026415f804b291200740e081c7253642b40b687711c6e3b022ead3112055150621080090a8217549fe902a8bab00240408f7d0842130c2938541205602648c9827302aa071c2a385d50cba468c336d4bf28524e3232ec4c30b5616e425086630c8645bc9918185177117562ea865d234e46bc323866d22fe0cfc47145d58b7212848b781851769150606c914c88433df404084c30baa19bc28993050a4e5c3c27385932d1210843b58e370ce21aec2a0826515b6025ca44801d00ca07040e392ff02da3aca338c0810986149c7be80090cb219c413289090136025c3c0814f038e368c5ef8c71030a18749fd4671813a15042d884c90ce6408c7fa8fab11c6158428695b8884319bc289808109864c1427396890a4e164c2ea8f7d00120c24ab7876b1c6e108435d92230a8219c42a18f5523ce3d348ce46719d6e56ec9ca86708a83391481244218cb2173c65a865d0ce6365c75b87812de610cc210854107c2349c6778d0107420d5c2238e6790c6505a337c5d5010219bc7338ff30d621aecb7d90291ce24ac27f9c0811efa17543378e67098600fc7f982651ce2025c0a7900d0b62131432e918ea01b4b0c8ce86472d493a8e751900d098a405a806d0251d47132426392a88cdf175433786b10d764b0a337c0810baa3a8c261852700123df47f985930ed638dcb8786590b9e19bc32386492df63ea49568cb51b2e144403384bb0f02108421b89a702e246f2337c76b007e02744e2866f11c63adc2b7916d10de143c28692bc9fe740a480990229f5316e42d8922e9d6f00fc47388952b7652142544ea38baa0204733c4c91c8917567be80810986002432c85272e1e164c2ea826701361e0475b8513260a5224273968922ee3fcc3b58e371f52012c04c9193215a071c2a389b101e6399c5dc81831d453ea604e90231fea1584324922b0942579c28685051f513fce26391fc9d6f020400485d504ce026c9fe91712019175604084c31efa002432c809d1d6e1754289930509b6139c8bb90230ed63f8c2dc8ff32457158433888e310de298c2868fa8a2ef178ca7696870d4a38b42ac86e90f2d175675b80810cb202ac2ea917720193afe323922a9d7b3af475f839ca4571dac3588e4f2d4a456c4e2500da05200fc3588e4f202640328bbc2db03a117562ea864722d3192492f510badc656ea2eac48b1d6e02042618f7d007e1754885876b22ee464ca6582df28f245a48099226a2d348ac8b486b12d4945de3b59177202640a28bbcfe5287e40c2885ceb701025064a6582df0ed651e48859013220920563c48d6e8bab3adc04084c31efa517440a919322ee14342ea925ea2ef499490191770d6216e4a6b48159ffa20547fb545da23a404c88b541d887e)) (q (ReplayFast.packedGroup 6 0x2c40cf87ff112a52aa557c13505ce0b7c00482ef05e6136c3ba8515010200fc7c18f8525aa40f493693bb0b624d1432482631132226cac18853100a0a34058809b07ea4a6a3bac0090a2a020401f8fa9094e226444d8853100a02c40ba8775092e166480f81d72a420f1c9ab86dd27751dd691b8f2d24d9136e00482f305de145417380810cb2136c133809b1de64b2a26dc0090a2a0b9c09a80810cb200fc05584db0eea0b6c55747758012145401f8081026a0b9c26d8599092e0bcc1778e1929863b8c3ba4e19892e0bcc1778f0d0ee9136e17982ef1f063e1491b926d27761244a614333835606bc75e83332e3e3cf479d89bc86673c3c78689bc85cf04d404080090cb200fc77c82e70666145429480d500d606c470c8f591ef6098c26d86730b320afc80f93bb0dd657f4a244f7b8012020428a80d50a5201ac70c833a9eb30024040803f026a3be419982e70a2a0354294806b1c3206c4a98833b04fa0f147ac85992a413d6601f8ef90c8e150495984a70a0e15c270cc4970922136e7bd8f7f13790cce00482e7026a020401f851501aa06ac0d888e70f32136c133833306764e2494d81bb24c23b94b8f817d079a2e3c34a8b9491cf125cba78599067618dca9044db85ce00242948011003a145406a9531026a020426d833b048248a42dc93392732076c70c44db810200fc67081bb09b6062499d949285cf00fc09a8ef90102002416f82ef05e6239c28a86cf1e325d3c26a8599092e002401f92d7034206ac7a6809b24b60b9cb8f8d9723dd0b9e94e91d50a1615841734f4daa4258749ad86d70f353c6601f8f7b1efe4eec40d8263235a026c0a8835f25365ab4a5546cf801200fc77c8647244655bc99c86cf11223c64b8292529e334b5c0d591c12c6a498a77cc6470b621abc9194ec78ad613ea473c00905e60bbc32c88e704ce145404d8ec71de7125c2cc901f2a421cf49dd86eb0f365122763c8e704ce002404d851505e60b7c09a8081007e4a6c8158ec724c25c7c77281ab01a200747799535031a15a41ec816a9de7191c01f809d031202c440187fd10a60a348b983cb2a66157c0b94ee59b2e47c2763c4cd25ae149c0e0970103122c165a080791609365e19f81892c95239e00482f305de0b7c32381350102196401f80ab115e365c2dc93390d9e560c44d8767100a02c40ba8e19092e166480f87e30fce074c39e88e713793866b8292569b2f02ac28a82f305de48a424b8599155e0b6c7688775a03e4eec1c3873d28a21f943ba879a955f125c2cc901f2e9e145417982ef067a2a8c31b93bb0fca239e375879a915f1334ba788e68d9f4ce429fc84b081d04d60408293054e04d429f867324d914fe15d82a70526002417782f30bc23c3c786924f0a2a1b3a09ac2bb0526020409a853e8ce7125c19c453f99c20ce209ac64705760a9c15c8293001200fc05582df05de0bcc09a853f0ce622bc2d886af094e226447c8aaf0a0e3862557c5151df2491477b86ce915f145414995d11e063c14367c487277519ce32392051fba47fc35786ce8a7f002409a864705760a9c15c8293007e02ac04e92d7035619cc2d884a7112222bc5218dbd0a2a3bfc29f9248915f480cb1a91b08ce736f428a82932ba24814781853f890e36fa09ac00905e60bbc15d82a705720a4c0408ce10a2a0cf455182671d8a3b1c9dd40818012020409a867305ee58dc29f4673801204d426180810ce60184b1d971b2b0e2bcc77482df155e22bc7d48d97098a19b48cb4d97a45e49a4324876b28f122be00486732c7604d426195872e360b7c55780811dd2018457986470d62365c2d884c52686238c4578e8f0cda46426cbc0090ce658ec09a84c32b0e5c6c16f8aaf00c20204579803f0ed63df2339c009026a020429f8009026a130c0408ea305de145496b806d2dfe12f40d795448a7f54c47514135801200fc29f80612c6e4e2cb1d971b1b5e06840d782ef0ce636cc5778d97026a3b9475e85b10d7648cc26e8649133e45f26cbc53f001219ccac5938b037e09949a74673801214fcb8d82df2c7658dc0408659007e173c5578ef31f52129c44c889b11d6214c40280b102ea365c35d92330ce619247a64d97a45e3cb49344aaf813a0ae415385e1240646c432386b11eb114fe004851501021e7429f82f701a63c7ca98856f09ce1aa435585ef0dce1e5a2b7c4d5260914fe01f8aaf1b2e15bc29f8ee5801214540408f751eee4b3c78c85292a62035403592b1035626f428291f504c6159419992a31dca49a278cc0811eee3dd40048515007e0b7c17782f324d24eec1c38f19057e4a8cb8f881b23ea46ac0c694f69e3300240408f771eea0bbc28a82f3277639061318491067915be6cb8aaf010200fc358856f0f3a00245578d97026a145406a81b10f3214a403580112a6200fc78c85b10b560204a2f8e4104c64eec7b5878909aa326209ac03f1e3216c42d586b100121454040879d05e640343cc856f05be1ac404e8ff301a206ac09a90130eda37247be4ff38f3a517cb13832f277e323466187ab197d04d616f8647013a06ac0d780cb2026372409a8ff2a0271ac43238f4b1ed63ad474785652a5e23c209ac13509163724a4a8f7d06920d2c3b3843aa01b0b7c01f8f190b6216ac35880090a2a0204806856f857e393c01f8f190b624a74285856ea01b) (q (ReplayFast.packedGroup 6 0x43ea645c2670b8a392cb6c4c85870a4032500c28700123c3c9f686d19036467a1a3d29705464972144c0091ba50a1e01f83471eb23e0c3688c8b050e16ac253889b100a02c40ba8891100e053c0c4817f14024a54163848b039a0ce40d08c84850f13f401f809d029e0a1c25288991122226c41e8853100a02c40ba818902fe28041448a63252a191416386828513498c94e91ef058e3a5c144922294033c240a7804923be4a447a58f49140253740d682c725c63a82143cf09007e027429e8f3923ce496c95492b90ac605fc0d280b10ffa201c97e8a632d320a1c0b14f0980ce133c5794df9879a135a645c6d11bf23e0a368cf190da1030664595630181322e79c818d299a56dc0b849f78d021a0c994833d066e193c49e92e90c751b467ac8f83068e403c27e803f0bca404c25388911136227440280b102ea3dec80b8f6f0da2062480546d1858e122c75086350c661b44ba78c951916325c4fb87c11e1232627bdc4fd1ef5404e27e85ab1ef73dec01f900b1fea408c6cb8e3b2052246c8155011a86a24f40eb500f81b23e0a806c383060d3fce385877e89b303b40c6817089af135c26c816582ca00341474fdd84e63f361638ea09b6f076c6db4f839f06451a7d4d6fd0a4d3e1616386810ef6556a7c1cf59068e13f42f2913b1f0a3e0c8984f85a28a13f401f809d031238ec058914d0ffa246c531914b0c9644527c1c2c709163dec75086330c6a325cba78c9519161f048a64e3b807e062471d8f7c9eff066424581d69efb1dbc9ce4f7b89fa1794163819909163a846fb95ed0d024ca419c825f0ef60c1c1c9839508c2119c2ae955b0872073407781130a753de6195863a9eb300247878f1925813cd622c833a9e33134c8c94f0f80120f3c6e9c0d9204d0f3e00491488513076c750848b04820ce40f882df06a20a241e58438868f0a4c6e982a3079e3c3c028834704ca22bc7828f0c868f0f3c6e983e11e3203641a34f19879e374c15191189e1f0f3c6e982b524450f3e14981d1079d3c36024814f1e310f3e78682931e1e3c341498dd305460ad41e790fb1e1f014413385c5043a077c2e284fd2606099caf0833709020c1a786cdd307c24a8414981d11ba60a8c004911b001203647fd4ef3ad1239126f7cee51fc5374e6e98def00920a4c0a781d11e6e3cd478c8265242e0a7c9254ee781da063408c4def9ba637bc78782671de537be6e98f0f05262a8c19b833d0902125c7798def09fa17147734ef3aaea3b8a773d3290d020c1c991823b0c753b8e87f829f222137be004913501b240426e9cdd327da3c34132825d03320a4c0a7848b039a075c6f784fd0672119c99583070a4619349949601099e4ef497886a49cc3151408e4def801237b6916829f24cd374e0cc8ee305263bcc6e98f0d01b237bc6f6848b1cc20ce41b0826304ae10e42308ee69cc3122c19c822f09fa4dfc13e83c306ba04746e787150a8a1bb418385d12651374e1498e5f1cc2122c7508339045e3d641b08dd308721ddc23083df285a3a5a7acd107053e4462779cef31dc706647718293015e3c3412f826709fa3d62784c69120793b8e77180091e1a099c06c830386063fa276fcf09053e3b7a771c1991e1a02bc0048ee309fa0a4c133825f1eb3122c2f286d11bee0ce41838393072a119c2308073039a10fc21c81110eee1dec089810d0aba29ac7ac85bd0c6a078c4bd802e9eb357b4afd4f0d85263a82771cf0d1dc53cf692a829f243d3cee8e1829f236d3c66048948d06793c3e7bc900e9e1b099c04d4ef3801240d406c91529dcb0a7c7fa4ee3a2120a7c88d4ebd8a1e15940d296609d6f012404a957b012d3a46aa08a330e1a087a722c39d0d9e0cec70cc45f0d55372626993048d9f0bc43674dbb869e5a820cac195294534f636e8a32955f1cac3938640915f0d241a682188eeb133cb9946cf85ea0e72337c5130d55197612395d4803f014497d801f00d2513a30fc4e50a49179626696c08bc3164c2934333869259b2056c05106c202b4989802903c24dec090413580d61792098c5ab28bd02063ea95408013002409a971b001204d4a98813109860204ba785d4826b04c42618081001204d419995872e9e1504557866d0cdd0cce09a813109860204ba7865c826b0024338813109865d3c09a826700120bdc16f8131010200fc28a809b0baa3adc94d92d703564984b8f8ee523f10b9e2dc8f2d1506575209ac13109865d3c00481310102196405588af0ba904c600481352e360b9c004813500c236bcb1b8081007e0b7c177813104ca562c6d9851527165b0c0df81c10e8a4d3c04d952106663be478c413180120bbc16f82e7026a01846d7963702621b3c3ba413185ce002409a963705720a9c72285e1048204c430f4aaf857234f2473cfcd2995136e0d58172884306440e642e7801219c409ac009026a0bdc28d80d31e3e54c4173856f09ce1aa435585ef0dce239c3cb42e7801204d417b84212e9e246ca60862f09ce534a09ac08100120b9c09a953109b64b2c473c4d52e9d136e28a80d5036214a4034806b11ce3e0c7c29537277504d6004851505ce04d432c82df05de0bcc26d8775155e125c2cc901f1b76098c19593bb0dba1bbc2e5881b1b923a426ddd74f092e0bcc17782df013613542cc803f01564b5ca9081ab06660f1c02e8dbb03ae) (ReplayFast.packedGroup 6 0x3368378f3d019905deb9c8096819b41942079072800f0184004971b27160bcc0d78007019a05dc57788c31dba3b7c9714177819a0a4c003963b27160684b8d82ef189200240bb8265201e3a344138eb882ef0334003971b05e60bbc6248009081a3b7476f92fe819b001c9c581af0ce258ecb8d82f305de3124004803f00c258dc066814f15de230c137832f06563b6cb6183df189605d432081d7087e16643be40cd800e312400486d0800f4e2c0d786712e360bcc177851500c213f499885990382070c0de958b019a0a4c19e826f1db65b0c0bb877f1bee52547698671019a5c6c9c5851526620704ac5806103860a4c19e826f035e06f42cc82ef2d860bcc76d84fd02ee1dfc6fb94951db258ec3a784cf03423124b1b829f2272001c74f41778d0a1a0432785d0819b4e2c28a93310382562c0de81c30b2606bc338963b2e360bcc1778c49007e033402488c3048209bc1958edb2d860f7c0bb8df7087210fca4783510ece40345cc8e371d312e6689c85b52d5105deaac8f4901de3982066d38b0a2a4cc40e0958b0ce258ec0d0971b05be312401f9637019a05dc74480b110061ffc429889517323c347b440cda716145499881c12b1606f40e1971b05de0b1c7508df7019a09bc7594e8990363dda066d38b0a2a4cc40de81c30ce25c6c1778c49007e0b1c7508df7048209bc74488190199312e0588c4b24493a66b8d82f30a2a3a6c74c9594800f224497e9677000e494492d942124bd3da641391bc9e770a8c9004177807e05dc7bd918c82ef00fc0bb80b11006214c7b48f589733459c2078fba881b002401f840d1732122c0c2842119163cea625c7fd0ffe593c625500f80c236bcac5804b115e4bfa806ce371d693eee8b1913922f110860d584209f070d4c9974177830605dc8ec4f7f8db6500a786c03f0c963dfc0bb959701623c349104f7fa3ce3c448da4f0f9e1e02c27bdd17d2e3e457a7bbc18922b53da692f971f23d53d6690a9247081e4a627a5d3f502ee474a76ecf07053e3b722d0c4eb2a36102c38985d10dc21684ac0839c9e930dc44af86809e7b212c89c4f0fac9e1ffa759ced313793a2677e89bc819b06bc0664e8782e605b40c883d8819b0184b1b81ab019a3a1ca4a8f051ed63ad47bb8f0f1d113a1e7818eb31d0e3dd47878f689db33c1414f8ed89e2314fc89c4f0f8c96565a786d30b081d18fe393872b0daa1b8431f4edb8dbe4eca6f6c6d90cad10369f0840c9b9f150c8c74c4ba5a24b3419f92669893130c0308af30012561c9c585150e9e58ec33881a11dd2312462584c5243e46548f085b52965312e96691a9288a47ca624cf3d098a37b246bc19906c210e21e7cc471aa635343038c4886071c642a286ed0ba10a26058971f079a200c3fe80c310a64bf40afc15f02c6003426e828e81833c3c1e7828906060a1c00486d1189639c4132804b0bea002401f814f15de007406080b10ffa1ffc44e8895094e52ac02e92ab11ae3dba060c14f02ea190406094829897002401f9297244a5ab489c4641831205fc8eb428985123eec78743478862047a144c289050e0c0c00492250da200fc89c889b100a02c40ba8899107a16d4004814f24ba01240ed95d5265e09041a88091003a0462144c28906060a1c2fa80091f62442483b824714b2076c88d4303860600241a3440d9896493414f9218860702bc1818293050e122c20694a71b9e00242a1848b0c82064479d803f191519062fa85cf2d4e19026e7c48b0526529c0048b99a2d60a7c8bd4a0180be5082206c3cf01b2122c05783030526002401f8fc72a52150c64588971fb21e1499e8191205e15842be85810b261d9c0eb8dcf06a21032320c5471761098e131825707390c0e1818051079e0a4c14385f501b219041328f1126ba22bc1b285cb0dc23c32320c009204d16be36b97608607002418185af053e0ad492645af80124892181c0af079e0a1c2fa85cf052600240cc848b0606053c7bf8f091d4216649b29225227216d44488b99179e22745e687c10bfe3dbc95a4303879e03640048302850f0a1c32085af0c82280476d8293050e02bc8ce8f4b2a52150c44b933d1e923d647bd922304ca012ca5385c9066e22bc24093d5253e0c1c995864d2d1250ba7bdc29f056a492a7acc6812a361d9c99885930b053d26143864114023b6c14980af007e46747a5854709fa54a444b933d0a863a84245826504de09746459223053e3d6472c91e7015206447a489810c9a144caab4f598d024ca49ff8f4923813d2e06c809d09fa54a42a18891112e40b499e850d0ac257e276dca010c820a1c04e90e71db654a42a18293030a224444b933d09fa453c2b095f90afa140c9994c8baa52225c99e87850a86209c074960703425c740824a8b80ce133c5454a018c82002496046419402322c13984fd09a617943a793070a4e025c2778ee30b7a170c0718155039628cc32094ca9dc713f433f8f010c85190697486409c9758c411c839c9bdf1d9c2c14c8b850e280472580d91916206c7e14c8b94020a1c72580d90526322c6f74e4ba1c6206c72585c522060a7c88a4e4ba1c6206c27e82932a361a049948c8b0a4a164c5518ee327fe097c7a58e4b1e93122c0c883391e9210e27a5cf4b053e58448764f4bac2243ba7a4c3d5060d3b8e27e85e513ed392e77182a3056a)))) (q (q (ReplayFast.packedGroup 6 0x1a8c1c1845b08c22fec5f6974f17fe0d9c20187af25352d66b90823b0e56133c270806709763c2427e84ff2c764e2c0039013035e15640d08e690db61ba4378839d25fe025c1de83b72e9e149c3be970105ae0f7c648843d20f642a494991d302fe51145ac8b63064e4602368c03f0da142b6856969c8da31b4405850ad8b6216d484250998a023b82848c04929b938c6350823b1c6142361f78a10833b06749b8508380d63bbc06a4eeb8c8e1acc77550818ef2580283ec2370b4a17ba839c2952bbd3a5e003828698371d9c8398cc7277e4d949a88c8118363a5c65c50738f664b1279fc0fb1e7d419630c95a69ecf0f0438687db14653a5e2d581ed0cc6005c340922486b30e9407f83589c2f151c0768f670152418c75993610096521c70b811302960e747c081df043e00bc38c8a6a9c2f151c07693612ac63a5c2a285311c2d418e36a920a970705fc7524b5597c22f743d48bc288072d542018b8316f20f945bd4b8387ee0fac5c1505fa0be418c69087af1b19418e3d687c51a69417e3e087bf0f4e349282cc05106c20882829c40318ef415c0bd9068984331dc607830d184131de188831b18ed16a632785a8a06b0e5cb1e5013a6aa119c068500f8ea20f42806c5430a8e2d6a6dfc1972ae114de28c8dbe826714dc09980f69f771c3c5194f7b89aa5c3a0b2c83110aa059221dc77d08753dbe036851909793da61a5834f035606340b54f6383b60f3402080e92b323c5a7a9c6dd0de20d241a7854502413d261a5834909160b1c21c4f3d913a3dba799c2c304ce171400b47ef848a1fba786c50126e53bc60cd96ee869b029c1a6834f09365d02774c14f1b7531e61e68c789dbf0d2c1a482c51dbd3b860c795709dbf122c21c4edd86960d3c0d5819102d53b663bc82d29d9f1e6c3ee4e0b9c160a641578ef09c170e341c58381071e382c14b8e109cc319f42e942c185823982096c1db008204b275cc2c31cc309947304e1d85ee146c70e4eb38dba1bc42a24b9d973a0fbc5c14ea782360ee40904d978546365a74fc0532e6d3a6e03685190936029cb7f97271d9d37e697e82a51bf252d274cc5591d1b1ba4aed4e318b4617b2717d5f106a9000677c934300023ccc4714e1787b205c24fbc2670b8a27da368c6d10ffd383614e8f8c9c1303a4a5c469991f21a6212ec29d079a0972703d3452a1a059a702c76b1ec536be15c866c98930ec412649f5830e1dc42c148cd8a2a4c3a445c853100652fa417c03d2e59204e409888a8fd7028c32581db1ea519c641888cc881f192cb91840e8a7f183430d95d4894727d40f68a06825f04bc2ae425d83b63a9a0fbc56502f20f340ed864b053a20bca58412d86a607da066c18306a6559c058400780c258dc003812d0092097413280cd0a7e3d84251453f9c5e2bdc47740cd825a0974ac581530296099402487eb019a001cb1b86712e361454b7682ef189217c480a84a30daa1b847158e170b9636ba12ec12d0a7e09722b6c2a12ba914fe02488c3032e515419580b2894704b403094692a02054cb5f440d8ada128a12ec12d00c209742618af284bb58dc003840d00c2421c06690d304ba14a2206c12d00921fac0038061263a14fc2d0812d0fd658dc0308049263a5c6c17785f1019a173c16f8007081a41f48418daf8bb216c43578d90881b191c99c948b1132423484988f90a0e1764357869a825b3814b768e052b1604b42068daf000e58dc7188e2f2e360bbc17992fe9c0b04b42068daf000e58dc7029086881b001c2619587081a19c48418ee9098a41f2206c4c3081a514a6d7ce051b5d36ce19f88909b5f01846d780cd000e381cac58db3029a39a4b8d938b0a2a58ec33882df05de56247018c491c16142c05085650c9638242d886af2c6a52dc44885d9094e010c82c4e099c5238ac97f4e07825a0334003908520a2420432380432c7619c483190832c6a16c49dc412d825a381602380612e325b4cb8d938b065606e40484dad858a0cda206d71906565c6a173c5430ac25922096c0cd000e0184b1b812d21a638c47178daf2e3619c416f82ef04ba4bfc173425dabee425a096c25d2e3619c416f812d05ce14fa12ec0cd000e5c6cb1d867105be103412e850b01421594ad7850b219a425489c864b2bc50b9e26180071b5a025c12082e72126131484642e7808a0a84173412d89865c6c1778515271658dc0968e052e425514b7f4e05800e168685984c5217914fe0668007217d1036863948b21210976838948b20c903360038061014e599c6d780cd081a2bbc4618e091c0e09bc12e85a0881b0334b33800727161454998874f03420704261958b20a2209cb1d9062819b0184b338007014e0794b8d938b0a2a542c99881bd019a0124461832b1d12272470f948e819b14543a784c327160684b1d9667000e58dc066905f104e41ca066c5150e9e130c9c59331038616640d7971b05de0b7cb1d950b00c236bcb3380072c6e103444880cd067a09bcac48e0b1c0a380a066c40d112e4cf414982c7019a14fc8459053212242640bc8f7c8b435c5c2d093ba9c0b192cb1a4e039c0a380c1ce4e0b9c1a382c1ce4e89893e138c27a86851dc21a0a730c04b115d312e261874e989301847128e272929168602484eb139209941378273065616825ccc5150e9d1b4644a84a88a7f14fc206d1392179) (q (ReplayFast.packedGroup 6 0xbc428f85990b2613945fc80971902053c0e381c102da4e2c69380db229a43dc3b58e369a4f151c58a9183030a2d6a5fccc8d05e2147c2cc859309fe08bc6488bf901b6349cb1d806115e6067c69486bf16c634ae7a58f769a534a6cbad91ec94a74e2c0308a529a4f45348a28e3b22612fee0c2900c97f308bc6488c8d007e0bc42cc859301e213f427384e117f658ec9c58061202606f40e182ff1bee5a245fc83b70872110c3ac83de97f708bc180942305fa504c7168ca117f605d40588d199982200c4758ce589ba1584a7492be97f711845fd843f087209b438b93cf283533060588801267a15f42bf876b165132860a781990399324664682f10b32164c272927f24ee15843b58e3710be472c8c1963b28465332646c0f109fa0a4c57b8c8d05665bda646d27b0532497257bc00703a20024453cc8d0181217e0c29341297d1a6e0c4882e86535cc4a5486af0bb2191c283869a85e3149c26984c301e213f427f832910be42cc85f90bd05e2158485d42f1800e411c02f8509013e387c70d82df2bae430417882f525fe423ca4594e520fe2024a529699291a59d242fc00701810ca629384d301e213f427f832924f249ec84e9273013a33c4448927714c6132e324923a8653149c26984c301e213f427f885f065258ec461938b0342132c01f88a7233e463c8ce915d05665b5467848a79036209c15991e8899741ac413905a86530b7c64882df0652132c0a781ff0096024403282fc8997132c159881b17e10ca626582b30652053c06d88a686530acc06d914722060914194485f8a4e023c11781ff05fa149c04781ff011a021c57b84d3098613f427f82df2c764e2c0d78ca11982217c7ae92c123d23e0401f817f1e1e489242fcca110bd33260cc82dc90bf090401f83291eae479c7c0817f1c990ca601f86bd0b62129c44c889b10be201419480b108da574a660c2df1923324485f4ca19942387c85f8f81194b0ab483f4ca185660aac7ae8f812449325e89d84c5228d324685e8f0b211d323ea15821c991b4aac26292c09903005400e809498370acca224bf781b648325f8c0db21c52d6685d90c320b642fc83f85610b2a1dac2a1910a962f404c17f48a7a0ee19b4871454fa4f6132e06d9148897716c4336443baade5aaa137c543233907fe22d846703a903c6267852701e22d64b90823b0e56133c270806709763c2427e84ff09ca16640ff8093009609bc0e4845b17e109beb9084cf09c2019c25d85990a9e139427f84fd1e121cac11d80f103fe024c025809716b2151c255807504de306c2e789090996229c58b8bf708762ca43088d648877151c21d4bf78a8e182c30b8b291a712c5e2a38c8117ee352433292c88997173c2a384cb162e32043d78d191a1e12846944c819ad636542508d52962f151c6ce8d730942356a265c4cb0f561f046cc8d6f0942355a265c4cb0f4e345c68684a11a4d132e6958d31162e344c2658d1c97ef151c3068b291acd229e91190d105724b4a21dcb291a75100e63f84bf26f909be03384cf0126012c078829307260e0c2338461087607320ffc9a7052605540e381cb0382339496d816d08d2118436d86e914661df421f836b08064a6c0fd826f097e07fc5cf44bf98fe3232137c29317c207fe057905283f707ec9be8c7f190107ee3d387af0f4234ca078d7210e56133c2708067097613f427184e901e22b3c025944d0126025457b814d097e116c23484610a4e16640e38909134e4b6c0fd81ff005e1b6c37481fd0efa110c2018bf72536229c1374a2b8dda4b6a078c0f109fe13f42678a2b191d2fc60e18bf0991f025c19582d6991b1eec6d44c7f8f821eac63f4c818f4e1e7c6974c7f8f6e369a515c0f12e4208ec39584cf09c2019c25d8f0909fa13fc0aa8a2b0a4e16640e58ce525b6118436d86e906da1df4ad04bfd8f3e1ea46914b298a86468a58ac543230503c626780f1162a0e4c1c1845b08ce1184515843b899e138403384bb1e1213f427f84e50126075400a859902e615640cf86db0dd20db421d4b1581e22d647848547099e138403384bb2e4212ac27e80751652025c29385990392306c2e7890917fa2c542a7c6a30a9d306e11d82730bc60c125fecbfd192e32842508cb697fb2ff464f8c95094232d25fec8a717fa5ac49624bfd8c2e4b1258acca51986326458a8cb9198e132e1d9870509952fde6618cc91972331c3058c1a97db0e3c37885589653133c51540f196b25c8411d872b099e138403384bb1e1212ac03a80f1165206845f68ce517e3019c04b81cd065e0ef4182932504f12fbe04b81cd065e0ef4ac74bed8a8e13f41c1845b08d211845fd836703a60734201859925b64a6c3c086db18fe28cc13788a71902331c64c83a70995229e3d387af191d09be6468cc10f4a330a078c4e501e2119c230816e81e3139407980f116b25c8411d872b099e0e7497f809704de0bf2265c61709961cdc453891496532d6478485472e42175c26784e100ce12ec27e8b2917da0c0499285cf17f64f145f88bef09422fda5fdc38308fe1184a0e4bedae4208ec39584cf00ce12ec0e8848b1bee2fec17a92ff278a0732594cb591e12151cb9084cf09c2019c25d84fd17da0744ba7878117f60bd49e28bf1165215e45fe4bfb84760c1c2f683932a852fb6b908f09099e08ec18082fd2846) (ReplayFast.packedGroup 6 0x21645de9076990f33145b283f5190d46a65eb85fd16992e565c48b910f522e525dec237177946960e59708a32f184c30589e6a0f727ac576860f15a941de83b92e71b2a41ec6c94bbf87720d2424d957714f12ef611e8a78967325944c08999132a1c049ec4b2d837e07148cb8459165a528c9c44b2d89da13cc2728d188b0f11641ec42ef85de161c5de858d1791161e2c48587177d0bbe5978b2d0b0a2ce2067c06b05de033a8cbc3b908b20dac36b83d8a32b036c86f519180d6033a8c6c4b30ab5462e34988dca2d31dc40c38543177140d65ae8b670ae62d6a68ece5506e108b61dc8349073a4b8c81a8231045a29e60888a7890b308c48b443d18ea221cca198d1d05c658aa175c44f061a0a0c17583d110ea21628c3d633098146063308a62a123053c848517f8ed64e728bec5b5048e29628bdc5432c9145e6b38889e8d1b1a342584e1d8c9a034c17b8e1d2d02035435592f10cfd45ce39f93510e1619fa8b8c515266145be8059189232649ba8b6c2051b3945a6116802ea2c71be430587328eb71d6c3c9515f8c925c4276fc5b91dbd456e01f81892abd0c161178304a2a7029c28d9334a26b567428082c90172004428a933110bf06f4068455d82f6217a0fcd2d701a201a42ae41f38dfa569cacf890c800b07e400281f2a2374d84a3e500d8936135232ec6ed0dce15aa01bc0370cb93ea67d4852499df01146774ec78dae40322d3c02d03c61bb437385a71d8d442e37686d90a89442603c93d8a20f180c2fb8c3ca19b587419d507b8c06318a807c49b201d41de83b907b18c217e4634507b8c26181c6c84e3d9c7a1cca83bc6190bfe182c62f50538a2a0344010962ca01f144427d500d8dce174a79ac62d283524ae348878a91fb1a543c5c78b0d8e23fc49546cd8d261b1c47e88df27ce176c36687329d874e242308f348b4b08dc2d281e29a334e241ec80ed0ad2346241fc56d107e3b0a7a5c6ab0d4a08ec2f74f47899a4c12338d4ff0ce23d1a787c2a129913ba627e8a2e9dbf0ae43684e6f8b7252ca734c5330a6205c2726c8df11f938f6b4986c69bdf1d343b9968f1245369e113831100fa094a6cec3b712bd15062a092d29b330d241db839c9aeb11a4a8f4d7388a24e6a23dc43308ef08140ee437388f60dcc23b4cd78f5e363a658c76f0ed64a5a655c40507e6335a653c6fd281e569a5ffc7ab0f5e31ba5fad3a123f52fce5f98ca717ea16346584bf399562fcc2c28bfe9957161c2c48caa99c70f941ff83f719c531fe0fd937d18fe34c26b7c2430492488a2d4d2410b5107ee3c381fa97fb1eac5fe4d6b8756584a000c4c5000104d612d8134890f0afc2434d3b847638f229bcdbd0a6d079e22381e691b30a5446c41e18b820782694c19b1dbd349e27f930486b31c241ac4d1d88a6403a68dc0491dd11a3e1d8868e9193142c4644d1981525612672c0a329b5332632595b502cd1a660b385d90d32228a660c75b09f5327eb4680e501a9324626280c0991b063cb354bf18a2213fc5f8478f8f1e1a92645c4cd0a4d2fee28d80d31e3e4eea2d4d239249a0a6493844d184da13422bfc4a7117e15fa0f0c1e10bce16a25fcc6472b7a4c625f8c4d30a452d663528e2d28d52bce9b09506955313bc33f4a2f8a261492472c6ed2db52306448889d1ce50efe6f79600839f073c0e983bf02ad10362d8864711ca224c454840d1e25217e0218c8a8cbf0054a7946238c46197c68e87bb1ae9197e3d087af1a35188e6b68d170f4a35ba2a7c2b32c8d0bc60e5809681e30bc428f85990b2603c427e84ff0a9e386c70f90b3217e430c85d876b0a0a1584311909d0d7e217c460865f029e2bcc0248097003a04641db948708b6119c0e6465f8a8e416c2a18aa9193e15ecaf3865f117a22549c648c189fe0bc42cc854f218613f485f8623213a1afc3b590bb02ea4e7446088eb29ea423a42fc4ff05e216642a790c309fa42fc311909d0d7e03c485990bb0a0a1dac28f859316b228bc42f81990b421e046aa4b59a176158485f90c30ed6151c82d85431552579c57bc649211d217e0e3809704da33245ac462389fe0bc42cc854f2186147c07884fd0c46074404c81c710bd188e0039047217e42cc70f8e1b05be168485e83290b621aec8608d4705ea188c2e7485f89fe153c17890bb0ac203c4859850509fa42fc28f859909ca0cac51780971902416c5ac81c102da026c83590a9211e05ecb78454f85e2147c07884fd09ca32342a7800700122bdc95d832b0ac2025c640814f038e07040b6967e8a9f3234178859309fa2fe42a78a2f10be4aec8cf856114a7150c0c29673297d217e5fc854f145e323401f82f10a3e16642c984fd09fe217c7378a5297df0d241db89bc945f0bc428f814f15e601247a98a2f012e007408d84670232418c1db948690bf2fbc93f927723061dac2b0885e97df2fc40c28d19297d28be178851f0b32053c5798049039a2fbc00e8a2e8a9f323401f82f10a3e16642c984fd02ea071c0de80b1012e4e2c4018801045e23ac99e854f19223394660857f033206343b58d2897f33234178859909fa2fe496492bb1c76158494b8bfb037a06640c8938b2cfd2fee27e82f10b324b2464692bb1c764a5c7ad8f5d0a3e2fec0a78af300920074032806302364fe41ce93612d76116c230843e97f72fec8cf4bf9991a))) (q (ReplayFast.packedGroup 6 0xee459c849714652ce603b839b021a07140918b2d077226540e581bf092e2f1459a8cbd2b6634745b28b5504962f942c48b3896ab2cd45c880cf04722d545b94cbd8692051c6198123038a0e6c2408cbb029e265403b8111196632f41008cbf06662efc669cbbd198b18ec26a4cbf85223d5a65ecc1316c932ee1338f5704c5304e47083331c3e3cc41518efc96ab030c141911496734afc3d68b548bb7237c2ed439b8772055c5d383b906d61b6c07b871b0e221b5461981c527e65ce409181470612274c1a48075011e022c042848107364bfc1008225167201dc0174ba7974e2cb40e28cb309ca06fc0b74ba7965a2e9c0878cba974f0ee41b5871b0e221b5c36d86d527e65ce40918c3309862cb41a481cb090206fc0e2849704c61e5c60992db05260bbc5d3861fa196206c8d34123965a0ee41a481750c3e048c65e973906d606fc36a871b0902098c6094cbd824605d45968cbb837e2812091c61f02ea2e0c091861f1a9230cc0a3848118ee0444086814f201a32dc79b8eb502fa389a65bc3b9066608b4b858336982728140b58e472e712e0ea8280b302225ce2470c1df0439190665b81891705048e4708175165a0ee4091871b06e217141b58c13037e2814a828cb70012190265bc399072a380c0c08e1298270ee447081230e360dac1b882030c3e352419b845b066608e40e5970914f123861dc834904ce0da436a848125b1048e30f83b906920a44609863b0e220774091954103be2382609cc130c3f05d430f8cb589fe32ca30fc3b92b662cb40a381cb090206fc24b861f0662352463b9541196a32ec0c083b920de32dc7014cbb828e384c8558333196f18ecb848bbc996b2cb40e58481037e187c63b814f031205fc7528fd10666033c06c90f298ef34ac7bb8c768c3f05d40b784ed0c3d32cea8293712e71321e1138c4907621becb674c69a05a03648a74c5f84960ccc3968f051ed6389c1518bf2988f2d6c5c383f3177130de59880c316e130ce0e5852698272b8c19b4c098b8a190a45ac3b10252163445a4bd597be2f8c3d38be6974f2d545d287b90f422f225d2cbe30f7e2f1a25bc4b704ad051e2fa805d028d2d065ea8ba7168225f43018bbd17492f56604899116962ef43048bd49813186c3008965177a2d221e7ccb3079e311c302861d18d1301e2f4864d0a2e092c3554b4d969a301c5a485ff1695301e30c9690969b2d345ee860317ad2f363428dcd2ab92bae93090c3054640d24f4c2ef252527864f086050c3a2d224f0cb410c0e2e9212bc53b0eca1bca125c72908be0cca0a3c1bf038a302412b89e9198a278419b8213077241dc100805b15d608f41258a79028e0daa125c9df0c322b420a3ccc507720d940ab8cc50db6302412b89e913c20cdc1098bcd2cf641dc575822503ca0c244e980750396463460983b10c32092c6b28d79180e35f44209393028d304e628857518b12f365e68619168d2bae3958c6a95bf0434b518a79093617ba4f2c085096a01cc9cf85f093c327a412b8cc5165a0ee4196845b15c641dc38d836b0e8e0434a8289e104720ccc4f286190c0e341465d8c5f17a927964f285ff1692304c62f8c3293cb2d2c61a8c5f1829278656f89e10bfe27944f38e5493c3278c4f08d1c95bf18643038ae115be34724f4c257190e2b8c83b871b0e8e27a2571c45b0e5608ec19949e9998a5414643845b065a095c2fa8b2d07720d2438d836b021a32d44f4823906662b8c65e8c170c0632fa571cae315d6180c5eb8c5f1a0d2bae5ee8c5f1a112b8e5a68c3707e202bc85449e995c62bac30189e913d63952575caeb15da3952571cae315ca395265ac72b0d9e4d4a659c3cf188e367c3048c6e990f095c0e28c87066d2ea65d48b4d0c122f5a643c257181233142fa83b90692080410982c300b62b545e7967b20ee36543958c87177a29e404284b50bde17c403986530a363912643cc09165a340c9f98d9b07ea4a5c35d8cdc84af30246628b2d065e0cc410682571a06334c65b8283038a54145e783f1015e422a12bccc504ae08341988c09165a0ee41a481cb0902071424b92ef1b3254146bd8c870bfe1efc6598bcb015e38d2643ccb51a022f3462fc0af07e2384a604ccc50bea2cb41dc83490b56317c198826504ae072c24081bf038a125c9778d991db61e5c46a872d0daa135464385f90c1635ec6048da10b123d42643c4c32a0a14dc28893310efe364c8d88c8708120fc468548d591aa46ac6a7860b1a9941ee2d5919720f5364e17780c10b62431a62fcd490b5633145968481037e07146c984e109c613940b791af18be0e6a7bbcf77030e06048274f7783063dda8d8c5b1252d46be66283b90402084483b872b066608f45de8d91005d0e6e1dc834906d6055c36a92ff03be0e6a8d6cb410c262ea262fd45f0bea04440a7821d03be0ccc396872b0982317c26a96089b2707140df84811a9216ac6628b2d077241dc39583330476077c11e83370422351c27584ed177a00bc0b78d9186d61b6c07b4cc5998a352627484f11a8f072c29249639326184c4b14cc587720da436a8cc518d712041994c5f98be17ec30a861118d5317e62f86050c12318a62fcc5f0c3a364a6a2cd451a8e364430b8d929a8f18143008d949a8b35246a285ff1a8d46ae30686111b3d33161dc9739021a04440ee8371234a) (q (ReplayFast.packedGroup 6 0x4442fa81fd26ee020c0478b5d00ee2b7a496c0bb27e624760e585f5090b053c7d443d18bea08345a693bd0b3a17b460393ca81770ee41e88717090a02ea42dc69506321e2a242c7d7146502ee148839506922bfc1e881cb27e60ee44af80bb038a288c148845d0496053c03b8781279a13f437387570eaa414c8078a2f0be60bbc10185c50d0645b431d43d193a62cb4125829108ba288c0e283b907a256cc0e5891d090a2e2c5988bd317622f3c5e08589119e1cc2242c91d03960714511829108ba092c59689d3125a12145ca892f1826216c5e2492d8df21c145db4485925a053c242492f92ce2f9a242c78d01760f441498a23052204ec1a88485125d259e5c48bc70e622f8a497d1ed2186468c074803b261252fa496c0bb0522048c242927f2056037c86142ef825e0bba48ec3b905220e541a4871115fe28ca1f9cb6d16ea15cc5b743d181760714511839b0496048c59683f307a224740e589d3188e24b42d58b350ae62e4c5b3828321121a042d4491d965a0e6c51180bb038a048c12583f307a224b4186891c8e631ea4398491d87e62cb451180bb038a048c125839b07a224b446ec31916c50f462d5926f11ba24bc5b38b6916ae2d4c5b2879f07a224744ee8b62925f1a049379471252d237693785ab11ba51c4340929691bb07740f283b90e220dac4e9896716ce2d6c5b4896916a61c041888b3b03fa29e4041827f0c5a2d845b186910456198c46e43f381760714511839b0496048c59683f324de24bc0ee8b2b041a2bac4bb8b52925f49bc4e983b9125e2cae5b8830d16bd24be1b8820d125e2baea3892970b8a42ac14c924a925f2d9c5ad8b6916ae2d4c5b28b3b0e021e7c1e8890b13450fce05d81c514460a441258b2d13a6311c0e58485166a55041f98573125e2baa4f0c63100b90fce5c88be307e62d924bbcb3b06262d8a496cb6b16ea0fcc5a948cf8df61c045f145978c32268a05dc5971d920ee44af80bb13c21e022cbca23052211741cd824b165a27840e281cb13a62cbc5c38b2b175e2ee45dd87a30b1225dc49688cf0b2d2cbe0e281cb165e55045e48be317ce2f1c5c487a9257d2f26aa0857317922dbc5e280c30f3e28248a64c138f6a1e8c5f24b2f966e15cc5974ba98d2a0c4c3c54b89978e2cdc2c48be6966b2e2459a8bc693c30d24148839515fd18764f08ba88c2b187430a95488c3b2f3c30e8b4697af013c05a478d85221174596878d09ca07140b74b83a52e428c14b90948f1b07145c147318e624fbc3c64ba3a35a2e8a5d3cbc51782184c5a24b83965a0a4422e816f09da351a5aec8d51a892d56280867e86cb0d942ba85771ad10d966af85791afd095e1b2810d02220d2453c96a309e613d4b64825694470a4422e839b02462cb451181752e725cf40ba8c7702d605bc00e84ed2a7a2d540c48185232a49ba5aad05b030e42a2511c29102ea11741cd8123165a28144f4c14f2ca227a45aa8a2302fe037c7e84a239f220374511904496ab06240c08f8901ba288c82049e9a4de06240c09066916b35fc6028d8f1ac6362c6bb861311692636627857918b91906836929285230ee419986d506d62cb40df81c5140a072c125829119750e6e1258b2d0772116c19981cb037e071439686d506d628145aa8291aca2190211ece231bd6037c790423185fa55fc17f422d85465c7a101cc692189051e22d82390665048e5ae820309c613a40e28123028e0ee414881bf090208f41988231045a2e0c39686d513d2099c1b4423d986607141018b5d05220ee404284972a8212040df839b09c613a40918147047a2634ad98cbe931b06fc65e824b06661cb44c6423d86920dc41b486d5066655dc11e8cc485230e6c6198ba7174a080c27384e309d213841dc8d1d14f22f5c1b48cd30402077c125833708b62b8c60986a50e5a0a4418384c118bf001c26a4bd7838a32d41cd83650daa080c27484e3174e2e9408884812c9a32da5d2c3b9021a36425aec2030a3e30ca59ac3f316b924be3d48be690b71e7c5e44203892e080a176c0710a2e545a101c123038a080c0ee896b05da30cc497885d10b602f40df83b906d21b6c65984c3028e072c96d82ef050e432a497c3b904060da436b888d88be1e5a42ecbd50f661e7c5f0485b85da30cc1dc820306d21b544b581dd038a32cc09184c3028e31ac0df80cf0396216c42e8bc30f6a2f7a42ec7b31749216e143904c85db06fc1dc820306d21b544b581dd06e20e6c0e2812306122cb44ca899317222cd45ee8bcf17c6304c2288b730186216c42e8225177a0bb43498bd690bb080c1dc83690daa31aa42dc993132a216c42e88df125e081c4468bd717ca2ef41254c13821a0444196845b196d2ce64fc812e931b0bbc4c649e98496317c4f4498d85223daa101cb3903ca0e6c0868111038a048c0a3830913a60ee403b8c13040656cc106898d005e072c0df8481197f0cdc03b810d022208e465b824b19771cb45aac2ef1ea126364b2898116aa1bec5718ebf04522632609c07716720e6c08881c519662e9c0918c33028e2cb44e98349197e32ec669848111c20ccc6098ead1e62568c77e4cd384ce023c0fe900d14f132eea2f8481197532fe03b872f03ca0434088830906620cb41008cbf16aa00bc0428c6b197b043408889f919a52d564b68965190e260259cc39b06ca) (ReplayFast.packedGroup 6 0xf4623f805a872b1b8c2a4425980960962148c17b20cd092e6528bf48107072c293805b0772020c388848f146505be0f59222810b55bc90840838106016c21284270852072c0a34083810a016c2128427077205bcba18083016505be02d848b072a05bc047808b17ea11fc245842511c20ccc7938e0f054e3bb20b7c05b09160ee40ab836117e9021602d8425084e10a41dc8309039602140ab8111021a0d840a3831f061a0c6c05d8277278e08bc5168858828f40d40a383d3195d051e2bc85771935021602d847f037e072c1848425084e104c21483e1011e022c042814711c208c412583f3061a0c6c1488be908a230720a3c05b084a5d0c0a7808f08fe06fc0e58485084e104c21483b906da1b5436d8147063602ee0b7844f0aee02ea0b7cc5518ba15d45a74147829e0214045808f0612130c1e8903501ee05bc96d946b17e6187c0a383d30f6a1e8c6634291861a0c6c6158c1f17d22cf46148c23183a309c382879f0cd20a421f9d03507e63082242c48f00b5113e4c68b4487a340d454f83d107e715dc1e9c57519450f466108a032c610e6e2a78bf484b30964470439580b610a4212868086cb0694b0a42ef8732370a148c15b1bdd095e7c790a1048e41e2128c17f02f6418211cd75120b5082e27184f50d0d051e4c688b50af2326c18d8123815e4272044c06b01a1020e088815680b70ee4596812300b6072c0df81c5010602240a3973904b2055a0a3c9d3045e04440868a0513d201dc42c8981133215cc4c3408980b6020c1dc895f27e6082c0868077234a2162041c3b90246016c596808301124fcc088810d072206fc0e28a0509321f340e58391073227a411c84f92e1258c2044c0830772048c02d81c5037e2cb44e980890e220774ba6836b140a27a40ef8391073208e427c82568113072c0418b2d0112051c128857519fd09462bc8082828f02240418579028d08de22883d2828f0d0c04483b90246016c1c884990f3a06fc0e58225028e362c62e8ac7180a2b1438f86fb0762114411b8111021a2ef46c186071346242c46d886b025235dc1288b3906d1094636d871b0ab635fc25585dc846f0ec41dc973906d6079438d8d7f0c2626e4489884704a207f603a8156828f020c2ba808981060ee4091805b072212643ce8225165a274c0a38d7119fa31541d881fd07e2328cad98d690c2626e4489884711fe35b4192824d0d92079432c80892e7107f693783251ad9051e1dc812300b60e440e589d3010612643ce81bf165a051c6278d61180633ec228815b07ea1d34491926f10ee0c6c9f38c9b137256cc1b241478aee020a044d65105b9020e1dc812300b60e4424c879d038a2cb44e980830112051c3b381fd176e2d0c37b89a3122623fc5da832524de1b2462386632b662ec20fec3b90246016c1c881c50396051c3b38089010612643ce8b2d119e15cc3b383b9178a2f0c5a28597064a244c93788ff166a56cc5e086630d91051e04480830772048c02d8391038a06fc0e58499165a274c0a38bdf0f9a2ed45ee8b8f16662f0c5f086fb0b121cc20a3c08901060ee4091805b072207140df81cb09320e6459689d3052208dc1cd895f27e61f340ef8111021a07f44fc82ef07a229e40a38b6d16d62dbc5b9839516ed0f464ba8981133a261c1ca8994873708944e9899916ea2ee44cb8be3169e08e411a88cf14f20c94b9c81e51d7d08de1dc812300b60e440e28499165a274c571823716e90a461dc8391038a06fc24c89d305be46441488237166e2d3c0618311224908de11b81c5037e072c1c8839927e61f3403b8bbd177e25d44c0899d130e265417783958df61cc2148c3b9072206fc16f84990f3a07140e5822507320d24148895f0f9a4e3c353957705de0e5418c9284872b1a543498bda85232f8c5a78bd907620c44366408981060ee4091805b072212643ce81c5037e072c1128399165a274c38881dd2e9a1f5c1b581e503be02240fe8257028e01acba789e107e60a445c98be7169e2f7c3a8844f17510a463538291176a15cc5e1429186320a445e98c370d2a44b2148c6630dfe0c648c58b8d17b61d3422788fc83fb0e4400d84f9271d022602e862b2e9d020e2fa805d0112016c0e281cb13a624b40fe93f3029e020a0fecba7125e258c5a780bb8ae62d0a044c3b900b6071438d836b029e01dc041c5f500ba2d045a6900d1779016e05d85f500ba02ec2fa878d038a2e94511839b0496048c1dc805b090a138427484e309ce020c68e891d0d560ee42f693850db229e41b540838772274c596824b05220e54511878d174a071405d84b50246016c24284e909c6139427380830bea11741cd8089123a27945d140898772288c0e280bb07360f42041c5f50692130c30a861d0e3634749de859d096d016e2fa83b904f24ddc0448083011e08340fe896700b618444ca8993005d016e4c5805b005d259e4bd897d005d258e3098bd10ae62ec2497cbb70ae62f8a48ec91d23522f3a48ec91d168e17e45a4491d8c0e184c5e543d18e360f441b84485817617d448e84852e71247651181c501762d342fa83b9123a0dac36c85ef02ae012c3ba491d923a02ea242c1cb090924b64b1805a896b02ec2fa878d038a2e94511839b0496048c1dc871712be4fcc08883d1125e2d34b3d892d09c213a427386ab0bda17c425a96a2925f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44c40a780491e623cbc0488067251a537401f91d301b649bca46833d25260cec0bf8293034a0b7c05893012d3102ce0a780491e623cbc0db90a91b7e065c059850129b2025c0488293252e0e1c1c284c3003a526c08c921506a216e499788b583b6491a0dbc8c32262053c0248f311e5e22d478494d901224a341c38385003a008406d926f1922124427e81b706763ce40c6932b1a324d8488595631cd21bca45ac0491e623cbc94a885989a603ca41fc74d046d1e3611782768c3b13f42e1861d0d091e0e29a97028e8313f499444bd85c23c2a038c0710bd212f2398c5d905c6103a268c04b09a11bbe2b094fb0ed61654af288e88dcb134c69346cd9076228429f97308d4f157c8bd46998a2613f48b8932705ee54c470e461f807e05fc2b196488c3b1ddc3794615858627da308c09f275117762ee832506422e6a2eecb4b064e2cfa2d9c34108964c5427445898f9257fa2a7c3c10e8113c62338f7289d31c0c1fd8354880711b43ef84032535136e388897e87af05a41eb44238e220eec1b643bf9196219a178c42328c509863ad93f70d0904462619304818f144406340f381e60194031947a81e7024c04a826125fd01ce0888f5b1e3601cc69496ed2ca20b24ab6818f1cfa3b447978efb05e23aaa039ce1b01e6136c78d854f09fa13a405580010dde0e341c78349069e130c29184eb09e214440398ea31e663a7a079c4e91362136c78d854f09fa1b74378854b0702000401f80ab050e5bac2fa889711361d147d4933d100a164c2cc80f301620a4c1df85f5071a0e2c1839121067207245da8bb70bfe2eca079cf1b0dde1bac36e81751e921dfc63b80f309ee373433f82c30ba1136e78d854f09fa13a401f9171264e164c26189b109b659240ba818503123d2473a454f82223d6a274c1111eb613a42c480110dba1bc41a48545023a153c28a917103820342274c4fd09d24c9c2a7c0010a9e37922cbc4c7050d13a62c4805109d2004428e885f098613f40008f1b0dde1bac36e838d07020a1c2fa874504fa174483b91210c9a4ca433f82c712361dfa274c4fd000213a478d458989fa000478d8f531d6636ec0e384e98a4e45c47d484c30bea0a1a258c4c709610cce051864b0a0e22ca178c34b06920a741a98c7885830b24a8d415d8d6a1a62088cf1b02221bbc36e86592dda174cb2886f10a9613fcb7696511a52196437586dd071626c43c1815d0b32125c48d952482bb5ba46b485b91da1044678d80091c35021e15281db0b72192499c8cef265e22641f7915e80030b04345833322421bbc36e81110ba200042748b5d1ea90006178824107160b04345838d1e36001c183833322425c8408884c3010e023400085890b66057477b8a011d890576174815d0bb2165c70a829f1d9916ce1438e248b2f17647888ecc8b1337fc7218e3f1cbe156e14f881880030b04345833322425c84178808d010e0e2c1c68f1b000e0c1c08880a52cce5c644e482930ab600041748e5680033bdc78380011e05156e37786dd0ba210ec51242f185821a2c19991210dde1b7408885d11e36001c1c082f109861d1483b8e5f24463c0c14382e91c4a522cb338f7085e33c6c1c582c10d160e34003830706760bc4293433382223c6c160868b071a0e2c37284d304e6156c293874f0a224cac199947482233c6c160868b000e0e341c586e51ce2099408884d328ea0c1c293833386761f6c199455b8dba3c6c26982732e8e149c2cc833285833c6c7af82c10222134c2c442c18b2e3d7c160851317da2a2c375838b0b66130c693974f0f2e156a160cf1b058238822d9cf1b0de21b742a28d1b136217742d995291cd5177600388911e82395c04f8e1b1df6599ca8c8f5a8b670114252459797da2a2c37786dd071a165c26184d30bde04442e88f5f1e36001c36e85130b664cc432684fd0cfe1a0c2cc88f68b67030478d45979e363d7c2c4d30501e216222adc6dd07023c6cba78a330dde0e34291874f09ce03c42e9855b0d5617bc5ae8f7482233c6c75c82650221162698284e70a26149c37786eb07161aa435587970fa60cec5f682732cde506a160ceff0582599cb8c96511a4e3b547b68293058a3a0426185b903b63e0c949455b84e6239a2a7c0d91cad136e2af85630ac23abc1a5834f09b51526317852289f307ec2018d3689d31b74b4d44b78a265b9a25ac5b5182112160e180d087e716cc41f43338dba0e04519415d944e28a44e44147910a0dca088c04b2029043623581370f2e1ba42ad40bb82ba5382041c6a90f2901de205933080b7020c02d8425084e0ee403b82cb016604449d7407780b6122c1f980830e36109421483b906925be40ab8111021a0d8403b80bb04ee0e6419988588177016c2138425039610a41f996f9091612140a380bb06360ee40ab8361241a0a7c91d448580b610a421381cb09160fccb7c83b902ae0d8484e907f1f2a090c05d444f9f1e06147de43f3829e151c02d814f0106122c2129743089e0fcc2d5813b06a2460c84e81850225113e02d8427029e020c0e58e59085202ea1f9c05b084a072c21384290636051a1e9c71b0ba10f4626985ce85d71d4417543958f422f92199d6c9093e138c5e685d28227010c9c685431fc1020e04181132df10966863902f01be4a0a089c05b084a020c765825902261c741e883950665) (ReplayFast.packedGroup 6 0x344c1b4836d07c203e40cc8bad028233e420e8d5d0f6e0dcc443882315c615e469f414188f632644cd8ced076e0da41b68199175a02bc07c83e105e2356c3168d4b0df2344c1d68b3b088e11c4443888527ce208c419818b02b630040e08b1b0e6e05042fa85f900ea3544119827c933718b46a58d1305e2356c23d8c9916760fdc6c08863110a2202316cd1305e2356c1d6847b19322cec3168881110e4f9c4cd8ced0dfa2bac39a499b85e2356c689847b193218b459d8881110e21944cd88851066208c9f383b706e2396407c8199175a02bc0c58ae31a7e15e46ae841d19f2056c60081c116362bac4c44ae39a260eb47658b1b039a24d42978d409337079410686c519d9220657583728c5b0ffc4408d5c85e311ec59d8d1305e218b464c8ae31aba0ffc1e28669133634fc7dd93830f3a17d41b98d571112277647f86c8933732645718d5d0cd216ac1ff8d570d021eec94b8373110e221443288c513ba266c6768cf90af2106c5d64ae3878a1f5499142f18bc2350a0b4c3e507fa33e45d6816908c60bc2440c3e107ee33b41068d9c8c5b23d46a5447b9676344c6ab8b411ab6149c1e2847b0f3a1eec9918d5c88f711ec6ae888106e6221c432862d00ba33b459889dd8e060e84b0b8b3e91030f141f083fb15c633b2316c6331a96198c37f862d1aa217d446f8881040e4b7466781e5045e0cac4ee837307c20fec0ee8cec93bb198c444888511fe2314361868b1dde33e41f489dc88f711ec78087d519da2c6c93f93b51cc60e94195862d1a962cdc6678d51110e237c1034b419aae2cec68983ad0f82149c5a08b39166e33b444386fd27ce458c3998d4b0bea17fc10487130cfa52ec6a84b419a26355c3e083ad0e5e35743ef86f724fe0cac667844916662b7c4438d4b10ca4f9c10487330bea17fc6a8859d046617b49de85172b92173438c871b1a7e33b41fd8b40966f2ccc59b8ac49683262459fc92f16362cf60e38bac9677344c1938d56967310cc8b64b37888e11d41f083e307d233b48b68d5c966b107c1eb4b33862a112423c4b31a70634fa597c2052e192cb61de833109312cae224847295d71f046ab437b86ea0dec23c93e913712b8e388820506d12b7e1d6847927d2458a56bc611158b33e43568cce953f1a4c1038e4d0d8d29e60118013023108e611c8963830a258a4a1d57d01ad04061d2836281fb040407e8942944f1bf4a064a239e464f740a149f7876a109424c49e98292016a4f2c6a504761aaa4f0cd0d1aaa0fa467a49a3858a5c624c6d07d0bde127c017498b8c9a1a924c3c0452ba925feb8d822f15ad24060228870873716541b2424b84960e6c84a89012109092e1cd824a89e308bc278497d9b0a361c3db8d1e92f723c4747497789da14924b4c5cb20ed259e6c68d8f0f6e34924b1c17f22b924be0808356925b19d433d84fa868f0d1c08d492386a2001248ec4e3003202da47bc2cd20b1201e26288068f1f0e9c65345c789ea127c24e84eb0b8e189c3c786f291d31c542a248e78f422a02335c897267a226447581870ee2160426e866a919f15843b5957291871c5c1b548b581d2158c2a195291122225c97e8785267a595a2bfc6850d061d9c2d5857e90e316d4aea48078c920a6cae546cd8df25b32353c10f2e711846113830f049916462b0850b2bcd0ca632684fd22e50b9e2a1857d117222f443788950c8a54449c640b38ac2184201bc037215202cc207403781664a5cb7692150b7259448c484ff271a2264448883d05ce5b4c792900b0526491c0518649006e4a542f2928d14c64a4a173d29302ea59448c480b3252e5bb490a85b9271a225c99e917f25365d3c24b818f098606de2ae91d2816713f405990a9014a5944b3382c9231256748058f25006a00640ba81b72532144c983864d145e130c27d85930d4d06de05990a905923c94b7692152ca2599c949850b05ce44c404f8329116a06da194c64b248d0b9e0599135215106de8059189006a44c402b818f23a6158c07494e2832f179430a40b3816644c434c9299248e192c8b88593000e14540db809d09fa1664949929b0a161e242b088a910e2231c429859103424b5c06a84d50c2a0b7c90a829f1eb102ce0db84c3007e13f405e80d92016133c946819701664a648c48a2f0b264a4c0c282e6836f06dc9839298836f13f499381972d824a320cbd131036e485402f9421252a0a1c2638197201506deb7690a90652402c0db8197081f002494b4329adda036485441b7a52a39c4946924705d213141949297058613f4287868b248e0ba406c900b03a206dc6da9295242a4a3401e829f2a9e176442786cd081d06de05e8e710096099419e8337251a116c0598307070a08d4aa9419784e6599c85480bd0bea0a1c2618097036e4a646198196836f599c85480bd0bea39ec1434197832e1a2cb3390a9017a17d414384c3061201d44038293036e214c40194bf22dd201e139833c836f0a4c1618f58832f0ba492340b38166017c05e8197011e201c94a81b719220994983921528424a620cbc197252a201e13981b6832f06dc024819703424a4ca6e81a523a506de06d926e832f017c28480bd1922099427e9215252650849e48561253222443268513145e201c45685932d32164416f87870d5502ce4619131032e02cc22e846701b60cec93741979186)) (q (ReplayFast.packedGroup 6 0xf942b0809d030a0b9a200cfc11f3e5cc47e443fda1c2059c87443f9a16a4324b98904887ef088c9c643e78fae153a1f2cfc501b2439a1ebc28722510efe06d946c84ff0144025804f00e609fc6e08dd5077e372a10bc6c1042d0f0e28984fa877f0a64336430b872217bc71642178cfa083c1248c15042e17140f28713078610bc61f830b077e309423495fe87870f846178b4b078630fc20b854f186a31bc362886110e60f5c48f8c7287af1d443d4823718b6070c5f543c3982a11b41858439184a1184aff83bf98e61cfc5ff427f80ea0c243788381071a4dbc13f88af00a2037c7128e0104920efc70587790a9a38cc2a186c118a50efe70086f10a9a150c60643b98e5a1d5c3c14347823e0d1c0ee43af886e541a1bec5d10586172a1bdc50729590dde1e184f085230614148436f88aa216a1b6c0ff02010dae733892e86af1bdc9f8873506fa4f7a18bd31704a90bc6b0688aa857b14c42a2420d87620e9c618418b824a112c4354169874a03ec3818407120905161aa83bf25b905063dd832308e5045e0938376821f356c68983ad022e05046768145021e35745758d572b4e245c3fb832711a22cac562410f828a0504676810f022e356c68983ad0f6e569c48b87f7031633e420f83d702d1062e3db95a7122e1fdc1d6844708e905166ad82bd0c32355a0a0c10f022e344c6ad8431028a355c0a08402828b043c21881171ab6344c1d68d5708061f0459c8ec9189a2c6c1918145110e4f9c39c41459ad611cc60084472cd233e2087c1171ab6344c1d681451aba1bdc3db810f19da355c201841919f2111c0c596030e65062e2fa86190c1617fc6268d4b1aa20edc106871b0466167413c82c70b99043e6ad81451aba2eb408b810f1aae344c0c58c010896204415e41e78db64d8a0c5c7b70dee0ebc1d6890d10c60d5c07d81c1163505165d68117021e356c68983ad1aae1f040a0814519da329cad380fb122e2c6c3fb81c102d3584c6004145967210cc6268323028700dc93741418c1605043898d4a828317d430c860b0bfe31346a58d51041219f4a5d4117821e344c6ad8117175a050c6ae83e719f21ab466783f919da2ce4626830f08921d641f08aeb0282355c56f8d4a822f356c689810f028635741f08aeb022e3b2467683e319f21ab43ac8ccf089205046a58d57062e2b7a0a0c67d2901045e6ad8d1307c2043c0a18d5d15d62c6c0a08cf9088e0f8c6768717167231340de8c01024a051407c8117294234fa0a2c36f03ca084c6a583210c260dec4d641418286357457586ad199e05146768b39028231320a2c3af08920eb448b87f708f20c5c6ab414387c20eb43db840107f60fa45d68ced19f2071c58d8141189a0edc5978205022e0da469f86d71312582c48a8c010fea050a0a0c3e1075a05046a5871b04260dbc08b8d3f1312245448b87f50fee0514667836b1802050e092814282830f841d689b91216245c41a87f702820e141c18145199e0dac6009389089604940ac8479034e0c2405e82fc828326e448b87f7122a1fd41d68141199e0516224830f08f105061f083ad06d6118460083d9024a1b5c0f3410f9ab6344c1d6818b19da05044898847028a0ee40b48c9905e20f84ad98d4b06da357420083e9175a33e4087874724361a9c36b8c4d03ca184c308958d199d0db61dc83e12b66352c1d68ec91672257c5d68c4d03ca0f9c3098ad685e305a464c818b19da05146a182f11d9210cc5d689d30aea34fa178c1691932356c0c58ced1a26350c3e18d5d0fc24a6c2188577175905a60a28d5b031633b40a089170fee344c6a187c305e20ffc1fe8d5d1d922eb20a2c145189a350c6898b1b1ab6050448b87f7122a1fd43e183ad064205a21b5c6ad166a35742008bac82d311e41be93c2828b350c6898b1b1ab6062c6768141122e1fdc48a87f50f860edc0a28205193205a4178c31d06e505a61d683e107fe05a46ae8c010e2e04940f3c14306d505160c58ced076e350c6898b1b1ab6050448b87f7122a1fd43e183ad028a0f841b4895f0e3a35742b98d3e828b11d41b992f308920c240a28ccf00ea1e320a0cd131a861f0c0a08c4d1306355a0c5cd5b1a86344c3e1818b03ce0af60a08c4c828f0d5c431814683cf356c8328d568317356c6898d4303161f0c48b87f716760dca0c5c7c3075a0fdc1fd83e31932357467c86ad199e0ebc48b87f71665050659d8d1308f632641788d5b075a05046a187c303ce33b40c58bad03ae0ff41b9888727ce5af469f8ecb041a352c37c873483cf1f0c1d686fd07ee0dcc44393e70e69062e1788d5b1a2605046a187c308f632640c58ec9021e35743f08e5907fe352c94d86690836079c67c418b85e2356c68981411a861f0c1d6847b19322cec0ea87e502d20dcc94d8887086a4f9c4a78d5c82d30ffc0b48d5c82830bc46ad847b19322cec689862d1a9605040e381bd163630040c583e107ee0f941ff8ced19f235741db871706d60634a0f418b824a112c1d68471110e21944118d8119da0edc0a194311aba10d4461414381f2050a0a0c1410c5a344c1788d5b08f6326459d8bad07fa02bc44083fd03ca352c4448857057a19946ab414185e2356c23d8c991676344c4cd8ced02821c7438b8d3f1aba1edc1ff8373110e4f9c4c48b1b0af22cf20a0c99b19da0edc1788d5b1676) (q (ReplayFast.packedGroup 6 0x127c9e84adf893a126c2ab4ad78aee080a562c49f03d207ac5278ad90e36174a547c8db14d71ac4483470f8e1e151252ac49f0e1a174a517c49f0b96174c31983788a9704642a54a2395da2bd43cf8af093a726fc4aa8aed1556292409283a701fe288a4cdc7a915d9262627184eb287911ee01680190e2611ea366c0790d99260e27a84eb12ef116c70c494f94ca1ecc534492f8cc6281a482c4e3003202d2461c20309c6006405a81c90f0222ba2b7c4e30032008424d81cb012215ba45acad10cd22bc2221d07b088522be45788b515921e7c56348b58f521ed458048af95f22bf43d18ac2890b0084275848491571d94a08488988b608c21bac7a715a909565248a4b0f4e2942127c25506ea093a251c4a303d207ac52248818aee18c454a407f80fe2a6242dc8e91555215e3ac8ff2906b28741938a2c906718d4291482fae12080c00c802b0396072408c8c77132226743d389949023279c3d3893d13d51e361c2936a8f07127c24d8acd2836277a305cae50c162b323a3c4f5093e13ac24d830a8c0f082413c451d8a3a181c57647398bee17f44f347378e521d4c53544e9874213a239ac70d0ba11c7657287a715d1181e30389e68d8b28b451887b314691a9e27a84e30d0a0cb42bbc57715e22bb43db8a808cdf19bc5618ac70f662afa33dc99913221ecc4ca466f8cde2bc43df8af88cdf1ee43da8aec8c5b285c50587a7141d17362e687af0f822bf2308c7a7146d17562ea87af0f762c022eacaf50f4a2bc22e6ca8d0f4e2a1203fc07f12b515de2bb8a890f662a122bbc7c10f762be22bac5750f661eec4ca81c9150915d64cc8af903921f045444573879a057a2a7c43709ea138c01680190c5e189c64794368a63138c27585228a3b17fc30189ea89e308cc2f9447b8e2e087a23cc2d5016d11d651d83ef14a9110e56889df0c322b52215c4e3003202dc21580b4886b0cac354431787620c5a218c293154510760ed864b19c9082e5448a4f07c629a2101d709040640ac218820b003200ac21a81bd0382046c20e90c3030a468a21ac02109d6034499b914c8863082c10180192ca259ac646842f038e06f40e4929b093617545948a8f086a252c4da8a7109aa01e42258aab13b60c9c4ac8635155a2b7c552420b841610c486144359f960efc7ed442f833659aa1dfc179085d082e29e8019093a00ac2a385450e321c5438e84352ac6126c10185d5004213ac10597090382072c0688443077e49fc16380c08417080c94d8189041510d610181750332082e94d802d0032126c01f85d5094a226c402882f01620a4c15d82a30442082c9034203ae12080c27180190042430c05a9651191a071c0e491a323da024c261855c886359442a3442f808622d21d7c01900425d121b8c7130b95080e21784e3004213ac101934901a1080e27184eb0a4a10bc10180190042071c04980910986134c21880c104ca0b1c7444203807e10bc0ba8019004213acb8481c7037a024c04880d10986134c101878106e210c41328e89052602c43ff889516525baa1b8c78100320084048802b086209946ce8e89023e4d841d742038032008404880930986080c21884f509c60064010802b292e0304132867f06e20c0c08f420389ea138c21880c10cfe1a142d58293040510c693f80db229910be21880ab09e6138c275802b2e12148c269842f04a2151c21a81c102da10e60c29160886b126c24f8019004202444ac941b16522aac5568aa70bfe4b12217c019093a00ac217443180321274015841d085f053cb94441d8a8e2ca44c04401a68e0a1a108c201042200ba1fecb9d07c60fec5c943f9830620ba1ebc64d0cdd0ee627e82c30d0909fe2e290bc84df0474b12811884072ca43684031840600c433d85112885080e2e282030096135210bc0d921bd083e2cc917082cf1454a2140318406130c028804f006217143b38167041e4174868854308364312107c20f02ce080c2618051009600c42e287671f8a40e42a1841b2059083e0b3820300a2006401880130b8a19d433d867d0b56083c26184a7112e037c06c933d07ae14541379556841f014410785c5030a4fec04d80df2309059e10184c300a2012c018867b0ece16ac13f83b9042e129c4488897113a4cf42928a2f0a2a14441fc8167030a03641fe416781b24e7489e816722a10fe62008185273a3eb480c90310787017c739421784fe19ec4bb83b90406130c02780190062004c33a867b0ece16ac27d83c3201e145410b84a71122225c44e933d273a0fe210bc051009e416c1dc82030986012c107804f006219f43b38543030e106c7cb9293042e3a8484f441b8ac21654b7243b9809e430c04e827f0406130c028804b006219ec33e87670b56129c4488897113a4cf41dc8fcb206606142a1856128de57e21dcc4c301b2149451785150a22455c66f914284ff16ac389867d0cf619d42e2820304fe0ee43958051009e0064009851d09f658b4b818567047219ec00c80130406147433e867509f6157c2c984c3006215fa1dcc2030096006400980110b8a19d433d851d09f60ee426084d48407149c2cc820f0406004c2e085c50cea19ec983970f201e17ac8b983ce8807144c1f2c9e5277a1a92101c5270b260144025804f0b8a19ec33e87670b56080c82e90c50ac2150cb71938c8407148c28185150406) (ReplayFast.packedGroup 6 0x189c57c8ad90d9a05a60e5895a828b040403f8a890ade5c2209fc49f09363cd2093c1ed15b9049625189df13a207bc4e6411795ea27bc5748add14a2198c1d181ed0289043611382291451040603f82030202043453b87b91501043603f8101021a2b7c53981250e1e29c40e389490e02080caa08a3b074a045c41088630ede5092092c10100fe04343878a710af225e2080c10d03160f04b84870f0392049c0928d3d02010496387818b156615e44ce410188fe0f840e4802b0e1e072c27981c302da0f04393802115be04e41ce822527d60494aa08100824b55044d78947147225d40928168820304044b88579147d04061a1821701fa15e44a589b5153a0e94092810108a204fa10bc3431302258449b898508a20e94092836d027f1c9498a4127839200ac00c81cb0236138c05a84f3038605b42428727004231dc26d899d12e2260449b845f2e9a2b7c97680ff061204e44ba80732a5a0fbc7df821720ad0436101836315ae043433782030f66072c4aa410d8406043456b830900e60d8c3d9812706fe04fc09289be86ff00ac010813b090212441128a230e520e7456f8138827f0d8c1d9810d15ae122c10187b30e3e049c3378a23137e072458d92ed0cf629840ad83430e9a0fd42288e9c824f070c337410d840615dc101810d0cde080c0e4867a821b080c1b187b5031613cc0158175024e104c09f88af1482101c086816d06fd04fe22c817509e600ac0e1816d081e072c0ba80190056104c08c81c3090a138c05a8925142e257452880af01f640fc4e58a1712ba102405783b3024a04fa209c459076a104c24c413f92ba138c00c8175016a00ac08c8a5101f6040482a886901ba1fd409f41a782ea00ac279816d08b2138c00c80b508820f7c3af8a17139628dc06181a688831164207c4152711049e10183630f66049c53041a7815e0c348214127805605d42798171081e0fd41a183630e3e062c1018021024e22bc0e181cb13962574228815b107e0ecc092887910ea1fb441b8225034e030c4448a36824f080c1b187b308be27dc220866e821b0e9c24d81bf021a253455a8127144d11061fa84e3003205d405a849d0056126c0e181cb090a046427484410a5626ac49c83a701f6040443487f5126a155c4db452b82b6030c820818521ad13a60ba8019005604640109413012229244df895513ce03ec0ad80791f6d11060ba8019005604644d489411432056c07d904f21ae036c8ac440f87ea0d0c10183630f6a1c7c0c58021081e280c50b81c30396117c4d2893f08a2056c41f83b3024a21dc43c886d106e08940d38231018627ca207c02b02ea13cc0b884e3003202d410183630f66062c01080af09d2103c22f852b0cde28b422081c30f1a08c2207c4e3003205d405a80af09d200844578a370386072c2429413139625744f78091081d14ae1da834909c600640ba80b5015e13a43378a23145a070c0e584850e52504c4df895513ce5364207c15b063601e47e74363831601fc27a84e3150a2bf422f8363076a103c4fb8499141e24742138995015e2bb43428667063e428a274c30d05064222207c07f150a080c256807f150a122c0c58afd04062654482866f0386121458d89c325da29940ad83f521e641a4061840f0d4e1b12256c1c90cdd0d8e525807f150a062c57e820306c619ba1bfc45f27d50d8e0e181c90396270c4ca8957080e0e9407d836310c221cc41f892514c9062e10187870316288c191c7a70f422be20c5c203005a00640c583230e1e12b4aa084e9149e1c249b48f670bea2b64250837f153113a610183230e1e12b438087a1031600b400c93691ece17d45958a9506ff2564315821f06fd12b655887a115550dfe3c384eb09ea1a94101837f15b22bc452789ed15ce07b4348922686ff1c843d0874b14922b444f38ae106820e8c0f6859b06fe5b2455b852b0ff2218446983550eda16ea1bfca490a7a0064015811f12aa03fc8b3432386461e843d18abe86472bc43d68ac6831701fc473820280ff080c03f87870ba901fe594818b1602127c24e849b06fe398c38693c113da4e945738af107520c8c1148a690e46180c56f8ac10686111c55d895b024e21ac420825300fe18c41d7437f8316080c56c8af10e1e2ac438284a115320ebc4ac85f50c5627b4aa08ae707520c8c1148a4f0b3607b412695eb151e21020c5c18b16521c3c1bf82030f76127c24d85d515562b445958adf25d61c0454a8ab715c22564392852b0e72166c4f3954114920d040f684e910c2219c3fc88cb0ed216ea1bfc2030f7611b424f849d0936398c38693c11582175455589e712aa2b8456f93a50e020ea43918229156e298429581270686111c1f4886b06fe218445b94250aaa29242568881277d062e594820303161c3c2ea82030f7613d4275849b2d1a297c2d993c10d51297e27583af0c56297a2d9cb2b15290c3e54d8add09422aca0c5cb2904061eec24f849d0baa28b44df870f15be11245558ab70e4a04a42d98ad11cc61c344f38ac1274a0ea4113830f12aa29841a183e903164eb22d9c2030f76128454a895913ce55041d48227149207b42d9470f893a1c3a598c41f08c92cbe235879696572b442508aaa875f0ebc8064b29840611b42bb40fd81fa28fc07d894a91cf239c5444b1b89e600ac492817095d71c5424e854495c7)))) (q (q (ReplayFast.packedGroup 6 0x20c2fa83b306ae13d4271867f068e006405b849b093e506c12083ad04be11dc34483c5061200ac19c822f04fa001c06090ad15b210d40ee8e4908450d1e2fa849b093e506c12083ad04be11dc344830906620d1a23bc08f20190d1e00c802b068e108c23b843515b111de2fb85b10b6a254c5538a4701fe45aa21ac1010f3a25445528a7b148a0eae38081478756051a1abc49b093e051404185f5283613d4271801909d62b841ab8aed076619fc56885fb0b6216d454a900d04ca001c90f80c10bb242148958435016d0ece27a84e3093e07ac386820909250d5e57881010f3a126c24f8145010617d4a0d8ae109ea138c30285f9152a2b44806807504ca023c2e785d112aa1a1438d83b3066229241ab8a80828f0fec07f81468893173c2e883b30d0a1c6c1988a4714fa0d5e1fd8356875b17d430086170c1a2b940f5878284bf17d454985ff0bee2a5c0f58a90810713ac0a2808308ee199c19583310c52097c13384f509c619fc184854902021e7429186370c5e1f7c37f86a92a3a11243318a7b144a2b5456683ad0d2638f2224c1010f3a2a045168aed14c211241d683e92bd111de0a2862904e2097c27a84e3010619fc01084eb08ee17cc1979355061201cc271849d004213ac015849b2e12148c26182871c5612040e181cb0aae20922f9c4e309d6148c0a286290c6e15dca05820288ef0514314825f09ea138c0418309003213ac05b8331065611dc2a4caf115b22a2451a807f0f3a152454f8ae68a9301fc3ce849f093604fc2f98af90d161be41d68e3c88ef11dc2a486a888ef051400c84e3016e0b14198832b09ea020c33f929708ee04043ce862904be0c2424f849b0be61b145408a7d153e29ea362c49b093e0514314825f0be6006427180b7058a0cc419584f5010619fc94b847702021e7405a830907d21b143ef8b3114c2296c54f8a5c8d8b138c275890e88ef040450e83fb07d2286450d84770d8918a60a28083043a18a2333c667142624bc5054667916a199c3328ad88c53126c24f941b09ea138c33f84eb00fe04045788a8915b22b9c198832f142628d435486650d264b42041c14509ea138c24f84eb09361c8c3ce807f0202062c5448b0106620cbc22f86850106506c2e586a90dae1e52041c4f509d6099c3148ec701051c8e101814511ea1c8c39a833128151cd647a84f509c6126c34285cf15c607941328ea3201a2a6454b89fd147a10145084723828a138c27588328e231a2c36146ff893e1bd437f86f70ba62b52363c7db2e110ec61d886c68e131a4c57446cd87f60fa451c46c784a64f5c34746c588ca1f7a298c9d107f6275a0a2c14507e3040410ec5992e1107ae24f8734828b27b41f88ad9043a07ac0a292230c1e2bc20a2c1eb07e22b640a28af913da07b402e8a4e83d708741f88ad913da13d42718019004213ac3628a13016e1a1c0f5853109862bc419e8665210a030406881c32e111b1610e83f115b2051457c872713da13d4279849f093a1b140f68a4f06921c440ee95410de610643b287cf2e111b162fa821d07e22b640a28af913da0c24298862b15ce08a43628a4f03ba550424684190f3a2a243668a688d8b0c241d186131082210c42288db1162221c3838309093e12743158af115ce081c96e8907146a1ac4348832d04062c04544873b274a234453446138bea0934127822900fa2b9c3158a98843b051457c802d07e2006410f8711077627b40f2821d25f60afc3098a330f3a17d4393849f093a1bcc3a4830915e21b14544833b0e121b1c58047098f3a127c24d92eb08ca2b9c53482290d9b111c4d646c7893e126c226878b12561a2c9748ae68d8b1e74184832d0fa228d458086a788aa23f2309c14515f200b41f8801900ba087a1f8c14515f213d4271849f0e1a0fc41be84938d0a172a1f8c4e3028a2be40b7c4eb0c62148a0a2c9ed06120ec40b781450f3a0fc451a822715e20cec19b8619091a124cad98a4f20ca244c42388ff04a6369c03a8a99201a189c57386930d8d0fc60a2872f07e20cb43f3859902890fc64768144846f1f4cb84414582de27b43978309093e127424d820300fe062c0398a8916021ca40a2832d25d619bc57886a714262b9c30c82290c26312442088730d8a0de438d81c90de64e944cc874914d20fc411b81c3138d1b1676393788c270794562416f82de184c0a2c07f028a062c5448b0108be1e62309d4c102df27b456c86130e5e0c2424f849b02de1e744dc891311fe1b14112822915ce17cc975868b15e21f7c361832d0cca284a362cad913da1cbc309816f0f3a26e4489884707620c2424f849b1892094c0f5807500fa284c54c832d0fbe4bac662416f95b227b424f802d0032126c03f818b15122c0419692eb0c76284c10e816e819b0104066440f8302103a2eac1872ca916ee3868a2e8b67001c4bf4579858e5d5a2b7c00720150ffe1ff8caa897f1ebc25f42f9807e129a095c12b174904d617c813487cf1c2c1f345558a6a5b72038c51700e113a622f939082031d9c08044db81463322251c51722ed11460a8960e88834bf4a954413814641ca066c2b50199103e9a58df8881300ecb52401f80d6007a1bfcaaf28e90d8e1518db683eb0ab40fa4343855252f210bceb9285d0516080807f15120c2427584e30a465c244f684f5146a1aa411381450c56) (q (ReplayFast.packedGroup 6 0x3f7c1e88094824b04fc04184f509c600b400c867f043e049416a83ed010604fc092808505ba18ec321819b0a9d0fb6041813f024a138c00c80b507d904960168019043e13d4271867f02490fb60168019043e13d4271943685bb0b741d4c3f106f304fc4f6832515e10c8e1928319139d0c164b2832513210b760419279060a0b7404283f115f10c161f88af085bb04fc30c83f113d9094e1f692ed129d082e29889ec83d714744f18ae10c322b920b7c7df16620c141054117840612b403f4085827e021408b870d0032008404a80910c624d5a08bc4e3010a13ac29186312019021604283e1027e020c27a84e3005a006433f821f022e05bc16e81258cce0494908416f810604fc0168019043e13d4271867f010a0f8423c4141828207b45248663149d05064f6866313cd045e09f808507c2020c21a974d08a9021609f808309ea138c27580850d0a0de42dd86672e12148c0929211086a1f6c080841f075d021609f808309ea138c275816f0a4607ac33f811713da2bc45278ad9083e0c940f68084822f13d4271816f09d6148c0f5867f2e12164c393813f0106127c24e849b02021f3c3ed84351e3649bc22483230de61bd439d900d00ea114c2f581170282277c4f187390cc64a1a0a0c14114fa28ec883825282831d2c080879d075211340a08883110a50cc46296190ee61a443318acc88a713d400c8027004213ac015849b13ca26343524323810613d427984e300320c8c3b241eb8c6207aa224c1010f3a279c5248af515020e8c381874b089a11cc443888510ca23141aa877303da196452a8ad0886b10d44f38321150110d6192832713ad094e21a8703074604045668abd04521f3c3ed8253022e29ec422844d110e050221ac1ed0cc6484220fc13f13da2bc45278ad9064a0e8c38381ed1c5e184a0b7c13f005a006410f870d09c60084275816f0a4640349ab809082df04fc0168019043e138c0b743b3a836081a1b7ca0b080a2922191c41f016a0b5a182c6cd08e909e61df91e8827f0fc409f418b83162bb4103c18b15c217e4568418b8c1617dc2ff8ad4827f04fc27a84eb15e2062cb448305064e2a2422d82792e122b7c3e982070dd64de213cc13f09d613d40c5822f09c61a9413c8522860b020c78d84eb09ea062cb44813f045e138cb84852304f238b456f821d040d09e624f849b0891081e1178021005601fc1de81cb038620920c5c4eb0042020c09f849f09364ba45738af103161a445808469060a0344b8485992d19062e09f849f09364ba45738af10106138c275818b07662be42ff854903162bc409f822f0106138c275831f064e284c5448209077a20cc13c418b95e204fc117808303160c9cb708a88831704fc24f849b25d22b9c5788ad90bee13d4271867f045e020c93a928b2512199c2dc8eef242629a413682052012293c2638a990c6e2be40c593971601062e19184530ea259f4ad3413f89ea13ac09f86ab09e205143ce8207076617cc27a84e3040e0ecc33f84eb027e1aac278808308aa0c540c58af515d228dc2ab8adc831704fc27584f50d5613c410383b308aa0c54271867f028a1e74041874b06de10d45708ad104561a5c0c5859b251624a42d885da886b020c27584f5027e1aac27882070766138c33f8455062a0dbc3a581450f3a126c34a92752516198c35385f5098a11dc291938300ba023c21a436f945a28a4512869106dd11563638144840f04fc0a284eb09ea1aac278808309c61f7c3ee84550cfe17ec1038af515d228dc56e83190aaf1a4c1b742078f3a155c3a5820715c22b3418c869506df198c945420784561a5c0c5892911be081c576962915a1081e0c5892911be081c56a85ff06dd17ee0a2879d0be72bc451a8ae715b20c642fb8a9e88ab13ac27a813f0d5613c4041845515e228d457385f315f1115609f87dd010611522c6c0c3225911563ce8455146e155e27984e300321274015849b091e07240e18557016a25b40b689a914421634320445589d613d435584f100424d542fd8ae115da2bd4115874b0d2e11540c58df51252072c0e18955190626fa2fdc4f1063217ec34985f3225a030c0e189c28bf70c645748695225a030c0e189ba8be70c6427184eb0d2617fc2a4c83325110ece31983b2827f04fc22f81a689e3127c24d84f0846708cc224c62f0bdd0c5641a831506322a0209fc3f1027e069e10e807e827f08dc275802126aa020c27a81a715f204fc3548798834f080c51a8af106321e1c397866f0392070c2ba8b1b138e069c0618a6902b643c21d6c22f2dc10d5e279802b02e606ec0b843478e061bdc525427d80ea135212fc4e30032071405a418b8d2e58aa0a3cb1726a901fe03f810115110516080818b1601020e0a2824109ea138c24f849b010617d4a0d835704fa0d1c03a8265075a097c047814715ce182c57289530f6611220a3c5f5061213d4271849f0bfe17dc57c895715aa04042e785d10f3a1a1437a87190e360cc45568a4b028e2a121a3c5f509260d1c2ff900d152d124e27184eb15f509f61ab849b093e051404185f52836138c27583b304fa099457d84778bea0d1c2fb900d15210d1e8068a9284fb13d42718145010617d41d9867f06ae126c24f941b0482006401084eb075a0d1c05b866704fa0cbc9aa86a90182434c84a90ad20960ba4512427d828a) (ReplayFast.packedGroup 6 0x5c243ec82030f4e043419280730246049c2fa87d9123e3c8c486886306b2072c4ae41278fb2080c24f81e512d6050409387130ba61cdc33e825503d218b20a0c1e5093e292c0f681e915aa283c3898e6082470434192807f2e121f64039820307ce048c0f2896b02821c4c0938a4b03da2b52093c1e512d61f6410187a7123e049c12a414183ca127c39b85d104aa07b41ba8adc824701fc0868241064a5c243ec807307ce045c10181230281045e24f849d03d6110c39581170e264ec20a0c07f0fb2124c1f380730406138c911847b0e6e2bf422981170e3a1a4494488ef219e12141434123864a090430c86fb244611ec39b81170e3a08a475f4117893e126c22985ea821b04343ce81170246138c0a09413090a59920a0c07f130613ac27a95ff0d55048e3ce807f09d213c40918141075a0494105853d0f3a048c0a0872f09e201fc27484e30032051405a80b70856230c0e281bb167219f49b9820713a60c6458a414589d6008416f93550e5e01fc274879d028a18b42168b39165a11641ab882e828b0c3489690a52486083406180af050626bc0dd897482831cbc278807f09d2138c00c802109d60cc419780b70c5a4d5410681250416122c0a081a704ca07cc1418a610f4e29b2092c6111459048e03f84e300320084275812506620cbc05b935502460514106c75908b2105c1ec4145865e13c4274848b028a28b45188a3714524ed43488267034e05020a2c4f109d20514105c20b0e122bd2105c6950d2e2b82091ca0f276a18dc3198122828b05040a281a704ce0f9c532828303e73ff488e80d9212d069e5659087053a425a0a2c27304ca0f9c5658a650506425a0a0d137215e03646ed8265159504961d6807f024a10b420b83e109e213a409f8aed15ca2bf45188a65141e1a4411582ea827f24f403f412589e201fc27483bd004213acac7849926aa117449e8aed15ca2bf451889c30d220c642c64123940e12844fe411780fe045c4f7845f021a1e74aff4117821a204403f410d80fe080c080c7d92e11021693d85b92419020e2da85b9250d01fe0d383a900fe020c042842b084e1094b84810d0fa604044cc81231425043610e8144810b01fc1da8083043a29340a2407f827e020c27a802109d601fc21a8379041602141f0840707de0c1408b832506220dbc530810d1459045e09f807f06f2082c0428407060a0fbc20283e1086a020c27a802109d6279c4e689d50646043622c810c810b04fc03f820b06f204043ce82dd0bea021408b95a7121a218c21a8083093e1e3c50880f903ca049421581f3064a097c49d836d13b6083494b814129f2277a106c4f509c6127433f85c30a9907ce09f807f086a020c16e85f506f2021408b8125085604043ce820b14220794ad3890d10c6127c00c849d0042279c12181ed15a2097c04889551bba377c1b68aab0e32174c37986590e9207ca092c1010f3a082c50881e5024a08344f3831b05a6282a106c1010f3a28440f2831f064a0b4c4e6420b93a20c945244125891e040208bc9eb064a2bb2086c465166a034411889e5060101fe03f81e5024a0b742fa8085027e04344f689e713a227ac1a387b3074e1ccc489891511fe1fd408b820b07c2101c1f7896513aa071449d849f0d9219642e98ec70e32582c4ed94411341082e09f89ed0202020c247926e822f0b742fa813f010a04344f589e713da1ecc4e883a7068e1ccc48b87f704160dcc4eb410d810a043457c81012816021408682dd024a124c54b862715ca2bb404184f509d6045c57e86a50d2249f20b4c1cb12ad045e042810d15f208dc080410d810a0b740928493021a5c242cc8202821b17d43ce85770cde04045278a990dfa189c5738229039644244ad407f824a0b742fa8085027e01fc4f68af1149e2be42498a990c4e2b9c1148c491086212443189172b4e15dc33781cb0aea3cfc4ad407f824a0b742fa8085027e04041a3879d00fe27445258117062d01fe080879d00fe0b742fa8085027e04344f389eb2b4e2774489410d82021e74042834700fe049416e85f5027e126c249810d2b4e244c42388ff189208941148169152a1c441bf41698bea189c3648ae0821b0e8c080879d0bea2bb454b862715ca08a412688431092218c48183550d860f841f7869114ca119457e407f821a087403f41178bea27445248a4f149601f43478a3d1226189c4238a470452312203fc085027e080c080807f0cde27b403c8168821b04fc04282dd0bea043408b83f113da293c57c820d049e1bf4717410d892604942d5808305ba04fc00c8021021a49bc12984d30129094e09f808309c600b400c8fdf04325cfc14983ec822f045c1298347080e274418b8a4a84a727b45278af90dfa0c5a08bc17507c21e743b6814516362bc41298a4e821b02140868203022e19ea086c65905ba17d4042813f003200843ce83d107620434048841f049e212448b83fb149e569c57c43fb868e0c5c525899507f60714542441f841607144b2410d8cb204321f6cf8f02df00fcaaf410d827e00b400c821907c2021404184e305b202d4086816e8763276454c8a97068e0c5a086c0831bb23fbc0928f1b05ba008427585c70c4e4024086830103760342086c2dd0bea021409f8083004213ac9aa8fa505d2273c5168a35146204341d843d1824a04fc04180190042))) (q (ReplayFast.packedGroup 6 0xddc19c424d83de250a056c2bf015909261b081992d0908fe2b195aa846f0054b62423381d205e40844231858e597208bc2f7022e54e2115c86f113a1a32114c1891ef9089e2b78fa6844b0efc670855c84432244a94421d855a0aa494b4219ac0a571a108c3cb020104960c08124841b0aa41a9876f082105a602f816884170bd419b833b08fa0b6a103c1c50ad5006600c82108407006449641f3803253f20f7c0191c9507b600c915283d7006472a41dd803227220e2c0192c59069e00c96308317006427d402f803200ba0bbd487047d05c644f889305f105a6174864b06f5059614b82e30c96213202dc05b29b1056e14e94c882975c340bb4141a272594c44886031e7902ee02280ba827f150c2be412d8ac60034672412990724d2c14741258c96158c1e681650665045e3958fec821b0a74096410b88be1f34aff405b8296016a083c543174104060c68a0481ff10cc4af40bb8c92076c99c88991122214c43780bb0fd1000e0858003020d03f61e793532cf502be00c946b19821e5a040d67b277a0f3a03fcd6f25020924123920e805b150c8cf402b83ba06642114027870a0edc1bf4021ab764db47424019815e03fc540807f005a020407f8aed020217d410e8203015e006401380210056126c3d58af50e6e0e041c68073131a0c2421a80fd0c0e062a080c5f5093e126c36e87130766045a07fc081005a17d410e8203015e01fc24f849b0d8217340398737022e1c4ca0d818a810300b42fa821d09c613ac1d78522805b020410e9709015e01fc07f802d147629ec080870f1e0229c44a484a114de256421a810d13ad04060578081005a28ec1a080ff14f6040410e82032e1201fc27a84eb0b9a2a143a992f10e3e0e9c0e289b314e212845378adf14e604a479193f70f2e242c22284690e8e38b44358a1d0c5e089c4eb402d81fe0404040821d04065c2403f87c1064e01cc09292f10e6e071437a870b155a292c56a89c309420d041d0844b152e2b7c55c8725025204fc0a08ae502d228c4234802d02b607bc50786ad065629941f1836b24de10dc4ca402d845e00b400c822106560084118415b80fe01cc39b870b15aa128427580212e124bc4068920d050e056a0b4c22b0d264d9a0adcad500fe1d4c10e84e3003211a41958795016e283c99486652109050624f849b046504fe080821d04061f0403f9709010203fc09292f1064e01cc39b870b13862b5452584eb00420344057849f093611ec4f581ed244618ec9758a310676030c87e4125864e087410187af2e1202bc03f85cd15ba29443878f0115660c3c4ae8959021a27ba07fc101010208741019709015e01fc27a849f0032127401084eb0056126c389812500e61cdc2e687270e1e3c049e08e630de6047c35280910eb204fc3d78a51156625744f78a6d01fe069c03c83e303ca07a47de8fbf1d8e0b1c50b413f803200ac08f8a8d147629c44a48a7d13ae03fc34880791f91049603f8713015e127c21a8327063e27ec1048e60820302bc540807f2e120874101810115da1eac57a92f1137e112c3a9808114920e847918917124a1e5c3fb8a6108d20f8c18a847082030204524821d2e1202bc03f870f1e022aac4aa810115a22cac54a8959086a279c086c1ed034d040603f97091e02255410e870f15561c2c3938081149202bc24f849d1cc610d44f38073034e1bcc0f281250cfa3b1a040c21d04065c24057807f06921c5c39b810115022bd43d5808115d9040603f871706921cdc10e82032e1202bc04085cc81fb0c741938a0a815f03f40578989005613cc22c817109c6006405a810d00fe5c240e5801900562bac4c0811b18ed02be07e845d08b2008427590130202138c00c8989016a043403f849d085210b405740fd80fe050421684170852138c00c8989016a043407e9708815f23a401584f302e200644c089b50242295c4ff852b02b602bc50f906728260c6c4ed40fd805613cc0b880190396070c09f8119130226d452b89ff01fa50520a0c10109c600644c480b5021a01fc279802b2e121f6424c81c3076a05040b6813f18ee26020a0c019005651fa09fc7150032127401581cb0a95040603f81010282080c0b4813f03d61eb43d38ac283d7266c55f416982820c24039807f02d21c5439b820315922bd43df893d15f905a60a0830900e6080c086807f15422aac3d687bf15662ab438587368283138c00c8989016a043403f802b02d20714559898116360504090848b18ed05a610181690f4e122c2718019131202d4086807f09e600ac0e28aad13023c0442b811b02e231da0e2caeb00fd05a6086807f093a216a0a2c0db2005049e06f80d92249048e06e909c821b5c240e4853d00fe05042718019016a048c29e810d003200ac09084f3038605b463b8990821b01fc091810d085a04940e58241005a006410c853d0056048427180b500420244093897127b624da093c241005a006410c80fd1f72414403c80af127d049652481e91415048e03f893d024617d4086832500fe5c240398127024a05145258169034f01e41ac95f1049d051603f97090a7a05069f98019005607240e5811a824b01fc0869709064a1f6403981230bea049c101853d0df61e9c0a081450e2e4fcc4b583b50e6e321c75f8125044a08a422d871d03921cacb9541458fb2247c528414180fe) (q (ReplayFast.packedGroup 6 0x952316c51313150bbe1c282ee8c5313f4b5c461d89fa580230cc4fd260514ee27e949881eb159c07a41ed89fa07b205dc0a101751126224965a841b061c10641658a0e059220ec1c50ef9040e2cc8102846f06b407941d1807a191c15c85b9046d04be174841c8133378c78c950909a607440718fdd04e60264640854709da13bc2938435155e072c0e08ee3025e532c0b6867d0a76039476188aa8c2f1664ba796fd2661171e07885c68c271f946ba87e68c2350b4a6e43f9853e222caa74183a77e299c08e400383060a1c1fc956b0005183606d8fbc8c17036c7ef46079f86181606e9182888b141c22240cda30649bc066923a8c03483406e8fe28bff3f0c0668ff48bf707ec1f3929a8bf328ac97040218d6600822f9c511099a4c3a2f5cf95098e42ca2edc4c91f29174eb76956d26620b240e48571867a15c419c44a189fe36d2127d50f0e9e0b04164840b0e263bc4ba7877e821b078c0174103892e23b480f824e819b16d4086400386a600fc00181030942003406645cda4de1dbc93f454f856e150c0c3854e827b0f3409e45c7a5c60cea2e1d167010e45d22bed0ad0b9e057e147857c82b71f6419e413da5fa4d2c0af813c821b056c541810c825b0a5c09645bd8ac211b22ddd14b05c64452228c0d1002211421eac3d5020116de0cc815106ba14bc08e45a7856a38322cdc6492b62205a2c6c2f32c45135e1e682a509ad04a6123829d025115f62a38d388ae7192c2b942918522244211dd3a70a3201b46de80a705fe0e1411d84c1134e07ba2bbcd971fe915d60d59535298e0c6a2b9c2e91d1d0d5e27783568aaf1d842ab4571a6fe501212ec5630c96028ca6a825c834717640d143d587aa50b22abc7630315153e3b885b92b76153c44c84dd1d51153e11195ba8a9b56c43fe97528a97012c7c08090846f15c4add412b825608da2a4c18f23cd046eab182bd02350bb617689a713f111ae3c4846a87e709141f945318eee1a12295d6df271910260c2876b297e102440084dd0da511ee0a7847b003a540a1d2c5b1075904162b180e929fe3c5c2c08105021235cc1d28877104658ba24dc045093514761808b6c893f123c24f44fb8322074a27cc5b102dd127e0a7849e825b192c171812d18f513d62b191be89e7158c2b091dc89e303a463d44eb807a0aac05844e98826423a173c29305cd117e22f8ece89c71314a9484dbaa1a5cc225fc80d2d3112b6ad88890893f06640eb403b807638e224ec6af1c9d126e2dc8ebb2b75008632380208927175445f952888bf1f9c22f87dc890b01b428c8ad3287256444fc44838a2e0f3a0fcd59303f10a0e6b7828288fb150c335952888f7053c124447985de4eea202c40519ae348a23bc2a30ae511d63ad87930eba062a145c1db053e3bd4145446b85c611aa236c0a30d72142c32582e308d911ce35c864b05c6509c4bd446dab863a3a235c64b08d62362002c35307f24bd4002446b91f61a72232c50f03b6192c174829d19c9117615a8e3a87d7417c1f5845d0f861ec46d2445d87d6417c69887a91a5911666868d530f56355a1a1cbdd06862e6a22acd531aae1e7c6aa441189c22aa21eec3dd0821114e2768b58810317d404040fd8bea03f2013c3bb004d111614a8444889b141c26d444b814216da00bd351002d10163dd840484ab171412a42ef871a0bba224c5bd0c39009601285a6888b1adc3984443899245f2177c39705dd10e6397885c886b071c04b442b8db21b9c3bf4429846e5a12211c3970ab20bb217ec97705f9005e9df9365002d105e3dc841684a309442114427835605b2211c43920e9107e6c48d870f4a347a1fed1ed077e468a1fac3fd2d2e33641fa8cea882f1efc3e28d32882311944a29388880f25f42038d8b0f82348a203c7bb0f721ecc69044058f421ee469243fd97562e141f78b7c87d30ff45bc8b8107d22dea1ffc46b015d0fee01f8db887ef259c5fe8d8b0f4a348217ec9e505fa1aaa1f8c46b08ce1aaa1f6d3e5131d0fae82f93811b0a1eac68f43e787ce32241ff8ce907d633ca0fdc1fb09f231fc25f87b31a690cd617a833487cf11b46718c88866b572422f833487a30a544c3431f8b6a0c7a09fc5b5027d0f3e232894507b10c8e0c083cd06450f2e0c38372876711acaff4129808a076c43883cd02510ec60c38f7c863f0c7c9c6413fa71a22fc09f43af855e38ea1d6c54307ed0ea60c28374874f061c1ba43a3856a0d621b7c3cd06dd0e8617a8791090643321bcc05106c206640a49682851305f414443758b2a15841b9428985460a221b9c543008659221b7c29703025c54b57887a85070a0c7cc436d831205fc879436baa1e097c3cb83e482bf030c0af43598b6a05ba1abc4e109da57bc33f4355850e3e1a1a3c0a31ec50d0e3d58be086830efc93743318096053c79c818d29ba06b470b432f830a38220bbc273263e0264a448aaf029a055497f86cf02ed0cae0c3846f0ede4e7443f820c86473df443f9714863f4cb41a1431d8b56548a014c5c5059a09240149058863706ac08043178f764e7218ac19b2ad90c46a87865d0ad61b6c2e84283850609147c5430f8ea61f2c3bf430d848e4842182d56929fd0bae38a81c50efd0b762a184c5044654a2147c54320b50a0e6b7825684bf0e449de8e2c84ab0b34994425382fe3f4a127c1d303ae) (ReplayFast.packedGroup 6 0x42ec27380f10b261afc2b088cf0d56334445c878701864c320a0c5130612053427f96ed2e321b944d18d270a4a173c14984c30b26151c0a18141233e46748c7916702a645d20a0c43b0282010c2538897267a150c4fa414d86120004289905b0a8e42fc1478177029a42f486185b10d761dac2958d651ada191431f4141a44a4b042a192ab24ba076c0a08d64818b09bc81381a904de0314162860d00e236bc30540718b5601c4ab742c5801206a2137c0c5035209bc17a80c5035209bcb0f82c50623036c8c142c5aade36bc5fb426fac3e133c00485270b264894960919f030a04fc2b092ba835303140d49027018a06a47e1826f018a06a47f185470b72150c2a7900b058a400c187c49b1fe90b167f185f3058a173c7fa82a1193909be0628f950353128485f84a120b6587c2678547008655bc2e790bd20fe15f4147938d1aca226430d883d0ada423a062c1a9018a09bc0a243038d7e102217ec5610b620e94336938d0cc202cc448426f818a06a413782f581b649ea137c0db2c3e460c93c85b12dee19b2062c1a904de409c7ca804f2cd6323416581751fa64bdc8058293018a3fd2137c26f096e42fa137d61f096e427485e905b051e16c402184a9113223ac9a6908e835306a4738826f0bc6099c266863d0b56409c7fa8fc3054e19b2137ce710352409c8128ff51f860a9c25d41a99ce25bb47ca416b83b656b20abc14f0bf104e610d864081d702940c58ee900de19fc075810a80df3bc428994092ca2029427e864d038a3dfc9f183cf040e1d04646818f21320b2400a806f02d6055c1f8826e821713f43268513014a062ca0484531de23ba4983936f2ca25a2430e867f059255542ce86270ba2543c1b583110db61b742c384830942108c646818f28e600540b583f1038206a41e4839c81d713f4326859922e61894229406f82160bf2011c2c7066e0cd43a0401b8a2613f40e2864d2d120c24163948900e63dfc9e6942d040e063408e4013a60e1664184839300e61354037950f06060c449f1853b0c3a008c00d801306fa047a037d3070c9a144cb4485c90b820b0c314830f067a19bc35292df01d601bc09c421389fa193410987410cfe0cb408583d684274c1c1c984d50396166410982f52a1e223219cc715057909bea1d83d68427144c27e80510b9209bc1b082130c3a4f8c9b0954d03890bae16688d681ff166428984fd0c9a4c141c984d5067207341d987410cfe186416380ff14f20bac08e40ffa79a03fc8e381c4876713f4982839309aa166417a8b2f076618a4a874339861201cc32685132d1205240a886cf0d520ce419d85e90586597a17ac30900e6166432685132d120f5c4f286a505ea50b42f383d326c21c6418186f30c520afc7bf43d384320f4c08e43938b32193428996891e12085c185425f8a2613f4326862b0c6218b471685890cfd055eaff83b302ad043e08784590f5e1e9c68742098a2613f4326836b0d120f9412f863f03ca02bc30e821304120f720abc3930706055c0e643ed8b6a0914628430b8a2619341dc836b0e820b1c18543e98a2619343528e2d1b610f76054819f07ba31dc4cb898f12e6264c4b783ed0f6642321edc1fb07d10c2e2158f4b061657fa062c0c51e290e863b5841a83e71b6c1ed414d861201cc2cc891b2e9e125c1d080f1203e171ca60814d011a0c2403985130b32246c24b94cf07424f1c27380f10b8e1aa483e81f2857f122c15f83790cdd12c6aa884b089471b6ca774071899a01c42f19199263618e2124c14f00a206641bc836104923d4c08e826f003a418c38a854b08fe3d146504415899a1794ba784e70945018e18480731e320994577814f29121a9c00e948d00c610542e3891a82ef134c0bb46a78e561b54370872712d2389a25cc5130bc6133425c96872a4d1a7691c915b24dd12de27f84b68d2f13f47a3469581520c1c1014693848236b2347c5931dd1100e32685132d125044201437d8e3656cc1be83870dda1564794468d89fa19343a084370cfd1a26289864d0c7e0dac166861c8cf71c4c2ce85d087d30fa494d4207840e062a337c339067a0bd4131463f87ca097caff43358a26193431a8627066a28521dcc51309fa19341dc836b0cfd161e44682fc87230f943cb845307224ef2298c64d0a265a2427e8579058e3e14229861d0e2656fa20ac049202a521c1af83c926b2299c08f420b882a161a0a9c6490b62011415081db028248ca056c2650159019610582650a26134c567881d1b920194031815309ce3bca105c4d304e618fc1058eb688b7223c8074337858e14c202dc05104ca016a183c5670ad25c0caf6405b867a0cdc22d8c85060e0e6402d929e8cd716e470241e983d23142160c4c304ea3a8a14ec29d18f9093eb3385d305825bf4127419789fa065a331c0bd09a30b0c1328ea1294e0cdc248848109a22bbc03283068823038c26985c504da1d3ca268c0926461042268c2650586012c331955280cf012c26880668ccf017c460466583360b1479245f989a62072033c4cf00ce2a2cb9087750bf2024a1bfc2651ce2012c07184d3263a4a94a2680651d220dfa331c235060d14760cd851c8c8717d473c8286820b05ec08240bb854202ea320c3792d6d11de0be8476841b11bc1064183a6b2060a229c4f708a50cd628983348c6713f4840425589fa))))) (q (q (q (ReplayFast.packedGroup 6 0x33c2ba818d09160f540e641538a0e1faa0a4c8d9261613aa0a0c0a7049904f628c806d2a624b5c32e8555230d042e15a8f3a82030acc15c920c81ff4834801824724f101be06d927880c70a842cd401b8c9256c4afa4013803601bc78480ff0046040407f806f0036018c34b84fd0c9a3c2428b80bd26620194160859302ea06640e481bd038e0a1c01b801307461d0433f861905261d9c71b91b4820303fc037801b00c61a5c7848517031a0194011c0db00450196032933081ff01bc00d80630d2e13f43268f092ca23e5485d80390ac242f42ed80ff20d60374774891b213a164c03290c302ea06642bf90a905263df4847813d117103fe03796510036018c34b8f091f2a063406e8ee9213a019610980fe80c701bc0319651217e006c7848dd280c7019406d801b00de3c24031806481e303747ca40bb9ade40941228fe280cb006c03796511e123e5420a90bd268a224457b80b32175018e004802381b2400a00dc02301b2036c05e806500c64c1c261801b0802400a00dc02301b601940318ee90b264c1c26184fd123600fc00d806f029e372407891cb24760a2430f926f0a7a0a0a032c023007e036c00d8009239649cc91d850902fe158c2a640638046019493d402380de594403190bf09fa02ec00d906b211e246c8618023213a0374170836f1f2a42a46e48249217a1fbc83f402380de594403190bf09fa42ec289891b260e423c326801b20d642cc07895091f2a058c01190a8817716846e485ea80c701bcb28908f00de5944859805f0a12006c835809f0c92158c78a95b1116642a4471885500c6427406e829b269a3e540b590bd08f641fa031d6511c36387c18582bf017641fa00dc51300de02a40c680ed00c6040400d80db01b249ec801864d09fa01240a7811b0315006e080806300de0c24032807300350406031806f01da063405496510a26386c85f864d09fa062c00d909d01ba3e54024814f0235006e3268513015213f40c5891b08a64c1c2b385690a620404078810b13ca100c317867f15e6006a080c64d0a2602a427e818b0ad2246c59789250201018e0318149001205020a4c50900c61964037809f0012036c06c9277018a400c79c83310a7a02142b084cb05e1031678e80730986131c2629003046e49e2031c06f2ca242cc85d85090ac2018c84e80dd1f2a42440d080c5211d018e03796511c3e386c18e90bb0ac242cc28481532ca2386c70f865901da063499c907f00c601447ca8039268a129485e853d04ce4d7c75381212912052436789e928cd0c76b2884c30b4217ac11bc049046e4242185c4c30b42464c2f54065a5563d6c055806f017a324406092c100ca5aca141c4fd0c9a1a243a0867f0d1a544a12bc28304ad058e2b0850d03020f340d28163105620b4450880b09625a62181c4d71e290bf6137874085eb13fc0ce42098bbe223a085c74127c61872062c64905360b84a738ce510124b92037c06f01b2042c06280bd01d6416a085c06f01b201bc01c80c5017a03ac85d828f0ac203749838ee9213a130c2c983cb2dca00dc3b382c70c3903ae27e85130c9a03aa037c209018a13f40378fc31b6a372448d80f1062101be06284fd0c9a02f47e1905b1b92246c0379173021509be33d861c8413031427e826f0412408c983891b09860b161d4902a841302ac06284fd0c9a36d46e4891b22e64c1c10484c30e820a4c40d426f8086031427e85130c9a02f407584fd0c9a3e5485d828f1b6a372448d85a1218645cc20d82092a4506a626185932c2105de9d196672165048e2a1889111724e3418e858281e3144c326830b077218fc30c40c581e2467c07880c502ee036409141778a2600e427f9409260a4b2495d85430986106c658866501ba49ea091d0bf01e3048c062817701b21814184905b233a5bb433284c901e105de06280d902460314302830920b610548c796ed0cca131c0784123818a0364091416d85660c0a091c123018a05b406e927682db42ecb7686652442153c9494123818a036428680c50072027c091816d09fe150c2b081771236037401c927924fe13241d0417789fe144cb768d270a4a173cab784c30b260bc4b72865b237105b609180c50ac2143485e81532689048e2868513018a00e42a18561024613fca0485250a46164c26195292dca22443b595b124c1048e062812300ea0c2420a816d1a4e19942618493028505b62b0850d0bd654a40a9c8912b62423a078c5c302850316062902701e2036c07880c5029b002480140f1818a3f0c07884ff018a010c8118543123640ac088c76b0222106a078cf95018b03c4062831101e700248cf40c581e20314079414181b649ca079c14105ea050428980db1e362c5478e9277030a3b7c17e920d24f2012c13684d31b9203cc64085272e1e139c1f88593086a05b41b291ca828302f40a08c9100124aaa0a0c309000200240bb92c081e303140a080f1029a467c3729183233a463c26284bd22e9053606280f10dca13fc023814d25824aac2628ee1085e47a41df9296829b031407886e509fe0504289814d12365c6414996d302ea13fc02185230a4a130c2c9952906e6226426e88eb2b9653a4962414d89fe011c93c9273098a3b842178341239503c60a085472166427485f828f01e2168485e84bd211d03c6284851309a65d3c6e485272186) (q (ReplayFast.packedGroup 6 0x35a2033c5950ce1015e2b084648047046c9b69344800300040118013218242fc32390bb0166238c03390bd00ae3e5426980e3218619ac7028fe7021641fa02bc00100ae42cc85d8067217a008c00990c1217e191c0598891013e143ca6288550ac2131c06e93392a52427483f905b04ce026c854908f054a0ba478a81e9051a41ac0d0821080af000485d8067217a008c00990c1217e191c287809f0ac222a447888c7099a5d3c861805701b1019e00080230026430485f86470a1e027c2b088a9113e02cc44893450b620f0c7ca938d21663c2482d4057818603f2011c013000242ec02b850f004600042b0909d00ce13a483f40678002008c84e80c70ac2015c166806704fe154c847846d2185019e01180c700ae000484e80dd1f2a019c12490b309c6416a063c0230002427400080c9218642a402b80f10b32000427e80e3018e5d3c85e90b309861adc2ec8165211d03262b0805700021e242ca80c90d7242a43b787c7126624c445d88ad01ba3af47ca906b076215eca03905a8193008c000909c80af000486040238046000400990c0804700040d690bb0ac205dc01190bd0c2e430c35a8162804700040bb8f952176158402b8e1f1c3606b432582e90a1e13f404f833f007253144548891101a227c06485e50c2a069485985eb20fe41ac01184af094a11942d585510a7a42a407a8f8482ef000470d868b013200040bb90bb0ac206b432590bd0a1e027cada83c283ff0cfc11041ad8002423a02bc00100ae017c0bb8f9481fb191c07e41638a1e027c32595c30ae505160d28305046503162b086470189003eade800e823716c478940db813e290a062d59b0ba9023e2dc938c80b756ec4258f0e8047131c253400f856e5c92001c40d113d000601180c5001e004c00191a1017a3c6478492c3255a3244062800f0026497c00191a10612000405e808f244e0b0c02d408f801e0314009800323423c249568f192586053c02481db053e13142da816f265e05fc1a88ee723d5003e34580c50006046c007808f01b60dfc8b340db85d2143c00187eb015b15848cd408f818a3c64007c0c50006003c9d18f0901e5003e08d82e9007e000c056800f231e4aa404783312439003e056815902360314001800f01b64672007c05f0c960ba401f850f017a324426285d91ce6003c1bd889f1146229435a8893284e23e440684a72dd61a7cb4c87050b5a14b43908456815b02b4001814501b645720a2c11b05d200fc0628309045a050c062811b05d200fc3458003017a002424581450cc608c409f8467194246740479166815b046c174803f0d160314184800323b6463c954822d011e050c90e81990cc602b20a2c0bd114d046e0628009023602f40a28f09114e3c2408d868b018a02f4268925124b62804900414582361a2c0628003017a467407993a309a2463c50091668237000c8ba8f190189036e02f868b018a02f478c80090236198c06d91b52842479a08dcc912581036e84881ad1e720634076814f018a012434580bd02364d8426c814507b10316009816301b649f406291cb24ee06942b28f0924e648ec0f4c2e9097e0cca062c01301b649f478e800102c6012401f81e924e6017c8488f39018a06b429e84a511222274739885924f107a67848162812f01240a7865f012e047c120892282c7000c18841318026468206cc5611e55008e06c9023026215840018fc30a1e1a2c05e803f02c6409c01181710462122c16f8ff5027e1fac23082eb1fc505c62bb900a82c7036c0a64145a16204fe1638ea1280a08c2098c0d902c5044e054845a811f143caa78a83011d042e149826d02622b3a07ec6b11d1d023e14f8f110a7e2404304973480070364001407780124aea001c003011e0024813800300ee143c04f84fd204603f426185270b2605c207ec003011e408c05e82870bea185c162408f80060512037ce73098a45e2001c0770006036c03780e3011e03e493d927f0d622c54b7b840880df023c009806f01b649ec2d880fd24e6019c080866c81fb199c678408f8026036c047927902165d3c93f80fd24ed042e26184cf2a52136c93940fda4f206142b08595075204fc262920d00ce49ca047c0db082248341fc923a800701dc001827301fa130c267808f1d2e02f406084fd0026206c08582930b32125c33981ff1e99042e009881b2a520a4c4488261113a5cc408540fd80060994139850f0026027cba7890901fa13f49d185270502164c08992b902e315840c2813b85ce294a089c01316ba2354a878793021613140b89730821703e42a392af254e1ad42a1881481fb09ccba7890904ca0904004801301f202f496492c1244a10ec2e78c91000a4aac94b972109164b842a3802d0db21b9c6b38d150efa1edc6b440038012042c00180970276004c07e837f244a0fe492e40fd830a03e40168547017a4b0464892ab1ce2489421d85cf0da207a40894003812e04ecba7830900e6004c05e86630a4e02640e59359067a0cec16380fd0286000c911410b8612004c05e84c30182198c0858fcd0285042e085881a80ef004c06d807302c601dc93e40058b6a0ad400240778026002496380772746166495e8099255a4b2c961816b898a0ea203bc0771cf2206a03bc293002602f432193a300ee061495e92c3255a1d9c2b082dc82c7004c81440cf8356) (ReplayFast.packedGroup 6 0x9061728241088a093218cc31906820b941d2d29b0b7a4a4a18ccce70632332a1a0c35303d20d042de8336818b0d44b76828c80c70e94646804f018a199403186470a860eb415580c7056e1dc40c3850b0ac2028c26f43ad8a9e023c9498db305c9018e1d280c50cca32340279651050e0cdc19681e90b72142c2b0877100c5031627f83a5031e02e41498c8d009e594406283ad066a04b41438337048607d42dc850b0ac2002c5fc43ad991a013c2a183b10a1615841d682c5011e2244ad88236875b150c646804f07590ec60bb8021018d0e961d283472dda0a24b288273074a153c0a18665068d0e961d2965104e6150c1d6c02105110e9616582651dd6238c085840f06d50316b2884ff0942011c16e8273035a3b84217850706d6099405080c4850f594414343a182f60eb21cdc2b3054e08da1c9c64b14c50dfe0ef814686fb00f4ba94001800216ea1b6c00106d90d560008354844f0004113437b8002325a1b5c00121ed0d9e0008fb086cb00047d940e1800203821a8c0011f490d1e00091248683000487543378002439219ac00121b90cb600090de863b00048a04311800243ba185c00121e10c1600090f485e3000487642e9800243e2173c00122510b96000911085c3000472942dd800244ea162c00121f90afe0008fa6857300046e342b7800243ea155c00121fd0a360008fa085130004881428780024362140c0011f0d09fe000904684e7000487142678002452a132c00122610936000912e8483000489942378002443a109c00122310846000911283d3000486d41ad800245120d2c001227905de000912682d3000488b41658002453a0b1c0011f59051600091228263000489f412f8002450a096c0011f3d046e000911e823300047d1410b80024452084c001228d03f60008fae81eb00048aa40f18002443206ec0012201036e0009148819b00047da40c980023eaa063c0012209030e000914c817b00046e240b38002396a056c0011cad027e28586b908d5026e19f964a80831af41f9400d8a0e0b8c325829701460ccc26f8ce5103e21540068041021101be00e80110231017e155816e80b755b4ace801110bd015e9c580612da6011c0dc85b3012101061f7962080471454a324013924e426a007c41d038a37b2001d70d06ce0ed419e40018006004c000800f09fe008c02091e9191a063c02780b925764894149856124ba143c0974041801e004c001802300025944016919f0a8e143c34580bd0ac605ec074925d05d2283494b86650a39008e000965126de378c778802300ae016c923920122ea496402083530a86051202dc2e900b64a348c4929302f620a202dc2e90302016c8b392211052487202dc50f04b9015e8e991bd236a015c8f2402380023bc4345965109fe02f4770818f2ada0c0402d923b248e45d4172802280b70004b2882e900b6181c011c1870045016e0a180dd2015008e00096510a8e150c5b640038026143c34580012ca2003c00180bd258246749b78ef1252a061c2a3824f0a8649e4172925b060204b42a48b6c8027000c01180132585008e00980012ca2003c27f92c723424dbc6f18ef1244e4ab494c925f00be0d1c8f58ee1031e40a4ab680c2801f000c009800f25860004b2881310026008c93e96ed0cca489c2a792988047004c01180dd2051008e00096510262004c27f8ee101c647ac965839b2579003e000800f01ba008c165842f008e3fd47458fe28047003c011805b01ba143c0018001013e402c94a971901c60a4cb748eb080b7003c00085630ac2037427f809a8047003c00084ff1dd6238c06e805b004601bc2b1856101374794770902280df143c04f95c480b7003c77588e301ba191c28780010006027c0278c8d01b647942b18f152a663fd492d8bf124a1008e00084ff013e03247f195331dc2158c8da400f8a1e0004b28809f001e008c0a1805b2dda459c062922080b7008c0a1920d009e323491d8f152395008e33282cb2419003e323850f0002594404f802302861dc42a780ad001d008e00096510cca2c5402d923a800701bc01180012ca2017c28484ab002613fc04f84c5000604c404d96d31dc2066c8f583bf2531026e32c80012ca204c42a185470b62004c2fa84d5205234e406396ed0b9d000e26280031ce5008e0378013000213fcb288023255a463c32386af0b6214aca6b8771052602cc94640238002594425080230136031e0009651002613fc2d884c90072037493e91830d5e3be423e8293028602ce0cd80b88137004c000902920063f0c32386af0b62150ca6b802105264dd430040238002128428896510cb25bb4332803728121e0401180c90a9e3f0a011c5470cb217d400096ed0b9e55bc3b88d690046150c098406f80de026c059806f0bea000405e8013255a144425085d32052030e06e927c816701bc2fa8001017a02cc00984c526de093c913927d0fde497a059c06f0137004c963406f8002026c02f80b32ca201bc8cf40b380be0004b2880c30166176435b84c502d1030e03791748137026c06180dd00024dbc77880c9018e402c250928c81933f8c250921c818f0004b2880dd063e17fc250918e81870004b2880b38d1617d400080bd26de3bc412780cd2419026e2fa8001255614442509651204e151c01680dd24f65bb433294090b9e10ec3c092c91962))) (q (ReplayFast.packedGroup 6 0xb7c42992fd02c9021e0c980c5026a401c7f780871e1a3ef2043c193026a021c062900726de3f7c026835301ae063a09ac0870a2a016c062902680b7016c8b840c5829a021c0c981350cca03120c7ca871f9d03162b7926e810f064c001836706a2063c27f80c5260a046426182a103b616e4043948b14b2089c16f8692847f409c09a900a846f150c24d419386120536801814d204e0134801814d204e03240ce84c30046164c0c9902903da157c1e58f0d1f85064e0a690271fea4dbc7f181db052e57348128de3202e13fc46c884f112a0494a948fd303263f0a0cecb990191053627f813520160b2c0ce8fe31f86150c1874135847e3e540a68ff5047e3e5411b818905761dc40648de71bca19241208fc3007e02c44e288030ffa1afc35986bd10a6515c97e902b205240947f18303123204d40288fd303561842120c23f1f2a0aeca5f8801267a1754811423f8192145411f88b9049a400c1588ff508820902126c23f117a2254b2896ed1f86023c7f1423f819213fc28a92f9019208fc120ca871fa508de01f81890ee20ac432280c90162271440187fd0d66214c97e90290caa3fd418181731fa5088e01c822329bd08ce06480e30211006e3b5801a844b30e461883e31881084e6b7830c84130ef46cc83e683ff0c841928d1683d316ac0b741598e161df2083c0cd02c61e241b240058bea030c8d184c9000a041c8f68159218628240d0882682b31324123855b24c1041e8d180c3150e58fc2a390c31cca06140834005a346030c123815923da2a1c0c890c3000a4a6a0acc4c9234605640f490c303360ff494d41e98992037c112927e836f029c242417389ee13bcb1f81ab003a03540b984611d0d063e0c7806306c9063e001836682f342c417f406f89120664a16806f0b32075a037c4890a2a0664a16835d08420474037936126aa5aec3a14177872e01a40a3416980060a020b2d73b08ed052e3bd820907d104b631986890e8104a6b4a81ec823703d42c993310a4e149426184ff025103d627084ef0236145428980f5025a052c061800304fe15e418482670286042c01f8d9682971454001827f0ac21444289850301860b741a380010212038cbac4001868e099c001827f013a176435b810b00025762096c5150236030c08d85150a2604b40a5827f02d20324071850302361454289851101ea04b42b0814b04fe036c133809d05ba0d1c0b286af0bb20004b0d41698a2a049a0b2c5150211056e09380c88297144c28a80db00c6099a096c26701865d3c26181230253030413f412380c6036a08dc59501eb14540d640f18a0a142c93a40eba1563e4494b90af1c0e429a06bc0e90086150ca0095690465029623480ae809b000c28080a5009a194428a81c516aa000c02680d726de543c28a874f0c62008c3288501014a062c3ae81c5041e4a6c0fd81c90386282206bc6510dd61ba436f850105a21ddc343936f0892543a02bc6cb07be118c06b404d80062a1c0268ef11e1a015a05ad5fd0f3611a406a4057800613bc3a784c3004602d40e48056816b000c277874f0986008c28080b5002203440e18057836e4622026c0030a2a4dbc02686db0dda3bc402b80eb0ba22d54a048f7e81d7000c06985010a2a148c052818b1bc603c47bf84532d0219fa02bc50100061454052818b009a3bc40758523004614d402b80bf09aa03d4008966b28123dfc94d8793039219fc31881fa81eb1b6c28a901301a2051c3cd8385041e070c7bf929b146607ea05fc06d017d03ae28080a5000614540c580072ada4cc407597011ef503c60018515281103ae00180230a2a1d3c28082c92cb61a1431a815b27c5015e02b8002818f461441391ce817f50e4260404d800614040528515031615ac5438003800603ac133400d89920422001c00d2ada599cb2896ed05920c24345804d0006063c2a3824f0be609cc0a18289018e02fc76b83be818f0d4c1888543053902fe0fb810a809b0c54006403589861782006cef1009a03c400680350a0202e40c780bf02ca042c15482e3001a013434583010a8e031a05fc68b06020aac19682e5052a0b8c2a180be81e300349ba40c798ea150c13940bf8a8e31d2026c00d009a4bda01ac03526de0b1201ac2370c960034b8c835109fe3bc405c926f006a063c0a2830b0252378c173400d801a0d1a01ad651066a08dc0bb84c703fd003616782d1017e03d415582b7051a0a1c01a8187018e150c2b085bd001a03c406e8511281103d6b2880f52e9e130c091810a81eb594416880f50986048c17281e902d20e9c08d412391b2213c44a952904e503d6b2882d101ea0b940f481690656046a07ac0bf05a2236442788951076594427f85270a46164c28184ef024659ac00a80f506ae16ac1e8938d048604b207ac0a30c9623649a58855298a03d419b82e902f24a4a091c59302ea042c051864b11b24d2c42a80f58246531419b40bfaca21a2c18082cf05a25b4c84c80f509a602fc071814b0392059418c821305ca11bc08d421385c6084c1a083a48427052c1938ccc82cb059415540f5a132128416782d1048203d40b2c2b7050e13c417840f585a20b3c2508241213259441d6974f01ea059412682e3088a0dbc18241658426027c0b243ad898604243f7824d863e07a207ac0f50235090612082aa81eb03c407a8445025d) (q (ReplayFast.packedGroup 6 0x9fa01ec0df006b032406c8035007a015404340bda026069c29440878a2a06747b481ab031a11445fd4055807a041c01a8171013a036402a872d0dbe1ca46f98dbd1bd637646eb86491bc2298c47194e91bfa16640d5831b031a074c1058bf2807b041c02a82531b5600f46f98dbd1bd6375c6f08505007e153201ecff501fa36ac0838253006a145405e80d9033200f4043805106c2048408e801d01ce0d3c0a8901301a214a45fd94590c82068411d85ab023240a416f850b1b56041c1298171013a0364ad48bf91f9d046602a8fd92076407408c8160810f00d408380d900aa021c8038df11fd205240a0903a810f041c09c8649020e00d40cc8055013a200c3fe885314c654ec0438f2d1fd637440a04087820e05c404380d900aa0b5c16f953111ba400201ec10704a6015481781731fca0df401e880282e73f546f48035033236ac08382530a2a02f406c805106c2048408e801d01ce054480980d10a522fec0d0823b2062058408c9018807b03648028055205e041c01e9456827300fcba94035820e05c402a8139205e3f1c2b0881b006a294a09ccff5020e3f0c0b894bf10024cf440d84c30ffa06142a18139013a1924ba78173148645fc53190212e0e40f20b9c0d9200a05b481941399f8604e4083817109763fe209ccfc3020e00fc0b8864902e602c440187fd0ffe23ac97e88950272064c03692d72c7e068425d94ff1fad04e6083809d19e204e20c9c0d920024d3480d41739f8606140834163835613ea0a0cbfb1e3e034c037413994c640b207ec055047d03b62f8968b00d614a205ec173205201548138107017a050435986470a7a00fc159818f07f62714261876b2e9e40ca05ec17301b2021c2a380bd1f2e058c0ce8252817b142c2b081410d6614f4010808703260ae405e827f051a027401f82b31c9e094c5fc82bf01da16ac2d88379216204e407e41938326041a0cec515063658fc0d59082832714540ba8253063658fc0d58f6900d601a406a845108c2418c1ce414182e614f406c8055010e40141a88dd91f1e3c6c80390090a2a142c0c981d1031e3f7c0ba844f03120144076926f035642c41bc84510281064e06c900500aa401c0438f8f04a6063e2b0850b0c8e027401f94c52a76137c4028891016219a4254417381923c7c069805520c63acc2a38bfb00de08fa0b8c0d900aa05c47fd82b31fdd05c606c8055054e0a6480341698dae37b20b2c4cd2c810466418833281b3015406c9026820f021c7ca40d9810e00247ca40cd8aae0f7a02ac05509fa03640b48163057e041c08c891b054638ec066410781b20d940b4803f00aa0afc0b18d97023103660438f9500aa408c01f824102e240a202ad02300aa3f8c06c82410191036606c81070ef64fdc0c7819d0612059428a8309026a064c27e822d2cca58fc068873f037a070c1a1825302e5067627e900300e6122c24395e101924c9c29b84d4831f0b3406c80cd1bf637f428a818f2006121c72e8478831f03640668515014e40f46fe8dfb020e0b341848135031e080c34a813d1ef5063e06c82cd1ffe142c0438f9d0ac20b8c14c864b067e33943fe81d9297e41647e54107859a041c340409b8532026a0b9c0871f3616f47c64165a00603340c78364820f17142d582cd09fa1a14205861d0ca20594083816882cb08b4b32817301a2015c0de81c3087d041e08c8365067e224416082f881b313f402a8779041e166414682cd0816149202ac0c900aa13f409a9327020e0364163965b0c6a3a8206cc20f010e408c06c8f8d044e3fc206cc0871f2a015409a80d9008a0c248148d970285041e0438f95020e0364328817304a63fd48148045053e02c43fe833f2045041e2778055026a17d40438c4b06a90366120816500aa17d40438e7b06a9015602a820f01b20594801816306ca1584285825681b301540ce81e5041e0afc3bc82c7091a18742b84055810e03647cc8f9d04fe09047cd86b50a2a06747c884fd03ca3e5c2b087890b2a041c163932705de130c7c689c10c960b7c74788c911e6015403688a1295e3e4a083c08701b23e747cb827f04823e6c140900281b30a1c06c80cd02c6041c1279002820f036406682870d16041c07e86b5033a0afc27e82c704c20a7466140d989fa4c9c2618515050e08b4b1f80d103423b9406c4287833a079414390030556090481442ab857e0d94163861d05fa0fa214ec29f02310a1e184816520510a0604f8f8c84af104c08c419d833a0322127c09f0231090634c8164833b0f840f28087033a3e64120900302ca09ec12b82a91f361adc1698c148483067428a86990e9e021c7cd84c31f32399429482df1f1a169c788419d833a0ad40c4824e833b0904261819c849f13f499384c306b240b2126c4d5264d0906120889b100a1a6a120c20f2272117481c422d9cca4c9a113cfff08ba3fda06cc03f04a602c41ac87fd205a40e4456850b01b1064e0c990390d6e40f20c9c6b90d8240da0c7c5bd0231059609a9003010e3e5406484fd12360ca4774930709aa144c0538f1f1cca4b5cb8080af2c7e070c812902b0d82094c1a1414d814e14540c54135a00603240438f9509fa4c9c261820f1bca379c811902b1fea16f41d4829920523f0c71d80d303da3c7c5fd845304be50b480580d7891218bcaee40c5807e02c411688030ffa) (ReplayFast.packedGroup 6 0x13fc031808f000e01b40648ea10676046c06583c70bd6151c147810f039e548421b80e72185043e00084ff0a2a16640e38c9f0a3e2e8408782508237000403684ff000e00d419d80cb03aa147c2f58547051e2c6403c8c4281930004036865907121454177830900e601bc24384ff000e09c42e790ad0192030208bc79907d6044e06c90d0819313fc28f85eb02bd018e000949f061201cc78f81172e5e1454177822d09ce018c08985ef0dce03243cb4119a19e424c83790b7054a0492089c00105ee1aaa088c0011a76168c085c65d0299042696b8000820f54c400040f588aa03d46ae87a71ab103d63d087b31ab5039e203841701ce1ef43da8d2c81cf105c69787c31b45038e202841e81bb098c1af842880fb2c1403d807d1605036e620807d1a21036685c8e0721a903262cc80c0814f03240538b0d0c1e2c72064cb23161e17f458f40a78bee180c585408f8002032404785150186029c177830900e658fc0d58599092e035406080cf8c26407ca3040c980021454064408f8002145404780c985ee06ac06a409f800201b474c84c0811f027c2fa808e818b2a1c00040c3800201a40d980d0813f000404f85150166034417792d70be208b4000851501a2030400e80a709ca147c74386d70e7e2d74047409f8002145405980d1003a027c05380c309ca16bc74340c3800202cc96b80070499023e04f808e818300047328526816706ac00040a998be1d3a053c0010a2a0bcc0da80d4813f000428a874f098645c42c9869905de001c01a8309150e01cc107963f03565b5c03480d505e6027c70f908f217642cc86090c3007a033c2b0815d0922416c85e8a75058e0f2c0a1409f800258fc27e822d0002065c28a81ab01aa0bcc16f830900e61a6405380998002065c18480730d32026404f40a780025b5c06795351e863bf47698f610abe054a04fd1a122ea466c8b3850b0ac21faa04cc0010a2a1d3c26191710b260bbc0c2881b06e60a4c2b08aa31ea24eea047c001000614541848073000e023c9608f5d150e58fc0d596d7019e5acc85f801d002201a406a919f10360bcc21881ee811f00041848073150e06ac04793d300124302047c0012dae2a1c00380091c3e423c2f590bb019e0cfc110905a80cb1504ab785b52469008e011800080c7524400040558a4606a42924043a34648a49648e6f23d900f670f8e1b0739004e2d480131705003600082a30189000e053800180aa13f400080031b92099c0008003007a3c64001800101c60d1c04c81ac800700042fa800d006a0154001827f0b2e00d402a8003024e09fa000c00d0212131402a800304fe00fc25584fd007a0004326930709aa053c48d81ad0186010c1a383af04ca0a0c344853d00c5010e28980b3001a04242628055000609fc01e821700ca010c144817507460992000c00d04ce141c02a8109035a158404780008133030c2de810a811f06b402a865901b2099c0068109098a1344144810b1b6644e2006c08f001a0422047c2dd00aa1a5c006808f0262015432c80d9063a0b8404c841101c606940a280dd025e027c108408f80aa196406080d8801b02a4133805509fa003416e808f015b36d401a408f85120154001827f0992091c2ad810a80c7548c20d400d801a015432684fd0a26018cb44800304fe00f405682dd03c23c2401a808f01b61724064811302fe0daa06dc055000609fc30c812681930154001827f007e13f433e857f0b26041a047c055000609fc3148126801b17d401e800d011e0dea054c03d01523c2416e40a98d16032204bc4cf0069015601e80550246036c054815b073600f41a382890b72039c1b5817f09d61b440b788030a7a130c41e809681cf00f479c853d0936042a060cf09007902a606d839b007a056c784833102ae02a41bd836d09f20422054c2490079023e784803480c7157c2b08563031602a4174404381824e8c163812c807b00f40318273035a0b7402185430ac21414047834701ce09fc00180db01ea1b9401a94df112256c408540f58006036c021811881cf1584282808f068e150c0c280e701b605b415980c30da2206c2d884c70465039e27e868f0275023e289808f01b6000c27e827f266604ea047c0e704fe5bb4144810b095a023a073c043030a04e201ec06304e606b401e80e701b603d401a961f1ce21284ab782891b5e09fa07ac0db024609fc2f996ed02120a2408581db0542110a073c56104e612ac00193a304fe00d40c280e7001a046c1b9403d835a018c1a380f501b6000c27e827f1b6a00f207ac2730a86010c07a803501be09fc27f891b0222030a07ac2732c3e1284084827f0b620acc3364063835a09cc2b0814904fe018c27e82670a1604ec2c980f50a4904ee0c2809d02750526001806384ce036c2a1806304fe06140c7413f8986164c07a85208273153408541238012036a08cc2dd0212201c08541079dd20322057c1fb14fe02ba07ec70b0e890326064827f006a037c06c80c904fe00241a340d9806a032413f8127020e130c06d80fd058e032413f81ad01b204fc118848b0c2e11842b882eb01860ea4139410781b600d413381ad01b204242b0810b089a09d416e40fd819209fc0d68267006a042c0198d9704c9036606d80c904fe00d406c80e79bc60b7206cc5f501be165c1a340c984ce000c0914055aca2)))) (q (q (ReplayFast.packedGroup 6 0x3c08f853d07f500be0018001004a002427e85150d32006423a808f002a0334031830900e60bbc998800f27761cac36a86df0dc61c9c831877f06d215ac0c5802f00ae04740de81c900a5015e00180010a2a023c00484fd002a033400c933103960704029c5fb01aa19dc7bc402f9d063a54736845d1ced0096000830900e6018c0128027804e0022012c00100061454177800909fa023c0128019002a1d3c9988699001e02ac003806d0bca14dcb80953125ae04f41c3849100ae07040c584c10c9e19444d395150ab200bc36d80530ba21cfc2db811d0efe5584057907725aa4a6c911926b06c647da031c001061201cc00482c300c6390429b4063800200240cb802680674c9c000400980660024007403380020c24039806300661244240851505de3d749dd4063811e47a2019c0672576000428a82ef00c600541848073000e00d4007803301e63d7496393bb00de00dc6cb925c80cf000400780070aba01dc26196b300c65d3cb6592d7258e4b242a881a10a16019a050c001000e00d400780330515027e00080e9001e06142b28007006a0164019809d068a22cc3fe88310fe60a14a5f4081865e003a03ed2bf2a764ada007c063001d016e21c8bd5072a2f72013c5150151003e01390bb00b6009c00792ba80b744d4000402780021454013805b001e4b1c0139651001e5bb4047922524ba47a48cf81f70cca4a5a013c00f217e000401390c10a16145404791710e9e164c83590b3211e02842b2806d25ae54c432581a100ae13042a895470b1d015e27e8110804f4304007802700ae13f485f405780020c2403985050956003c28a8007217e07e42f5819720fe000428a800f217e423c00380350072387c047906b0612015419f825d20b622440a184a7094a0b1c2d5853d2bda54fc7c24027a17a0004007808f000e00d401384fd20e2158c2269094804f000400384ab049900660b38000801f003c00ac0010a2a1632007c001002a59942cc86590a2a148c00c8387004e003c33280572536130c047965107f9015e00180010cb20054b3285990a2a148c00c8387004e003c3328781011e018c248830900e60e2496c833b022203340579541078e18c40a18001000e00d4184876d044a038403c880f164e2c8459288df14d5009e00080630a2a023c0038e6509aa14a409e8111013e0532007c001002a1454291801909220e241c396650b3219640318c9f061201cc177808f15464b648618027001e1b6c37681f30cae02bc0a69541078e18c415e80570c45009e0018001071259942cc851526c2071431180af051e55041e38631004d003e0018001071259942cc85150ad605340b4800f0cae1514057859f0c4655041e38057851e009eb63806f05b50066000865900c60c24039851505de023c9dd86df0dc21b8c2b5865702990056000830900e6145417784ff002a387c9dd401580c6124400a80190b32548439e80c080330004003803509fe009c00a806d215217ac248865900c6023c3c0879900320cf416d938900ae430c0fd95412af218c43b680db19ee0f8c6754057800219643c084ff00da001c2f58063011e00d473280eb13c2046435d80d88033000403680070bd6018c01a8271078a399407a8112802b009c27f80570002023c28a938900fa034429484910cb2018c00a81bd033e045402882db067a0f147a68018802b0004047938900fa14a42488389070e1964031830900e6001c00a82db00a60cf40818183076e00663c080e50bf500560018015011e4e24184807304c6014419e8c770a8e0a3c00c821517622dfc5c38b9707c61fea03ec003002a12441cf8659011e0c2455182db0032014463b819f0a8e0a3c5bf8b87172e111c1f184711026038202bc001011e009c28a938901a20e241c384ff09ce139432c8063061201cc1778007006a015c2cc81c1037a327c28f87810eca020455192d905b601f463b949b01ba03bc2df408180020e2427f865900c61454177808f000e3a6c2f580eb07ea04641dd8bef0101015e000851501a214a4013849107120e1c27f8063061201cc17780070a4e015c064968d019e1352064c00109fe196403185150a52009c2488387061201cc17780c9019e1e0486180e30b2a42ea064c00118be149a02bc0010cb2018c28a82ef1916015c26085ed0db21b9ca2580b50fc61cfc1f590c280af000c0008c8b0a4e145432c8063061201cc17789a70966156401786db0dd21bb405a85cb03c65124131873f07d641dc86840278002000c2488389070e13fc32c8063061201cc28a82ef011e001c01a848700de014c06480d101ce02d402b810d005e16940f186ed0db22394013969f0195009e00084ff0cb216640de851f2dba0a3c3be8026821b00040648515011e0bbc1c384870cb20e24184807300de001c27f805301ce015c03180b501a2124401a813301ee14cc0868599037a147c14781f3004f5b2c21e8623004e044a086c001070e19641c4851505de0c24039806f011e03dc3768133019214a40318527019634ec26040e780061ba437380f70219032e000849109fe018c003803501960cf455183c52a42045a065c00109fe032429480010a4e19641c4851505de0c24039806f09220e1c03180070a8e0a3c26a80cf01ca430c1f58623086e4042064c0010cb20e2428a82ef061201cc0378491070e) (q (ReplayFast.packedGroup 6 0xa4069813102ee097c316942d01ad00a604481a9031601dc3a784c302fe02640a180cb0b2a187c29e81d5013a03c4076819900ee1d3c2618561035213f4017878900522f840e5822b173e22e418b409980ee00340044029835201dc27e802f00ea06640148b07023a01e41ae8b51006e0322044c039019603cc08a85050ac20004072817f0a9a0022006c17d001901ae9119339022d007600e84c701950076a94889125fa01dc039801d00d6048c07a94ff077e15740d0814308fe1224044815a80d754a4448801d00d60dd40c581a90132050c247855d01c90266a948897267a17541df80e880d703e40db817b030e046c091804d0a0a158407495b101cd0076062801d030a020200ec077016602ac06295291136201403a80c30132065c40d8293020600740a182a301a900760c9806b003a01cc0c88179035a04b40a58dcc8207031404c803900ea0674ba980d48187064c035807701860314039856106ea0dcc0c58593035204bc081811915fe124c0668142825f0dd40c581a90a8654a444b933d0ac21604448809d103604548c080ca818f142c5fc408782da06d41af812e802b10f4aa08014800f001c0634013800e004a000c001000e021a066c163000102d605a8000817f001c05f80008007000c0664165800e05940004179800e05e20a3c007028e00020a6c14d000101be03780008283050400041d9919a000207fc00701fd04d6003813481e3001c07841d5a2e2000209ec13d00010406003810083a7001c34e41d18006081a038c00700e1073e00385cc838f001cb7041c5800e08ec00041b7800e0a420dac00305d906ce00395648363001ca1c8000835f000400381b6835b109c000407f800e01fa042c0070109020e00380828357001ca2c41a9841e00020d3d66500010696003824a833f000c0f74089811200020cec00704b1065e003823c832758fc000418f83da00020c6c003201d062e003927e82ef2fec0004173800e2c520b8cf6f000105b61a6800082d33b740004167a026000200fc01f0001058600396410001057e6de800082bb001c569800082b74eec0004157800607aa0a9d50b000105265048000828b5c6c000413bacc6000209cd701000104ce00181dc82633c7c00040d381a60002097c9bd000104a69aa8000824f001c9454123800e4732035c06b000101a60348000823f146c000411b800e472208cc0072145045e0039286822b001c93d4113800e4a02087c00724ed043600392888217001c8e74103800e383a07ac0071e4103ce0038f1c81df001c8c140ed800e49f2075c00705fd03a600391d081cf001c8dd40e5800e472a071c2fb00010386003849881bb001c16c40db800e0b5206cc00705ad0356003923c81a3001c91f40cf800e49d2065c00724e50326003827680c3018400040c1800e09ea05ec007241902ee00392108157035400040a981a20002052c529000102860d78000813f06c40004099800e427a047c00721490206003909c80ef1454000406d80da0002033d6e919624b22031c0ed0001014e000800700a5016e0038d6f04264a1a02cc0010006145405e40578002001c10f957906fd014e470945f028d00ee000800702ed00de000806b045e14a2017c00300020ffc05280d48057000400387411db204a2013c0010ca6042a012c7410c9a10b433f4019981e30643da8c16802b0fdc00a87b50f521f0c69b4015802a1ec43de8da8802b34cc3d18d34801f001c00092792572005485e8a872ca2479c8ce800f258201349b7820f24460cac9624015800e49e400c80150532496a00ac00700024ae410792c50b2a00fc00a92950ac23d5c529919d010e06640c191e702fe38dc05887670ffa0094961833f24b5009600081ed1e3e51ac02d4019800e000400a9295257215847ab8f5524f24b041598019258605048ce8a5310361654261974f2589006600392790566005494a809d25721584a9d850b1d621ff43b580df297e4b1401a919d0b32127a00ac007000214547ab8189002a467404391e7001a496a00ac007000249e415792b90076200499e8229258a083c2ea92c0801f59448ce817b001e4a54003800124f20ac428a85d51172110492d400f800e59448ce92790596066cb69854704f602ec2a18b42801348ec003c001001e002428a874f09fa130c00a8019000e49841d49258800f002427e80070bca0092003c00100121454007808f002a06143a784c32662164c00384f306e5001e0048007004e065c01785070c9600540479221013e46d2003c001000e00d402c800f002a023c14f8081297e479401587fc805f000400484fd0032003c00a85150e9e130c34c92bd07524b2a013c027000100ae000800f00121a6404e808f23b647ac1c991bc802b0004031830900e61454177800909fa1d3c00a802500560b1c7508231154618d416f93bb0d061914007808f1da63bf4756817f014100ae0128063005e1244138833b05be00ac00a80090132003a015c001011e002427e85150e9e1a64248827106760444551829307120c240398019002a0bbca16802b001e014c0c4803680a7000400485150e9e130c007816f07f616ac29e8adb0c7500ae000808f001213f428a874f0d321244138833b02222a8c14984c32662003c0ba81bd01a200740088053005607a431d40538002002428a874f0986) (ReplayFast.packedGroup 6 0x29e01e80e301a6017401290bf211e01fc00780892166130c0378e1b1c3e05da01ec05d004a42fc847807f001e034c04490b3098601dc05280ab00d204c401e806f804a42fc3248e1b016642ec835850508963c5482d806f215101768478081004a42fc005907f0082003c35e85b101220b7c03b8e1b1c3e0a6c3248f0b29ae130c060905a8083012c05f80bd00b9002e01290bf00ee020470d8e1f0082002c05e80c120b608dc847400b8082009485f800b21821054859908f098e0062005c0810486009485f82ad0b724c640fa88e3001654ec85d4041804a42fc0228081001e0104847409180ee018409440318356014a012c1a921860094015d0c1010242ec2de908e804b032427e8e1b1c3e063c326855f004a41fc1668255060e18cc30e874120d6430c3b3875700620ce42d59703012202bc29c90bb20b601b405681570242165401c809902ea15fa012c4fd0192423c0c780811c36387c0f2829503b603441218443001e12e485984c714b216acaf9802500561d04053843320d600cc0bb845300aa097c317905b02a20f22068c4fd01020074056800f0b421fba064d0a9211e032482d8187010206a485d90c30b7a0dd473d90c0819342a4040908f052e387c00081a9217641ac19190c2802b323c219842508320052060c061009202a4094805d06ee00d203ac075019101ae03a80c0806b01ac01a405d80ba00d202dc05b0069032e0aa8034818709a401a40bf84da00d2046c08d0069022e0458034817b134c01a40bb829e00d2023c0470069012602480348097012c01a406180c200d2037c38900dd02be2768390802b1e7400a405580ee0152053c14b031d02560c083028127047c7a540918ac60e82047d49d000d022620a8164810f01dca04408380ee1d3a03fc58b000d01e606f800680e3047c352406b80c2024a02ec0610129016e0308090803b054c09a4019a9160a842dc81db14b2011432493210626001c01a82df0289005e0af8f42802701dc05f40078026001c00e806d00ee059c083810900ea064c00b84fd1bc606a401985250222030409e801900e2063433a9077001d005e00e806d0326004c003801702ca0264086806b022e044c02e810a802f001c2fa8079002e016a03cc5f5000e01d407f405dac72224202dc0070bea173c03a80c10992007408480a100da064c0098107007201dc62284a711321fc402d805d0e5e18842eb84c10ab21b6c374873f0e8a57f42cc84950fc501766328c610bea41dc63181112c661ecc28f86e708be062a02dc039099217d40098075000e03042e78c61094e22643f88c45003a01b40c9813d021202840d0807702ce041c0af80731aea319c02d818d09fe147c0448c590f5a062c02e907728b6184a02ec5f500e61cbc07e8621070a1a44037812703a6023a02dc5f500ee139c71887550a4a41dc3ea81588027007408382df000e01b44f8805b02e2130c0848077098215540c7805d00ea04dc2ac84a30182004c83b405da446045ca4580d0802701dc00e806d00b6130403a89f1021204dc2ac86db26ae01e439f879d02ce034c0398e51078201740038555031e004c251852f0182029c03f824718a230b41d58c3c80ff001c05e4013803a01b44f88075002501e600e810705be001c03689f100ea030402d810900ee13042aa818f026e156436d84a300fe020c053807918da31942fb8c7080ff01dc3b3808320ee1cfc3e487d527561a92031c7df00c501c627e80770352070c057405b800e02f400e805b0526021c261806d13e2001c03a800f01fe2064004401380e2004a02dc01d020e1a8403689f1000e042403f805b09fe008c0de80b880ff13f4137868280b70074083808709661a8c03a800700da27c406081090b9e069402d956f1952304465c807f00f2161458881c11959016e2e780750182045c05d805b0969021e03a8007003a01b44f880c1260e07642e780d9034a02646498c0b00e2016a041d223022e4cfc0684017aade004e04180ba800f001c0ea800709fa007401984c302120684036807702ce057c00980d3031e064c09c81c1002e446c10c4013803a06bc02880128033511c194838502b9004e00384fd003a00cc2618018800f0074036800713e20592003c00701a60074036807702ce041c08480730026139c35093050a4a13042618e51026e269ca8a808700a206f47534087803a006608481a1002f007403681930111004e061809909fe007400380d302120684036807702ce057c03981770326028404480510282021ca1681432712037400980cb002e2bfc1f3944b06e251dc9b09386802f050c00380d3003a01b403b816702be062c3c081cf002e082400c80791625032e28f859902721e041fa40c3803a001c08481a1020e057c036807700e64c140c685250986155426086a31236064c09c81c3031602240a081830f0207ea057c0af03150266264800e811303bc41380e4800f00740368193003a05741c28161098601b403b8167020e06ac01d81b1017e04240d080730ab2071436d81e700a21d1483b800680530144029821f06c2037200ec0292ca20072031c1fb031500a60148080803b00740774029803a03bc08780890352062c03b84fd005e01d4079800101ca00a426a8ea3260e03b403180cb0346003a014c08900ee1d3c0d484fd005e01cc07980990286))) (q (ReplayFast.packedGroup 6 0x50496340138cb20084001800b0026006400740138cb20084001800b0b62006c00985b1007e196400480150cda462424e91a08027000c0058025001201e433680131cfe05da00dc5b10cb20084001800b004a006c004807900c200cc0098193098605dc0b7817f1d59006e01080510cb2000c005807700f2018404880bb02ce006a010c659004200e402180350325010e01c80770086068401a80a8808700e4159803f0096258c05887fd25fa010c2dc91b529fe459a021c03f00720acc02589630162200c475865902de53ec261974f0085012e01c804b02fe013c2dc91b4809f06240bf82b3013a196401291e51d5a474c2b08141018e47aa025c0390566037c01984c3017a55bc0b740398cb201dc00380610152064c0728085034252cc077965100660174261810102fe05ba01ac0df00c100ce02480bb006900ae2618082804b00944d8802b2ca200c2012c077004a00cc0188061015204cc7598073037a06ec29381ff011a314c1938c3a806700941c6838b00ee008c00181bd006602ac0c780ea80671bac37880c50ad500ae03080490265009601296511ea600c4024402587020e3c03b802503fa018409980a901165962012ceb30dba0e04012874514665d3c2cc81a9010e02f40eb8079091e1f5c7088e0122d238a2012c073004a05a401581a10066008c0d384fd00163d6c73e8f4f18363aaa019c6eb0de205a42b586dd06960d242cc81c31bee10f43be84fd0cf20532015c077029202a403080791c3500961c583810056166401280e10399009637586dd071602cc2cc81c3004a1e5c3bf8c7703f613fc76080551d2500ae0d3852709fa130c7ad8f2f1cfa124c7a740258dd61b741c5834b069216640e187970efe0f6a00ac0770076000c012803100c20244025802b002604cc0c980a902ce051c0d5839903be016c0cf80bb037e06e40e080f70db61ba40f38745016a015c219801500c61f8412885dc8063001c014c0df00150096020800701be0086001800a803301e402040138096032c01440038006002400c8013004a011c00984ff26e60082012c4ff00610086003917524b248042a185b900421bbc92f891b24c1004e27f9373018a2f5c1658025002605d404396e90066158427a4033a2ea49442a18222806302dc21780da804b13fc01840198006192427f8009004a022401980ad0986023c00c922300632f5c09c8022804b009427f9373006201548cd4031818a4792012c0030c92028c00480250a0a00c45318891117256ec46784ff26e6031401c808723d900e632484ff1e2a00e48b382cb231100e6225813f2c0d00c627f937302e61924051854314c6238ca7480872345009627f93731b9e000c32484ff00ee0024012804f17ae014c01c803100c20244054816700cb06ac0dc805a8073014c16584ff0082001c04380390c92028c03284a5098604ec03392ad0b261642032c6490146226444888eb29d201f2029c2cb09fe2f5c32493730a8e031403b891b005e1e040298041260a00e401184c3094a072444c88910c46214c97e91e3012a4a6a029c0130063023c007401389fe2f5c03b8061002602a2012c00309fe4dcc0628025260a130c00c91b300aa4592012d21d2b76126c448833f019d000e92e84ff26e6467c00180c5004a4a5c13c84c70132022495540298186016a012c07700c202a4023966b002706f401140038006011c217400385ea0b2c01c800709fe01dc004802d0a8e00a4217819b018a052400880b9013e0294912800305be090c0ed8013006200dc0d58075004a4c1448d8489004618bc017843d0b2601c43b3864529e2213c428883b267a07c42c180fb233d00c65a1919f02f647a2009c0a1018a13fc035807b188609f40188013027a1564746814c8063173c62884ff00ee246c01780650046314c62b81c30f5e30ea014c2f50a8e00b400382cb00520224084806b1ade2c240e0802280530bd40cd80c5029206848cf91e92556131c413400980120a4c27f92f726ea02e402380070052066cb5a402980120a4c97b8047000e13fc05c8029052e066c94b402980120a4c97b8047000e13fc05c9375240e066c10e4009801600a415982a7001100a60148114805701dc03080910082012c0a38167007600f40188399045e08d402c81e72626064c07b4029a76e002a012c3b7040a01d200fc0772d1638c404983eb03f61bb428f80b303a1006e0d5805a8017006c01290bf0102002c35f801e8017017401290bf211e01fc007802901a6022485984c70c92020414d801b0072002c83f80771c36387c9198c950b560374098817700de0d6c1359579015100a600d802b003f5d3c861401b80ba00e4005907f004a42fc03b80810986423c03f829b0c92003c04490b3003e4304359850705c648cc2d58069005218dc02983e106c2006c66a89211999006e005907f00ba009485f908f00fe003c12d90c10356071c23384690036157c2b1819520d5006e01290bf01021acc14d80a31d62006c3b387df2185014e8608025217e0204847829b1c3e42a4092800120d500a6028802900a6080402b4069a11e007c86084c320b654a4448833f217500f61c2838301d5007e02e8025217e423c03f800f011242cc32480a3098600e4005907f00ee386c70f803d01c6029c0548069043642ec5318891094e54a42d5801f20b5) (q (ReplayFast.packedGroup 5 0x74056809100c2064c03b81a9005e0094b459351001e02a40b381ab001201244b181a7037a2d32004c0610326007403b81a909fa00bc05680250122059c0d5968b01524d44007805b017606e44b18b4c800b01dc03080a902ce024402380652cd50006000801300ee001495d919f0006158400580150152064c0d091e90012267a00ac03502290016002936f002a00640c94015800a4dbc00584fd002a01e4056401580ee00140d484fd002a4dbc0008031035213f403b80610152068401091a3003647b2010c07700c202a40d08041001e4dbc00584fd004203bc8cd91a10ac211b48ba4021803647940b591da8037209c09f9614800b00040098077000a005c00d80610152064c0d08021003a003c2da802301de52cc072402589fa193401380928047001400d8013000201840c9807701520684010801d001e1b0400b85b509fa02b42a38023003e463c0058239098a017a011c5431ac9008695d919f23d21654b0a401b8002001400b8013000e006c8cf8031003f466c062804d22ba0aa41919174803700442c9859503aa4aea008c00700ee00440548193034258548f491e50656037c026800a802301b4008802b098e4aaa008c011000e54a406f96111132002c43e80c5085e08348e940178026489491091670ac2165400b8061006200ac1e5804c802f01dc0548193034258548da40058026001491281a92451001600085470026011400b85f50b6a001408a919f005a4b24122831f271a0fb42cc92971132224444b806b006e06cc41e92fd0f0a4cf406683d1020a47a2002c001002e17d42a384fd0352468c0c580050a86018405683ed03264abc01b81b323da13142ae40178026003c00b84fd035200748d1803100aa03148f64017822a4b242cc974f017a008c01440018036005c00681a90002001c00f818a8003005c00681a9000259440058021004a48a493092af23da076c6f1817f19b6003a012d6510016037c00fc033012e007a010c1a92ca2002c255802124c2037c00f4021895606a4b288031006602f400f84c3001e1fbc914401f80ee06a427e802f00c2024402480bb006602f40b380a900b6256401b81b30356007c3164017aca2002c0798efd002e3b4c14c81db01be569401980bd001d006e009801b0e561ca47ae80f31dfa3d4400b81a90ac23d94239862d1ec1006e028965100ee000400684fd0352005401d801b06c2066447b82cd2c4e059cb7a401b80ee13f40d480150076002c00c8167014a00f40d58059025601e402d40198062018200ac64d0e8257cc1668f7f03a100360009651001600fc009802500ee4aec08a925d23d205fc006809b252e) (ReplayFast.packedGroup 2 0x4c03b80010b5600147ae800723d2000c005807900c202a40d094b3001a467a001c0050005001e0628193002a002a002c005000e03140184007800a001c0d484fd002600240059373009a4dbc01581a707fa164c00b8011003d002603c800580ee06a427e802f0002018400e80ad03260094002800b09fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40679 : (runProg 6 (evenMask 217) (s40679,get4 s40679 0) p40679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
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
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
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
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h44 h46 h80 h85 h98 h104 h108 h111 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u46 (R u37 (R u34 Z1910 34) 37) 46)
  have u40 := (R u104 Z2011 104)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s40679 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3376,Z6820,(R u1 Z3 1)⟩,⟨Z914,Z4342,(R (R (R Z7494 u44 44) u85 85) u108 108),Z914⟩,⟨Z1516,Z5276,Z1516,Z1516⟩,⟨Z2653,Z6034,Z2653,Z2653⟩⟩,⟨⟨Z165,Z3613,(R Z6954 u111 111),Z165⟩,⟨Z1041,(R Z4540 u120 120),(R Z7678 u111 111),Z1041⟩,⟨(R u80 Z1640 80),Z5442,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2801 u120 120),(R Z6214 u111 111),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z478,Z3830,Z7086,Z478⟩,⟨(R Z1197 u85 85),Z4732,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1941 101),(R Z5694 u120 120),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2952 57),(R Z6433 u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u46 Z681 46),Z4156,Z7227,(R u46 Z681 46)⟩,⟨(R u91 Z1378 91),Z5125,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z5843 u120 120),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R Z3208 u110 110),Z6701,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3433,Z6855,(R u65 Z27 65)⟩,⟨Z934,Z4392,(R (R (R Z7547 u44 44) u108 108) u111 111),Z934⟩,⟨Z1535,Z5333,Z1535,Z1535⟩,⟨Z2671,(R Z6082 u111 111),Z2671,Z2671⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3645,Z6978,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1102,Z4596,Z7727,Z1102⟩,⟨(R u34 Z1726 34),Z5478,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2845,Z6245,Z2845,Z2845⟩⟩,⟨⟨Z510,Z3875,Z7107,Z510⟩,⟨(R u8 Z1218 8),Z5045,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5735,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6476 u111 111),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z724,Z4192,(R (R Z7276 u44 44) u108 108),Z724⟩,⟨(R u27 Z1395 27),Z5148,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2523 121),(R Z5865 u120 120),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3266,Z6734,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3508,Z6885,(R u1 Z43 1)⟩,⟨Z989,Z4444,(R Z7575 u85 85),Z989⟩,⟨Z1551,Z5371,Z1551,Z1551⟩,⟨(R Z2698 u120 120),(R Z6117 u85 85),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u8 Z306 8),Z3747,(R (R Z7020 u44 44) u108 108),(R u8 Z306 8)⟩,⟨Z1133,Z4662,(R (R Z7827 u44 44) u108 108),Z1133⟩,⟨Z1817,(R Z5504 u120 120),Z1817,Z1817⟩,⟨Z2877,Z6290,Z2877,Z2877⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4068,Z7143,(R (R Z587 u16 16) u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5078,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 (R u34 Z2134 34) 46),Z5767,(R u46 (R u34 Z2134 34) 46),(R u46 (R u34 Z2134 34) 46)⟩,⟨Z3100,(R (R Z6574 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨(R u80 Z810 80),Z4242,(R Z7328 u85 85),(R u80 Z810 80)⟩,⟨(R u91 Z1427 91),Z5172,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2574,Z5954,Z2574,Z2574⟩,⟨Z3282,Z6755,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3563,Z6916,(R u65 Z115 65)⟩,⟨Z1025,(R Z4500 u120 120),(R (R (R Z7617 u44 44) u85 85) u108 108),Z1025⟩,⟨(R u91 Z1590 91),(R Z5404 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2762,Z6156,Z2762,Z2762⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3799,Z7044,(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1151,(R Z4696 u120 120),Z1151,Z1151⟩,⟨(R u101 Z1889 101),Z5595,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2936 121),Z6393,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z640,Z4124,Z7187,Z640⟩,⟨Z1350,Z5097,Z1350,Z1350⟩,⟨(R u46 (R u37 Z2278 37) 46),Z5799,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u121 Z3149 121),(R (R Z6648 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4294,Z7367,(R u65 Z866 65)⟩,⟨Z1500,(R Z5189 u120 120),Z1500,Z1500⟩,⟨Z2623,Z5996,Z2623,Z2623⟩,⟨Z3313,Z6797,Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3384,Z6827,(R u1 Z10 1)⟩,⟨Z922,(R Z4354 u120 120),(R Z7499 u85 85),Z922⟩,⟨Z1520,(R Z5303 u120 120),Z1520,Z1520⟩,⟨Z2657,Z6048,Z2657,Z2657⟩⟩,⟨⟨Z181,Z3617,(R Z6959 u85 85),Z181⟩,⟨Z1063,Z4548,Z7683,Z1063⟩,⟨(R u80 Z1644 80),Z5452,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2805 u120 120),Z6220,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z484,Z3854,Z7092,Z484⟩,⟨Z1201,Z4943,Z1201,Z1201⟩,⟨(R u37 Z1971 37),(R Z5702 u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2956 57),(R Z6440 u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u46 Z691 46),Z4166,(R (R Z7241 u44 44) u108 108),(R u46 Z691 46)⟩,⟨(R u91 Z1382 91),Z5131,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2392,(R Z5849 u120 120),Z2392,Z2392⟩,⟨Z3219,Z6715,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3443,(R (R Z6867 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u27 Z945 27),Z4404,(R (R Z7551 u44 44) u108 108),(R u27 Z945 27)⟩,⟨Z1539,Z5338,Z1539,Z1539⟩,⟨Z2677,Z6090,Z2677,Z2677⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3661,(R (R Z6985 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1106,(R Z4605 u120 120),(R (R Z7778 u44 44) u108 108),Z1106⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5482,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R Z2855 u120 120),(R (R Z6265 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3883,Z7114,(R u27 Z531 27)⟩,⟨Z1223,Z5058,Z1223,Z1223⟩,⟨(R (R u104 (R Z2063 u72 72) 104) u120 120),Z5740,(R (R u104 (R Z2063 u72 72) 104) u120 120),(R (R u104 (R Z2063 u72 72) 104) u120 120)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6485,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4200,Z7287,(R u80 Z751 80)⟩,⟨(R u27 Z1399 27),Z5154,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2537,Z5872,Z2537,Z2537⟩,⟨Z3270,Z6739,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3515,(R Z6896 u111 111),(R u65 Z63 65)⟩,⟨Z1008,(R Z4456 u120 120),(R (R Z7583 u85 85) u111 111),Z1008⟩,⟨(R u27 Z1558 27),(R Z5378 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2710 37),Z6124,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z326,Z3754,(R Z7029 u111 111),Z326⟩,⟨Z1137,Z4672,(R (R Z7831 u44 44) u108 108),Z1137⟩,⟨(R u34 Z1834 34),Z5508,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R Z2885 u40 40),Z6353,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u80 Z592 80),Z4080,(R (R Z7155 u44 44) u108 108),(R u80 Z592 80)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5083,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2166 u108 108) u110 110),Z5776,(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨Z3105,Z6586,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z819 80),Z4250,Z7334,(R u80 Z819 80)⟩,⟨Z1446,Z5177,Z1446,Z1446⟩,⟨Z2585,Z5961,Z2585,Z2585⟩,⟨Z3291,Z6762,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3569,Z6921,(R u65 Z125 65)⟩,⟨Z1029,Z4508,(R Z7628 u85 85),Z1029⟩,⟨(R u91 Z1597 91),(R Z5408 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2771,Z6177,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z411 1),Z3814,Z7051,(R u1 Z411 1)⟩,⟨Z1164,Z4708,Z1164,Z1164⟩,⟨(R u101 Z1893 101),Z5606,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2940 121),Z6400,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z647,Z4132,(R Z7210 u111 111),Z647⟩,⟨Z1355,Z5101,Z1355,Z1355⟩,⟨(R u101 Z2322 101),Z5805,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3160,(R Z6674 u111 111),Z3160,Z3160⟩⟩,⟨⟨Z894,Z4302,(R (R Z7380 u44 44) u108 108),Z894⟩,⟨Z1504,Z5194,Z1504,Z1504⟩,⟨Z2639,(R Z6010 u111 111),Z2639,Z2639⟩,⟨Z3317,Z6803,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,Z6836,(R u65 Z19 65)⟩,⟨Z926,Z4362,Z7509,Z926⟩,⟨Z1526,Z5321,Z1526,Z1526⟩,⟨Z2661,Z6058,Z2661,Z2661⟩⟩,⟨⟨(R Z188 u72 72),Z3632,(R (R Z6966 u85 85) u111 111),(R Z188 u72 72)⟩,⟨Z1068,Z4568,Z7701,Z1068⟩,⟨(R u80 Z1649 80),Z5462,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2811,Z6226,Z2811,Z2811⟩⟩,⟨⟨Z499,Z3861,(R Z7096 u85 85),Z499⟩,⟨(R u8 Z1207 8),Z4960,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5715,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z2976 121),(R Z6446 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z700 80),(R Z4176 u120 120),(R Z7260 u111 111),(R u80 Z700 80)⟩,⟨(R u91 Z1387 91),Z5135,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2406,(R Z5853 u120 120),Z2406,Z2406⟩,⟨Z3246,Z6720,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z35,Z3449,(R Z6876 u111 111),Z35⟩,⟨(R u91 Z970 91),Z4412,Z7563,(R u91 Z970 91)⟩,⟨Z1543,Z5350,Z1543,Z1543⟩,⟨Z2687,Z6096,Z2687,Z2687⟩⟩,⟨⟨(R Z272 u38 38),Z3668,Z6991,(R Z272 u38 38)⟩,⟨Z1110,Z4616,Z7792,Z1110⟩,⟨(R Z1788 u33 33),Z5493,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2861,Z6277,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z550 91),Z3887,(R (R Z7121 u44 44) u108 108),(R u91 Z550 91)⟩,⟨Z1238,Z5067,Z1238,Z1238⟩,⟨(R u121 Z2096 121),(R Z5749 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z3073 u44 44),(R (R Z6508 u44 44) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u80 Z758 80),Z4210,(R Z7307 u85 85),(R u80 Z758 80)⟩,⟨(R u27 Z1403 27),Z5159,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u34 Z2553 34),Z5898,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3274,Z6745,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3522,Z6903,(R u65 Z69 65)⟩,⟨Z1013,Z4468,(R (R (R Z7598 u44 44) u85 85) u108 108),Z1013⟩,⟨(R u27 Z1565 27),Z5384,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2734 101),Z6133,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z348 u72 72),Z3763,Z7033,(R Z348 u72 72)⟩,⟨Z1141,(R Z4680 u120 120),Z7849,Z1141⟩,⟨Z1854,(R Z5555 u120 120),Z1854,Z1854⟩,⟨(R u57 Z2925 57),(R (R Z6374 u44 44) u108 108),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u80 Z603 80),Z4100,(R Z7165 u111 111),(R u80 Z603 80)⟩,⟨Z1307,Z5087,Z1307,Z1307⟩,⟨Z2170,Z5782,Z2170,Z2170⟩,⟨(R u57 Z3118 57),(R (R (R Z6636 u44 44) u108 108) u111 111),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z826 80),Z4264,Z7340,(R u80 Z826 80)⟩,⟨Z1469,Z5181,Z1469,Z1469⟩,⟨(R Z2591 u98 98),Z5974,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3297,Z6768,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,Z6929,(R u65 Z130 65)⟩,⟨Z1033,Z4520,Z7640,Z1033⟩,⟨(R Z1627 u16 16),(R Z5413 u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2778 u38 38),Z6185,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z443 65),Z3820,Z7056,(R u65 Z443 65)⟩,⟨Z1181,(R Z4716 u120 120),Z1181,Z1181⟩,⟨(R u101 Z1897 101),Z5657,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2944 121),(R Z6406 u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z669,Z4140,(R Z7216 u85 85),Z669⟩,⟨(R u27 Z1362 27),Z5109,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u46 Z2339 46),Z5814,(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨(R u46 Z3178 46),Z6690,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z904,Z4314,(R Z7391 u111 111),Z904⟩,⟨Z1508,Z5213,Z1508,Z1508⟩,⟨Z2645,Z6018,Z2645,Z2645⟩,⟨Z3326,(R Z6807 u85 85),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R Z6851 u111 111),(R u65 Z23 65)⟩,⟨Z930,Z4372,Z7519,Z930⟩,⟨Z1531,Z5325,Z1531,Z1531⟩,⟨Z2665,(R (R Z6073 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R Z193 u72 72),Z3639,(R Z6970 u85 85),(R Z193 u72 72)⟩,⟨Z1098,Z4584,(R (R Z7716 u44 44) u108 108),Z1098⟩,⟨Z1654,Z5472,Z1654,Z1654⟩,⟨Z2827,Z6238,Z2827,Z2827⟩⟩,⟨⟨Z506,Z3866,(R Z7103 u85 85),Z506⟩,⟨(R u8 Z1211 8),Z5012,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u101 Z1997 101),Z5722,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2980 121),(R (R Z6465 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4184,Z7264,(R u80 Z709 80)⟩,⟨(R u91 Z1391 91),Z5142,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z5859 u120 120),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨(R Z3262 u111 111),Z6727,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3488,Z6880,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u91 Z979 91),Z4424,(R Z7567 u85 85),(R u91 Z979 91)⟩,⟨Z1547,Z5361,Z1547,Z1547⟩,⟨(R Z2694 u120 120),Z6104,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R Z297 u72 72),Z3742,Z7008,(R Z297 u72 72)⟩,⟨Z1114,Z4640,(R (R (R Z7823 u44 44) u108 108) u111 111),Z1114⟩,⟨Z1812,Z5498,Z1812,Z1812⟩,⟨Z2868,Z6284,Z2868,Z2868⟩⟩,⟨⟨Z560,Z4056,Z7127,Z560⟩,⟨(R (R Z1251 u72 72) u120 120),Z5072,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u121 Z2109 121),Z5755,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z3077 u44 44),Z6525,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u80 Z804 80),Z4230,Z7319,(R u80 Z804 80)⟩,⟨(R u91 Z1423 91),Z5163,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u34 Z2560 34),Z5918,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3278,Z6750,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3538,Z6908,(R u1 Z92 1)⟩,⟨Z1018,Z4490,(R (R (R (R Z7613 u44 44) u85 85) u108 108) u111 111),Z1018⟩,⟨(R u91 Z1580 91),Z5397,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2753,(R (R Z6143 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u8 Z354 8),Z3780,Z7039,(R u8 Z354 8)⟩,⟨(R Z1145 u85 85),Z4688,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1880 37),Z5588,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2932 121),Z6388,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z618,Z4114,Z7176,Z618⟩,⟨Z1331,Z5091,Z1331,Z1331⟩,⟨(R (R Z2219 u108 108) u111 111),Z5786,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨(R u121 Z3138 121),(R (R Z6641 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z830,Z4276,Z7351,Z830⟩,⟨(R Z1495 u85 85),Z5185,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2600,Z5984,Z2600,Z2600⟩,⟨Z3306,Z6776,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3595,Z6947,(R u8 Z158 8)⟩,⟨Z1037,Z4530,(R (R Z7669 u44 44) u108 108),Z1037⟩,⟨(R Z1631 u16 16),Z5431,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2788,Z6197,Z2788,Z2788⟩⟩,⟨⟨Z459,Z3824,(R Z7063 u111 111),Z459⟩,⟨Z1193,Z4724,Z1193,Z1193⟩,⟨(R u101 Z1903 101),Z5671,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2948 57),(R Z6416 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z677,Z4148,(R Z7223 u85 85),Z677⟩,⟨(R u27 Z1367 27),Z5115,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u46 Z2348 46),(R Z5824 u120 120),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3199,Z6697,Z3199,Z3199⟩⟩,⟨⟨Z909,Z4326,Z7397,Z909⟩,⟨Z1512,Z5217,Z1512,Z1512⟩,⟨Z2649,Z6024,Z2649,Z2649⟩,⟨Z3341,(R Z6814 u85 85),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3378,(R (R Z6822 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z918,Z4344,(R (R Z7496 u85 85) u111 111),Z918⟩,⟨Z1517,Z5278,Z1517,Z1517⟩,⟨Z2654,Z6038,Z2654,Z2654⟩⟩,⟨⟨Z175,Z3614,Z6955,Z175⟩,⟨Z1044,Z4542,(R Z7679 u111 111),Z1044⟩,⟨Z1641,Z5443,Z1641,Z1641⟩,⟨(R Z2802 u120 120),(R Z6216 u111 111),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z480,Z3832,(R (R Z7088 u44 44) u108 108),Z480⟩,⟨(R Z1198 u85 85),Z4905,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1958,Z5695,Z1958,Z1958⟩,⟨(R u57 Z2953 57),(R Z6434 u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z688,Z4158,(R (R Z7231 u44 44) u108 108),Z688⟩,⟨(R u91 Z1379 91),Z5127,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z5845,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R Z3209 u110 110),Z6710,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3434,(R (R (R Z6864 u44 44) u108 108) u111 111),(R u65 Z28 65)⟩,⟨Z935,Z4398,(R (R Z7548 u44 44) u108 108),Z935⟩,⟨Z1536,Z5334,Z1536,Z1536⟩,⟨Z2673,(R Z6084 u111 111),Z2673,Z2673⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3649,Z6979,(R u37 (R u1 Z213 1) 37)⟩,⟨Z1103,Z4598,Z7728,Z1103⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),Z5479,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨Z2850,Z6250,Z2850,Z2850⟩⟩,⟨⟨Z511,Z3879,Z7109,Z511⟩,⟨Z1219,(R Z5047 u120 120),Z1219,Z1219⟩,⟨(R (R u104 (R Z2060 u72 72) 104) u120 120),Z5736,(R (R u104 (R Z2060 u72 72) 104) u120 120),(R (R u104 (R Z2060 u72 72) 104) u120 120)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6477,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z735,Z4194,(R (R Z7277 u44 44) u108 108),Z735⟩,⟨(R u27 Z1396 27),Z5151,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u121 Z2525 121),(R Z5869 u120 120),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3267,(R Z6735 u85 85),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3509,Z6889,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1001,Z4446,(R Z7576 u85 85),Z1001⟩,⟨Z1552,Z5373,Z1552,Z1552⟩,⟨(R Z2699 u120 120),(R Z6118 u85 85),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u8 Z308 8),Z3749,(R (R Z7021 u44 44) u108 108),(R u8 Z308 8)⟩,⟨Z1134,Z4664,(R (R Z7828 u44 44) u108 108),Z1134⟩,⟨Z1818,(R Z5505 u120 120),Z1818,Z1818⟩,⟨Z2881,(R Z6349 u85 85),Z2881,Z2881⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4072,Z7144,(R (R Z588 u16 16) u44 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5079,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 (R u34 Z2135 34) 46),Z5773,(R u46 (R u34 Z2135 34) 46),(R u46 (R u34 Z2135 34) 46)⟩,⟨(R Z3101 u108 108),(R (R Z6576 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u80 Z813 80),Z4244,(R Z7329 u85 85),(R u80 Z813 80)⟩,⟨(R u91 Z1428 91),(R Z5174 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2578,Z5957,Z2578,Z2578⟩,⟨Z3283,(R (R Z6757 u44 44) u108 108),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,Z6918,(R u65 Z116 65)⟩,⟨Z1026,Z4502,(R (R Z7623 u85 85) u111 111),Z1026⟩,⟨(R u91 Z1591 91),Z5405,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2764,Z6161,Z2764,Z2764⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3810,(R (R Z7046 u44 44) u108 108),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1152,Z4698,Z1152,Z1152⟩,⟨(R u101 Z1890 101),Z5596,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2937 121),Z6394,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z642,Z4126,(R Z7202 u85 85),Z642⟩,⟨Z1352,(R Z5098 u120 120),Z1352,Z1352⟩,⟨(R u46 (R u37 Z2285 37) 46),Z5800,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u121 Z3150 121),(R (R Z6650 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4296,Z7369,(R Z878 u85 85)⟩,⟨Z1501,Z5190,Z1501,Z1501⟩,⟨Z2626,(R (R Z6001 u44 44) u108 108),Z2626,Z2626⟩,⟨(R Z3314 u120 120),(R (R Z6799 u44 44) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3386,(R (R Z6832 u44 44) u108 108),(R u1 Z13 1)⟩,⟨Z923,(R Z4356 u120 120),(R Z7500 u85 85),Z923⟩,⟨Z1521,Z5317,Z1521,Z1521⟩,⟨Z2658,(R Z6050 u85 85),Z2658,Z2658⟩⟩,⟨⟨Z182,Z3618,(R Z6960 u85 85),Z182⟩,⟨Z1065,Z4550,Z7685,Z1065⟩,⟨(R u80 Z1646 80),Z5454,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2806,Z6221,Z2806,Z2806⟩⟩,⟨⟨Z485,Z3858,Z7093,Z485⟩,⟨Z1203,Z4946,Z1203,Z1203⟩,⟨(R u37 Z1972 37),Z5705,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2973 121),(R Z6441 u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z692 u16 16),Z4168,Z7244,(R Z692 u16 16)⟩,⟨(R u91 Z1383 91),Z5132,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2398,Z5850,Z2398,Z2398⟩,⟨Z3233,Z6717,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3445,(R (R Z6868 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u27 Z954 27),(R Z4406 u120 120),(R Z7559 u111 111),(R u27 Z954 27)⟩,⟨Z1540,Z5339,Z1540,Z1540⟩,⟨Z2681,Z6092,Z2681,Z2681⟩⟩,⟨⟨Z247,Z3663,Z6988,Z247⟩,⟨Z1107,(R Z4608 u120 120),(R (R Z7779 u44 44) u108 108),Z1107⟩,⟨Z1765,Z5487,Z1765,Z1765⟩,⟨(R Z2856 u120 120),(R (R Z6266 u44 44) u108 108),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3884,Z7115,(R u91 Z541 91)⟩,⟨Z1228,Z5064,Z1228,Z1228⟩,⟨(R u57 Z2067 57),Z5742,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6497,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z752 80),Z4204,Z7288,(R u80 Z752 80)⟩,⟨(R u27 Z1400 27),Z5155,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2541,Z5874,Z2541,Z2541⟩,⟨Z3271,(R (R Z6741 u44 44) u108 108),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3517,Z6898,(R u65 Z64 65)⟩,⟨Z1010,Z4460,(R Z7584 u85 85),Z1010⟩,⟨(R u27 Z1559 27),Z5379,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 Z2716 37),Z6125,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z343,Z3756,(R Z7030 u111 111),Z343⟩,⟨Z1138,Z4674,(R (R Z7832 u44 44) u108 108),Z1138⟩,⟨(R (R Z1843 u40 40) u44 44),Z5510,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u57 Z2915 57),Z6365,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z593,Z4088,(R (R Z7156 u44 44) u108 108),Z593⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5084 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5778,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z3106 57),Z6588,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z822 80),Z4252,(R (R Z7336 u44 44) u108 108),(R u80 Z822 80)⟩,⟨Z1447,Z5178,Z1447,Z1447⟩,⟨(R Z2588 u98 98),Z5962,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3293,Z6763,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R (R Z6925 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z1030,Z4510,(R Z7629 u85 85),Z1030⟩,⟨(R u91 Z1598 91),Z5409,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2774 u38 38),Z6178,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3816,Z7052,(R u65 Z434 65)⟩,⟨Z1170,(R Z4710 u120 120),Z1170,Z1170⟩,⟨(R u101 Z1894 101),Z5615,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2941 121),(R Z6401 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z665,Z4134,Z7212,Z665⟩,⟨Z1356,Z5103,Z1356,Z1356⟩,⟨(R (R Z2325 u110 110) u111 111),(R Z5811 u120 120),(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,⟨(R u46 Z3172 46),(R Z6676 u111 111),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z896,Z4304,(R (R Z7381 u44 44) u108 108),Z896⟩,⟨Z1505,(R Z5204 u120 120),Z1505,Z1505⟩,⟨Z2641,(R Z6012 u111 111),Z2641,Z2641⟩,⟨Z3321,Z6804,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3397,Z6837,(R u65 Z20 65)⟩,⟨Z927,Z4364,Z7510,Z927⟩,⟨Z1527,Z5322,Z1527,Z1527⟩,⟨Z2662,Z6060,Z2662,Z2662⟩⟩,⟨⟨(R Z189 u72 72),Z3633,(R Z6967 u85 85),(R Z189 u72 72)⟩,⟨Z1095,Z4572,(R (R (R Z7713 u44 44) u108 108) u111 111),Z1095⟩,⟨Z1650,Z5467,Z1650,Z1650⟩,⟨Z2813,Z6230,Z2813,Z2813⟩⟩,⟨⟨Z501,Z3862,(R Z7098 u85 85),Z501⟩,⟨Z1208,Z4964,Z1208,Z1208⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5716,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2977 121),(R Z6448 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z702,Z4178,Z7261,Z702⟩,⟨(R u91 Z1388 91),Z5136,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,Z5854,Z2435,Z2435⟩,⟨(R Z3258 u111 111),Z6722,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,(R Z6877 u111 111),(R u1 Z36 1)⟩,⟨(R u91 Z971 91),Z4414,Z7564,(R u91 Z971 91)⟩,⟨Z1544,Z5358,Z1544,Z1544⟩,⟨Z2688,Z6098,Z2688,Z2688⟩⟩,⟨⟨(R Z294 u72 72),Z3670,(R (R Z7002 u44 44) u108 108),(R Z294 u72 72)⟩,⟨Z1111,Z4620,Z7793,Z1111⟩,⟨Z1799,Z5494,Z1799,Z1799⟩,⟨Z2863,Z6278,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z554 91),Z3888,Z7124,(R u91 Z554 91)⟩,⟨(R Z1248 u72 72),(R Z5069 u120 120),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2100 121),Z5750,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3074,Z6517,Z3074,Z3074⟩⟩,⟨⟨Z761,Z4212,Z7311,Z761⟩,⟨(R u27 Z1404 27),Z5160,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2554,(R Z5902 u85 85),Z2554,Z2554⟩,⟨Z3275,Z6746,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3524,(R Z6904 u85 85),(R Z87 u98 98)⟩,⟨Z1014,Z4470,(R Z7601 u85 85),Z1014⟩,⟨(R u27 Z1566 27),(R Z5386 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2738 101),Z6134,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z349 u72 72),Z3775,Z7034,(R Z349 u72 72)⟩,⟨(R Z1142 u85 85),Z4682,Z7850,(R Z1142 u85 85)⟩,⟨(R u104 Z1863 104),Z5574,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u57 Z2929 57),(R (R Z6376 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z605,Z4104,Z7167,Z605⟩,⟨Z1324,Z5088,Z1324,Z1324⟩,⟨(R Z2193 u44 44),(R Z5783 u120 120),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3132 121),(R (R Z6637 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4266,(R (R Z7346 u44 44) u108 108),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1470,Z5182,Z1470,Z1470⟩,⟨(R Z2592 u98 98),(R Z5977 u85 85),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3300,(R (R Z6772 u44 44) u108 108),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z139,Z3589,Z6930,Z139⟩,⟨Z1034,Z4524,(R (R Z7653 u44 44) u108 108),Z1034⟩,⟨Z1628,(R Z5414 u120 120),Z1628,Z1628⟩,⟨(R Z2779 u38 38),Z6189,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z447 65),Z3821,Z7057,(R u65 Z447 65)⟩,⟨Z1182,(R Z4718 u120 120),Z1182,Z1182⟩,⟨(R u101 Z1898 101),Z5661,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2945 121),(R Z6408 u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z670,Z4142,(R Z7218 u85 85),Z670⟩,⟨(R u27 Z1363 27),Z5112,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u46 Z2341 46),Z5815,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3180,Z6693,Z3180,Z3180⟩⟩,⟨⟨Z905,Z4316,Z7392,Z905⟩,⟨Z1509,Z5214,Z1509,Z1509⟩,⟨Z2646,Z6020,Z2646,Z2646⟩,⟨Z3327,(R Z6809 u85 85),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,Z6852,(R u65 Z24 65)⟩,⟨Z931,Z4376,Z7520,Z931⟩,⟨Z1532,Z5326,Z1532,Z1532⟩,⟨Z2666,(R (R Z6074 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨Z194,Z3641,Z6971,Z194⟩,⟨Z1099,Z4588,(R (R Z7717 u44 44) u108 108),Z1099⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5474,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2829,Z6240,Z2829,Z2829⟩⟩,⟨⟨Z507,Z3868,(R Z7104 u85 85),Z507⟩,⟨(R u8 Z1213 8),Z5020,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z2000 101),Z5723,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2981 121),(R (R Z6466 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4186,(R (R (R Z7273 u44 44) u108 108) u111 111),(R u80 Z711 80)⟩,⟨(R u91 Z1392 91),(R Z5144 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u57 Z2490 57),Z5860,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3263 u111 111),Z6729,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,Z6881,(R u1 Z40 1)⟩,⟨(R u91 Z980 91),Z4428,(R (R (R Z7571 u44 44) u85 85) u108 108),(R u91 Z980 91)⟩,⟨Z1548,Z5364,Z1548,Z1548⟩,⟨(R Z2695 u120 120),Z6105,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z298,Z3743,(R (R (R Z7017 u44 44) u108 108) u111 111),Z298⟩,⟨Z1115,Z4644,(R (R (R Z7824 u44 44) u108 108) u111 111),Z1115⟩,⟨Z1813,(R Z5499 u120 120),Z1813,Z1813⟩,⟨Z2870,Z6285,Z2870,Z2870⟩⟩,⟨⟨Z565,Z4060,(R (R Z7138 u44 44) u108 108),Z565⟩,⟨(R (R Z1252 u72 72) u120 120),Z5073,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2112,(R Z5757 u120 120),Z2112,Z2112⟩,⟨Z3089,Z6526,Z3089,Z3089⟩⟩,⟨⟨(R u80 Z806 80),Z4236,(R Z7320 u85 85),(R u80 Z806 80)⟩,⟨(R u91 Z1424 91),Z5164,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2563,Z5938,Z2563,Z2563⟩,⟨Z3279,(R Z6751 u85 85),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3539,(R (R Z6910 u44 44) u108 108),(R u1 Z99 1)⟩,⟨Z1019,Z4492,(R (R (R Z7614 u44 44) u85 85) u108 108),Z1019⟩,⟨(R u91 Z1584 91),(R Z5399 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2755,(R (R Z6144 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u8 Z356 8),Z3784,(R Z7040 u85 85),(R u8 Z356 8)⟩,⟨(R Z1146 u85 85),Z4690,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1881 37),Z5592,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2933 121),Z6389,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z621,Z4116,Z7177,Z621⟩,⟨Z1344,Z5093,Z1344,Z1344⟩,⟨(R Z2220 u108 108),Z5787,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z3142 121),(R (R Z6642 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4280,(R (R Z7363 u44 44) u108 108),(R u1 Z836 1)⟩,⟨Z1496,Z5186,Z1496,Z1496⟩,⟨Z2616,Z5985,Z2616,Z2616⟩,⟨Z3309,Z6778,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3598,Z6948,(R u8 Z159 8)⟩,⟨Z1038,Z4532,(R (R Z7670 u44 44) u108 108),Z1038⟩,⟨(R Z1632 u16 16),Z5432,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2796,(R (R Z6205 u44 44) u108 108),Z2796,Z2796⟩⟩,⟨⟨Z471,Z3825,(R Z7082 u85 85),Z471⟩,⟨Z1194,Z4726,Z1194,Z1194⟩,⟨(R u101 Z1904 101),Z5673,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2949 57),(R (R (R Z6422 u44 44) u85 85) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u46 Z678 46),Z4150,(R Z7224 u85 85),(R u46 Z678 46)⟩,⟨(R u27 Z1371 27),Z5116,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z5838,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3202,Z6698,Z3202,Z3202⟩⟩,⟨⟨Z910,Z4328,(R Z7489 u85 85),Z910⟩,⟨Z1513,(R Z5218 u120 120),Z1513,Z1513⟩,⟨Z2650,Z6026,Z2650,Z2650⟩,⟨Z3359,(R Z6815 u85 85),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3380,(R Z6824 u111 111),(R u1 Z6 1)⟩,⟨Z920,Z4346,(R Z7497 u85 85),Z920⟩,⟨Z1518,Z5296,Z1518,Z1518⟩,⟨Z2655,Z6040,Z2655,Z2655⟩⟩,⟨⟨Z176,Z3615,Z6956,Z176⟩,⟨Z1047,Z4544,(R Z7680 u111 111),Z1047⟩,⟨(R u80 Z1642 80),(R Z5450 u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2803 u120 120),Z6217,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z481,Z3833,(R Z7090 u111 111),Z481⟩,⟨Z1199,Z4911,Z1199,Z1199⟩,⟨(R u37 Z1969 37),(R Z5698 u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2954 57),(R Z6436 u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u46 Z689 46),Z4160,Z7234,(R u46 Z689 46)⟩,⟨(R u91 Z1380 91),Z5128,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2388,(R Z5847 u120 120),Z2388,Z2388⟩,⟨(R Z3210 u110 110),Z6712,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3437,(R (R Z6865 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z936,Z4400,(R (R Z7549 u44 44) u108 108),Z936⟩,⟨Z1537,(R Z5336 u120 120),Z1537,Z1537⟩,⟨Z2675,Z6086,Z2675,Z2675⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3651,Z6980,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1104,Z4600,Z7729,Z1104⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),Z5480,(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨(R Z2853 u120 120),Z6252,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3880,(R (R Z7111 u44 44) u108 108),(R u27 Z518 27)⟩,⟨(R u8 Z1220 8),Z5049,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R (R u104 (R Z2061 u72 72) 104) u120 120),Z5737,(R (R u104 (R Z2061 u72 72) 104) u120 120),(R (R u104 (R Z2061 u72 72) 104) u120 120)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6481,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z739,Z4196,(R Z7283 u111 111),Z739⟩,⟨(R u27 Z1397 27),Z5152,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2529 121),(R Z5870 u120 120),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3268,Z6736,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3510,Z6890,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1002,Z4448,(R Z7579 u85 85),Z1002⟩,⟨Z1553,Z5376,Z1553,Z1553⟩,⟨Z2700,(R Z6120 u85 85),Z2700,Z2700⟩⟩,⟨⟨(R u8 Z309 8),Z3750,(R Z7027 u111 111),(R u8 Z309 8)⟩,⟨Z1135,Z4666,(R (R Z7829 u44 44) u108 108),Z1135⟩,⟨(R u34 Z1821 34),Z5506,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R Z2883 u40 40),(R Z6350 u85 85),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4074,(R (R (R Z7153 u44 44) u108 108) u111 111),(R (R Z590 u16 16) u44 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5081,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z5774,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R Z3102 u108 108),(R Z6581 u111 111),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z815 80),Z4246,(R Z7331 u85 85),(R u80 Z815 80)⟩,⟨(R u91 Z1429 91),Z5175,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2580,Z5958,Z2580,Z2580⟩,⟨Z3284,Z6760,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,(R Z6919 u85 85),(R u65 Z117 65)⟩,⟨Z1027,Z4504,(R (R Z7625 u85 85) u111 111),Z1027⟩,⟨(R u91 Z1592 91),Z5406,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2766,Z6169,Z2766,Z2766⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3811,(R Z7048 u111 111),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1158,Z4700,Z1158,Z1158⟩,⟨(R u101 Z1891 101),Z5597,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2938 121),Z6396,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z643,Z4128,Z7206,Z643⟩,⟨Z1353,Z5099,Z1353,Z1353⟩,⟨(R u37 Z2291 37),(R Z5803 u120 120),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3155,(R (R Z6652 u44 44) u108 108),Z3155,Z3155⟩⟩,⟨⟨Z883,(R Z4298 u120 120),(R (R (R Z7378 u44 44) u108 108) u111 111),Z883⟩,⟨Z1502,Z5191,Z1502,Z1502⟩,⟨Z2627,(R (R Z6002 u44 44) u108 108),Z2627,Z2627⟩,⟨(R Z3315 u120 120),(R Z6801 u111 111),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3390,(R Z6834 u111 111),(R u1 Z15 1)⟩,⟨Z924,Z4358,(R (R Z7505 u44 44) u108 108),Z924⟩,⟨Z1524,Z5318,Z1524,Z1524⟩,⟨Z2659,(R Z6052 u85 85),Z2659,Z2659⟩⟩,⟨⟨Z183,Z3619,(R Z6962 u85 85),Z183⟩,⟨Z1066,Z4552,(R (R Z7698 u44 44) u108 108),Z1066⟩,⟨Z1647,(R Z5460 u120 120),Z1647,Z1647⟩,⟨Z2807,Z6224,Z2807,Z2807⟩⟩,⟨⟨Z488,Z3859,Z7094,Z488⟩,⟨(R u8 Z1204 8),Z4947,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z1973 37),(R Z5713 u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2974 121),(R Z6442 u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 Z698 80),Z4172,Z7246,(R u80 Z698 80)⟩,⟨(R u91 Z1384 91),Z5133,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,Z5851,Z2401,Z2401⟩,⟨Z3234,(R Z6718 u85 85),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3446,(R Z6874 u111 111),(R u65 Z33 65)⟩,⟨(R u91 Z964 91),(R Z4408 u120 120),Z7561,(R u91 Z964 91)⟩,⟨Z1541,Z5346,Z1541,Z1541⟩,⟨Z2682,Z6093,Z2682,Z2682⟩⟩,⟨⟨(R u8 Z259 8),Z3665,Z6989,(R u8 Z259 8)⟩,⟨Z1108,Z4612,(R (R Z7780 u44 44) u108 108),Z1108⟩,⟨Z1773,Z5488,Z1773,Z1773⟩,⟨(R Z2857 u120 120),(R (R Z6268 u44 44) u108 108),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3885,Z7116,(R u91 Z544 91)⟩,⟨Z1229,Z5065,Z1229,Z1229⟩,⟨(R u57 Z2070 57),(R Z5747 u120 120),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6505 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4206,Z7289,(R u80 Z753 80)⟩,⟨(R u27 Z1401 27),Z5156,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u34 Z2544 34),Z5882,(R u34 Z2544 34),(R u34 Z2544 34)⟩,⟨Z3272,(R Z6743 u111 111),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3519,Z6900,(R u65 Z66 65)⟩,⟨Z1011,Z4462,(R Z7585 u85 85),Z1011⟩,⟨(R u27 Z1560 27),Z5381,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2729 101),Z6126,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z346,Z3757,Z7031,Z346⟩,⟨Z1139,Z4676,(R Z7843 u111 111),Z1139⟩,⟨(R u104 Z1850 104),(R Z5517 u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u57 Z2916 57),Z6366,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u80 Z596 80),Z4096,(R (R Z7157 u44 44) u108 108),(R u80 Z596 80)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5085,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2168 u98 98) u110 110),(R Z5779 u120 120),(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨(R u57 Z3112 57),Z6593,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4256,(R Z7338 u111 111),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1455,(R Z5179 u120 120),Z1455,Z1455⟩,⟨Z2589,Z5965,Z2589,Z2589⟩,⟨Z3294,(R Z6766 u85 85),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,(R Z6927 u111 111),(R u65 Z127 65)⟩,⟨Z1031,Z4512,(R Z7632 u85 85),Z1031⟩,⟨Z1606,Z5410,Z1606,Z1606⟩,⟨(R Z2776 u38 38),Z6180,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3817,Z7054,(R u65 Z437 65)⟩,⟨Z1173,(R Z4712 u120 120),Z1173,Z1173⟩,⟨(R u101 Z1895 101),Z5616,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2942 121),(R Z6404 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z666,Z4136,Z7213,Z666⟩,⟨Z1357,Z5106,Z1357,Z1357⟩,⟨(R u46 Z2335 46),(R Z5812 u120 120),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3173,(R Z6678 u111 111),Z3173,Z3173⟩⟩,⟨⟨Z898,Z4308,(R (R Z7382 u44 44) u108 108),Z898⟩,⟨Z1506,Z5211,Z1506,Z1506⟩,⟨Z2642,Z6014,Z2642,Z2642⟩,⟨Z3323,Z6805,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,Z6838,(R u65 Z21 65)⟩,⟨Z928,Z4366,(R (R Z7515 u44 44) u108 108),Z928⟩,⟨Z1528,(R Z5323 u120 120),Z1528,Z1528⟩,⟨Z2663,Z6066,Z2663,Z2663⟩⟩,⟨⟨(R Z190 u72 72),Z3635,(R Z6968 u85 85),(R Z190 u72 72)⟩,⟨Z1096,(R Z4576 u120 120),(R (R Z7714 u44 44) u108 108),Z1096⟩,⟨(R u80 Z1651 80),(R Z5469 u120 120),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2815,Z6232,Z2815,Z2815⟩⟩,⟨⟨Z502,Z3863,(R (R (R Z7100 u44 44) u85 85) u108 108),Z502⟩,⟨(R u8 Z1209 8),Z4965,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5719,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2978 121),Z6449,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z703,Z4180,Z7262,Z703⟩,⟨(R u91 Z1389 91),Z5137,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 Z2438 46),(R Z5857 u120 120),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3259,(R (R Z6724 u44 44) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,Z6878,(R u1 Z37 1)⟩,⟨(R u91 Z973 91),Z4416,Z7565,(R u91 Z973 91)⟩,⟨Z1545,(R Z5359 u120 120),Z1545,Z1545⟩,⟨Z2689,Z6100,Z2689,Z2689⟩⟩,⟨⟨(R Z295 u72 72),Z3716,(R Z7004 u111 111),(R Z295 u72 72)⟩,⟨Z1112,Z4624,Z7795,Z1112⟩,⟨Z1801,(R Z5495 u120 120),Z1801,Z1801⟩,⟨Z2864,Z6280,Z2864,Z2864⟩⟩,⟨⟨(R u91 Z555 91),Z4050,Z7125,(R u91 Z555 91)⟩,⟨(R Z1249 u120 120),Z5070,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u121 Z2102 121),Z5751,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z3075 u44 44),Z6518,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z764,Z4220,(R (R Z7313 u44 44) u108 108),Z764⟩,⟨(R u91 Z1421 91),(R Z5161 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u34 Z2557 34),Z5906,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3276,Z6747,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z88,Z3525,Z6905,Z88⟩,⟨Z1015,Z4472,(R Z7602 u85 85),Z1015⟩,⟨(R u27 Z1571 27),Z5388,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2740 101),(R (R Z6141 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z350 u72 72),Z3776,Z7036,(R Z350 u72 72)⟩,⟨(R Z1143 u85 85),Z4684,Z7851,(R Z1143 u85 85)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5581 u120 120),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u121 Z2930 121),(R Z6382 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4108 u120 120),Z7169,(R u80 Z608 80)⟩,⟨Z1329,Z5089,Z1329,Z1329⟩,⟨(R Z2194 u44 44),(R Z5784 u120 120),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3136 121),(R (R Z6638 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4268,Z7349,(R u80 (R Z828 u72 72) 80)⟩,⟨Z1476,(R Z5183 u120 120),Z1476,Z1476⟩,⟨(R Z2593 u98 98),(R Z5978 u85 85),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3302,(R Z6774 u111 111),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z141,Z3591,Z6931,Z141⟩,⟨Z1035,Z4526,Z7658,Z1035⟩,⟨(R Z1629 u16 16),Z5422,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2784,Z6190,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z450 65),Z3822,Z7059,(R u65 Z450 65)⟩,⟨Z1183,(R Z4720 u120 120),Z1183,Z1183⟩,⟨(R u101 Z1899 101),(R Z5668 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2946,(R Z6413 u85 85),Z2946,Z2946⟩⟩,⟨⟨Z671,Z4144,(R (R (R Z7220 u44 44) u85 85) u108 108),Z671⟩,⟨(R u27 Z1364 27),Z5113,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u46 Z2342 46),Z5816,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3188,Z6694,Z3188,Z3188⟩⟩,⟨⟨Z906,Z4320,Z7393,Z906⟩,⟨Z1510,Z5215,Z1510,Z1510⟩,⟨Z2647,Z6021,Z2647,Z2647⟩,⟨Z3337,(R (R (R Z6811 u44 44) u85 85) u108 108),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,Z6853,(R u65 Z25 65)⟩,⟨Z932,Z4380,(R (R Z7532 u44 44) u108 108),Z932⟩,⟨Z1533,Z5328,Z1533,Z1533⟩,⟨Z2667,(R (R Z6075 u44 44) u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3642,(R (R Z6975 u44 44) u108 108),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1100,Z4592,(R Z7723 u111 111),Z1100⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5475,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2830,(R Z6241 u85 85),Z2830,Z2830⟩⟩,⟨⟨Z508,Z3873,(R Z7105 u85 85),Z508⟩,⟨(R u8 Z1215 8),Z5042,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u104 Z2042 104),Z5724,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u121 Z2982 121),(R (R Z6468 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z714,Z4188,(R (R Z7274 u44 44) u108 108),Z714⟩,⟨(R u91 Z1393 91),Z5146,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2516 121),Z5861,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3264,Z6730,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,Z6883,(R u1 Z41 1)⟩,⟨(R u91 Z982 91),Z4432,(R (R Z7573 u85 85) u111 111),(R u91 Z982 91)⟩,⟨Z1549,Z5367,Z1549,Z1549⟩,⟨(R Z2696 u120 120),Z6113,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z300,Z3745,(R (R Z7018 u44 44) u108 108),Z300⟩,⟨Z1121,Z4652,(R (R (R Z7825 u44 44) u108 108) u111 111),Z1121⟩,⟨Z1814,Z5500,Z1814,Z1814⟩,⟨Z2872,Z6286,Z2872,Z2872⟩⟩,⟨⟨Z567,Z4062,(R Z7140 u111 111),Z567⟩,⟨(R (R Z1253 u72 72) u120 120),Z5074,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2117,Z5758,Z2117,Z2117⟩,⟨Z3096,Z6528,Z3096,Z3096⟩⟩,⟨⟨(R u80 Z807 80),(R Z4238 u120 120),(R (R (R Z7325 u44 44) u85 85) u108 108),(R u80 Z807 80)⟩,⟨(R u91 Z1425 91),Z5165,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2568,Z5946,Z2568,Z2568⟩,⟨Z3280,Z6752,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3543,Z6913,(R u1 Z100 1)⟩,⟨Z1021,Z4496,(R (R (R Z7615 u44 44) u85 85) u108 108),Z1021⟩,⟨(R u91 Z1585 91),Z5401,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2758,Z6153,Z2758,Z2758⟩⟩,⟨⟨(R u8 Z359 8),Z3786,Z7041,(R u8 Z359 8)⟩,⟨Z1147,Z4692,Z1147,Z1147⟩,⟨(R u37 Z1885 37),Z5593,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2934 121),Z6390,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z637,Z4120,(R (R Z7181 u44 44) u108 108),Z637⟩,⟨Z1345,Z5095,Z1345,Z1345⟩,⟨(R (R Z2221 u108 108) u111 111),Z5788,(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,⟨(R u121 Z3143 121),(R (R Z6644 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u1 Z842 1),Z4290,(R Z7365 u111 111),(R u1 Z842 1)⟩,⟨(R Z1498 u85 85),(R Z5187 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2618,Z5986,Z2618,Z2618⟩,⟨(R Z3311 u120 120),(R Z6793 u85 85),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3603,Z6950,(R u8 Z160 8)⟩,⟨Z1039,Z4536,(R (R Z7671 u44 44) u108 108),Z1039⟩,⟨Z1634,Z5434,Z1634,Z1634⟩,⟨Z2797,(R (R Z6206 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨Z472,Z3828,Z7083,Z472⟩,⟨(R Z1195 u85 85),Z4728,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5678,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u57 Z2950 57),(R (R (R Z6424 u44 44) u85 85) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z679,Z4152,(R Z7225 u85 85),Z679⟩,⟨(R u27 Z1372 27),Z5117,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z5839 u120 120),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R Z3205 u110 110),Z6699,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z911,Z4332,(R Z7490 u85 85),Z911⟩,⟨Z1514,Z5220,Z1514,Z1514⟩,⟨Z2651,Z6028,Z2651,Z2651⟩,⟨Z3372,(R Z6816 u85 85),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3382,Z6826,(R u1 Z9 1)⟩,⟨Z921,Z4348,(R Z7498 u85 85),Z921⟩,⟨Z1519,(R Z5299 u120 120),Z1519,Z1519⟩,⟨Z2656,Z6046,Z2656,Z2656⟩⟩,⟨⟨Z177,Z3616,Z6957,Z177⟩,⟨Z1057,Z4546,Z7682,Z1057⟩,⟨Z1643,Z5451,Z1643,Z1643⟩,⟨Z2804,Z6218,Z2804,Z2804⟩⟩,⟨⟨Z482,Z3837,Z7091,Z482⟩,⟨(R Z1200 u85 85),Z4920,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1970 37),Z5699,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2955 57),(R Z6438 u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u46 Z690 46),Z4164,Z7239,(R u46 Z690 46)⟩,⟨(R u91 Z1381 91),Z5129,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2389,(R Z5848 u120 120),Z2389,Z2389⟩,⟨Z3211,Z6713,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3441,(R (R Z6866 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u27 Z941 27),Z4402,(R (R Z7550 u44 44) u108 108),(R u27 Z941 27)⟩,⟨Z1538,Z5337,Z1538,Z1538⟩,⟨Z2676,Z6088,Z2676,Z2676⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3658,Z6983,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1105,Z4604,(R (R (R Z7777 u44 44) u108 108) u111 111),Z1105⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z5481,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R Z2854 u120 120),Z6257,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3881,(R Z7113 u111 111),(R u27 Z522 27)⟩,⟨(R u8 Z1221 8),(R Z5052 u120 120),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R u104 (R Z2062 u72 72) 104) u120 120),(R Z5739 u120 120),(R (R u104 (R Z2062 u72 72) 104) u120 120),(R (R u104 (R Z2062 u72 72) 104) u120 120)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6484,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z745 u16 16),Z4198,(R Z7286 u111 111),(R Z745 u16 16)⟩,⟨(R u27 Z1398 27),(R Z5153 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2532 121),(R Z5871 u120 120),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3269,Z6737,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3512,(R (R Z6894 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z1005,Z4452,(R (R (R Z7581 u44 44) u85 85) u108 108),Z1005⟩,⟨(R u27 Z1554 27),Z5377,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2703 37),Z6121,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u8 Z310 8),Z3752,(R Z7028 u111 111),(R u8 Z310 8)⟩,⟨Z1136,Z4668,(R (R Z7830 u44 44) u108 108),Z1136⟩,⟨(R u34 Z1822 34),Z5507,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R Z2884 u40 40),(R Z6352 u85 85),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4076,(R (R Z7154 u44 44) u108 108),(R (R Z591 u16 16) u44 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5082,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),(R Z5775 u120 120),(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,⟨(R Z3103 u108 108),Z6585,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 Z816 80),Z4248,Z7332,(R u80 Z816 80)⟩,⟨(R u91 Z1430 91),Z5176,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2582,Z5960,Z2582,Z2582⟩,⟨Z3288,Z6761,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3568,Z6920,(R u65 Z118 65)⟩,⟨Z1028,Z4506,(R Z7627 u85 85),Z1028⟩,⟨(R u91 Z1596 91),Z5407,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2768,Z6170,Z2768,Z2768⟩⟩,⟨⟨Z406,Z3813,Z7049,Z406⟩,⟨Z1160,Z4704,Z1160,Z1160⟩,⟨(R u101 Z1892 101),(R Z5604 u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2939 121),Z6398,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z644,Z4130,(R (R Z7208 u44 44) u108 108),Z644⟩,⟨Z1354,Z5100,Z1354,Z1354⟩,⟨(R u101 Z2320 101),Z5804,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3158,(R Z6673 u111 111),Z3158,Z3158⟩⟩,⟨⟨Z885,(R Z4300 u120 120),(R (R Z7379 u44 44) u108 108),Z885⟩,⟨Z1503,Z5192,Z1503,Z1503⟩,⟨Z2632,(R (R Z6004 u44 44) u108 108),Z2632,Z2632⟩,⟨(R Z3316 u120 120),Z6802,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3394,Z6835,(R (R u1 Z18 1) u33 33)⟩,⟨Z925,Z4360,(R Z7507 u111 111),Z925⟩,⟨Z1525,Z5320,Z1525,Z1525⟩,⟨Z2660,Z6056,Z2660,Z2660⟩⟩,⟨⟨Z187,Z3620,(R (R (R Z6964 u44 44) u85 85) u108 108),Z187⟩,⟨Z1067,Z4556,(R Z7700 u111 111),Z1067⟩,⟨(R u80 Z1648 80),Z5461,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2808,Z6225,Z2808,Z2808⟩⟩,⟨⟨Z497,Z3860,(R Z7095 u85 85),Z497⟩,⟨Z1206,(R Z4948 u120 120),Z1206,Z1206⟩,⟨(R u37 Z1974 37),Z5714,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2975 121),(R Z6444 u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z699 80),(R Z4174 u120 120),(R (R Z7258 u44 44) u108 108),(R u80 Z699 80)⟩,⟨(R u91 Z1385 91),(R Z5134 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2404,Z5852,Z2404,Z2404⟩,⟨Z3239,Z6719,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3447,(R Z6875 u111 111),(R u65 Z34 65)⟩,⟨(R u91 Z967 91),Z4410,Z7562,(R u91 Z967 91)⟩,⟨Z1542,(R Z5348 u120 120),Z1542,Z1542⟩,⟨Z2683,Z6094,Z2683,Z2683⟩⟩,⟨⟨(R u8 Z261 8),Z3666,Z6990,(R u8 Z261 8)⟩,⟨Z1109,Z4614,(R (R Z7781 u44 44) u108 108),Z1109⟩,⟨(R Z1787 u33 33),Z5492,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2860,(R Z6274 u111 111),Z2860,Z2860⟩⟩,⟨⟨(R u91 Z548 91),Z3886,Z7119,(R u91 Z548 91)⟩,⟨Z1232,Z5066,Z1232,Z1232⟩,⟨(R u121 Z2093 121),(R Z5748 u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3052,(R (R Z6506 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R u80 Z755 80),Z4208,Z7292,(R u80 Z755 80)⟩,⟨(R u27 Z1402 27),Z5158,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u34 Z2547 34),Z5890,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3273,Z6744,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,Z6901,(R u65 Z67 65)⟩,⟨Z1012,Z4464,(R Z7586 u85 85),Z1012⟩,⟨(R u27 Z1564 27),Z5383,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2732 101),Z6128,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z347 u72 72),Z3762,Z7032,(R Z347 u72 72)⟩,⟨Z1140,(R Z4678 u120 120),(R Z7844 u111 111),Z1140⟩,⟨(R u104 Z1851 104),Z5550,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2918 57),(R (R Z6373 u44 44) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u80 Z602 80),Z4098,(R Z7163 u111 111),(R u80 Z602 80)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5086,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),Z5780,(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,⟨(R u57 Z3117 57),(R (R (R Z6634 u44 44) u108 108) u111 111),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4260,Z7339,(R u80 (R Z825 u72 72) 80)⟩,⟨Z1456,Z5180,Z1456,Z1456⟩,⟨(R Z2590 u98 98),Z5973,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3296,Z6767,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,Z6928,(R u65 Z129 65)⟩,⟨Z1032,Z4516,(R (R Z7636 u44 44) u108 108),Z1032⟩,⟨Z1621,(R Z5412 u120 120),Z1621,Z1621⟩,⟨(R Z2777 u38 38),(R Z6181 u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3818,(R Z7055 u85 85),(R u65 Z441 65)⟩,⟨Z1180,(R Z4714 u120 120),Z1180,Z1180⟩,⟨(R u101 Z1896 101),(R Z5639 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2943 121),(R Z6405 u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z668,Z4138,Z7214,Z668⟩,⟨Z1358,Z5108,Z1358,Z1358⟩,⟨(R u46 Z2336 46),(R Z5813 u120 120),(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨(R u46 Z3174 46),Z6689,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z901,Z4312,(R Z7388 u111 111),Z901⟩,⟨Z1507,Z5212,Z1507,Z1507⟩,⟨Z2644,Z6016,Z2644,Z2644⟩,⟨Z3325,(R Z6806 u85 85),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R (R Z6849 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z929,Z4368,Z7518,Z929⟩,⟨Z1530,Z5324,Z1530,Z1530⟩,⟨Z2664,Z6068,Z2664,Z2664⟩⟩,⟨⟨(R Z192 u72 72),Z3637,(R Z6969 u85 85),(R Z192 u72 72)⟩,⟨Z1097,Z4580,(R (R Z7715 u44 44) u108 108),Z1097⟩,⟨(R u80 Z1652 80),Z5470,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2824,Z6237,Z2824,Z2824⟩⟩,⟨⟨Z504,Z3864,(R (R Z7102 u85 85) u111 111),Z504⟩,⟨Z1210,Z5011,Z1210,Z1210⟩,⟨(R u101 Z1996 101),(R Z5721 u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2979 121),Z6457,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4182,Z7263,(R u80 Z708 80)⟩,⟨(R u91 Z1390 91),Z5139,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),(R Z5858 u120 120),(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,⟨(R Z3260 u111 111),(R Z6726 u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,Z6879,(R u1 Z38 1)⟩,⟨(R u91 Z977 91),Z4420,Z7566,(R u91 Z977 91)⟩,⟨Z1546,Z5360,Z1546,Z1546⟩,⟨Z2693,Z6101,Z2693,Z2693⟩⟩,⟨⟨(R Z296 u72 72),Z3722,Z7005,(R Z296 u72 72)⟩,⟨Z1113,(R Z4636 u120 120),Z7796,Z1113⟩,⟨Z1811,Z5496,Z1811,Z1811⟩,⟨Z2866,Z6281,Z2866,Z2866⟩⟩,⟨⟨(R u91 Z557 91),Z4052,Z7126,(R u91 Z557 91)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5071,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u121 Z2106 121),Z5752,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z3076 u44 44),Z6520,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z776 u111 111),Z4224,Z7317,(R Z776 u111 111)⟩,⟨(R u91 Z1422 91),Z5162,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u34 Z2558 34),Z5910,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3277,Z6748,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3531,Z6906,(R u1 Z89 1)⟩,⟨Z1016,Z4480,(R Z7604 u85 85),Z1016⟩,⟨(R u27 Z1572 27),Z5389,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2748 u85 85),(R (R Z6142 u44 44) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z352,Z3778,Z7037,Z352⟩,⟨(R Z1144 u85 85),Z4686,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1879 37),Z5587,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2931 121),(R Z6384 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4112,Z7172,(R Z615 u108 108)⟩,⟨Z1330,Z5090,Z1330,Z1330⟩,⟨(R (R Z2217 u108 108) u111 111),(R Z5785 u120 120),(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,⟨(R u121 Z3137 121),(R (R Z6640 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4272,Z7350,(R u80 (R Z829 u72 72) 80)⟩,⟨(R Z1494 u85 85),Z5184,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2594,(R Z5980 u85 85),Z2594,Z2594⟩,⟨Z3303,Z6775,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3593,(R Z6946 u85 85),(R u8 Z146 8)⟩,⟨Z1036,Z4528,(R (R (R Z7668 u44 44) u108 108) u111 111),Z1036⟩,⟨(R Z1630 u16 16),Z5424,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2786,Z6192,Z2786,Z2786⟩⟩,⟨⟨Z455,Z3823,(R (R Z7061 u44 44) u108 108),Z455⟩,⟨Z1184,Z4722,Z1184,Z1184⟩,⟨(R u101 Z1901 101),Z5670,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2947 57),(R Z6414 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z676,Z4146,(R (R Z7222 u85 85) u111 111),Z676⟩,⟨(R u27 Z1365 27),Z5114,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u46 Z2345 46),Z5821,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3193,Z6696,Z3193,Z3193⟩⟩,⟨⟨Z908,Z4322,Z7394,Z908⟩,⟨Z1511,Z5216,Z1511,Z1511⟩,⟨Z2648,Z6022,Z2648,Z2648⟩,⟨Z3339,(R (R Z6813 u85 85) u111 111),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3420,Z6854,(R u65 Z26 65)⟩,⟨Z933,Z4388,Z7536,Z933⟩,⟨Z1534,Z5331,Z1534,Z1534⟩,⟨Z2670,(R (R Z6076 u44 44) u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3644,(R Z6977 u111 111),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1101,Z4594,(R Z7726 u111 111),Z1101⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5477 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2832,(R Z6244 u85 85),Z2832,Z2832⟩⟩,⟨⟨Z509,Z3874,(R Z7106 u85 85),Z509⟩,⟨(R u8 Z1217 8),(R Z5043 u120 120),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u104 Z2048 104),(R Z5734 u120 120),(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6473 u111 111),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z722 u110 110),Z4190,(R (R Z7275 u44 44) u108 108),(R Z722 u110 110)⟩,⟨Z1394,Z5147,Z1394,Z1394⟩,⟨(R u121 Z2519 121),(R Z5863 u120 120),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3265,Z6731,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3496,Z6884,(R u34 (R u1 Z42 1) 34)⟩,⟨Z985,Z4436,(R Z7574 u85 85),Z985⟩,⟨Z1550,(R Z5369 u120 120),Z1550,Z1550⟩,⟨Z2697,Z6114,Z2697,Z2697⟩⟩,⟨⟨(R u8 Z305 8),Z3746,(R (R Z7019 u44 44) u108 108),(R u8 Z305 8)⟩,⟨Z1132,(R Z4660 u120 120),(R (R (R Z7826 u44 44) u108 108) u111 111),Z1132⟩,⟨Z1815,(R Z5503 u120 120),Z1815,Z1815⟩,⟨Z2874,Z6288,Z2874,Z2874⟩⟩,⟨⟨(R Z586 u16 16),Z4064,Z7141,(R Z586 u16 16)⟩,⟨Z1254,Z5077,Z1254,Z1254⟩,⟨(R u46 (R u34 Z2122 34) 46),Z5760,(R u46 (R u34 Z2122 34) 46),(R u46 (R u34 Z2122 34) 46)⟩,⟨(R Z3099 u108 108),(R (R Z6573 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 Z809 80),(R Z4240 u120 120),(R (R Z7327 u85 85) u111 111),(R u80 Z809 80)⟩,⟨(R u91 Z1426 91),Z5171,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2571,Z5950,Z2571,Z2571⟩,⟨Z3281,Z6753,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3550,Z6915,(R u1 Z101 1)⟩,⟨Z1022,(R Z4498 u120 120),(R (R (R Z7616 u44 44) u85 85) u108 108),Z1022⟩,⟨(R u91 Z1586 91),Z5403,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2760,Z6154,Z2760,Z2760⟩⟩,⟨⟨(R u8 Z365 8),Z3787,Z7042,(R u8 Z365 8)⟩,⟨Z1148,(R Z4694 u120 120),Z1148,Z1148⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z5594 u120 120),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u121 Z2935 121),Z6392,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z639,Z4122,Z7186,Z639⟩,⟨Z1347,Z5096,Z1347,Z1347⟩,⟨Z2276,Z5796,Z2276,Z2276⟩,⟨(R u121 Z3144 121),(R (R Z6646 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4292,Z7366,(R u65 Z859 65)⟩,⟨(R Z1499 u85 85),(R Z5188 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2621,Z5988,Z2621,Z2621⟩,⟨(R Z3312 u120 120),Z6794,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨Z161,Z3604,(R (R Z6952 u44 44) u108 108),Z161⟩,⟨Z1040,(R Z4538 u120 120),(R (R Z7672 u44 44) u108 108),Z1040⟩,⟨(R u80 Z1635 80),Z5441,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2800 u120 120),(R (R Z6208 u44 44) u108 108),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z475,Z3829,Z7084,Z475⟩,⟨(R Z1196 u85 85),Z4730,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5691,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u57 Z2951 57),(R (R Z6430 u85 85) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u46 Z680 46),Z4154,(R Z7226 u85 85),(R u46 Z680 46)⟩,⟨(R u27 Z1377 27),Z5118,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z5841,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R Z3207 u110 110),Z6700,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z913,Z4336,(R Z7492 u85 85),Z913⟩,⟨Z1515,Z5221,Z1515,Z1515⟩,⟨Z2652,Z6030,Z2652,Z2652⟩,⟨Z3375,(R Z6817 u85 85),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40679 ok40679)
