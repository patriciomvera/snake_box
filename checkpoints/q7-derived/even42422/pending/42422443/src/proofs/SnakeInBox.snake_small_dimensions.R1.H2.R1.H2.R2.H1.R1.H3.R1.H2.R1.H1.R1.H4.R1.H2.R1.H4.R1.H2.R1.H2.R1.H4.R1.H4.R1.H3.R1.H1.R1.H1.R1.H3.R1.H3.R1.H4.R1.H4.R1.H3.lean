import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s32177 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (node (lf 88255274414894044227608580) (lf 7084333436405832597532) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100905906333) (lf 846751500763291656) (lf 139100905906333) (lf 139100905906333)) (node (lf 8389533741) (lf 1153049056546455564) (lf 8389533741) (lf 8389533741))) (node (node (lf 7379454313395251101828) (lf 3383707) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745468579) (lf 900822191330246696) (lf 11745468579) (lf 11745468579)) (node (lf 21744091140) (lf 1044933530176258074) (lf 21744091140) (lf 21744091140)) (node (lf 1728691) (lf 6493992592248802672672) (lf 1728691) (lf 1728691))) (node (node (lf 10268893319) (lf 1116987275252531244) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783085) (lf 1117002670428586030) (lf 106114751783085) (lf 106114751783085)) (node (lf 189124053827608) (lf 1153057306910392380) (lf 189124053827608) (lf 189124053827608)) (node (lf 115457138711701987074490430) (lf 8560289158177139441734) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 122606352326799) (lf 6346391613663047041048) (lf 122606352326799) (lf 122606352326799)) (node (lf 8120639541) (lf 1135039060915486832) (lf 8120639541) (lf 8120639541)) (node (lf 134155788370084) (lf 7305757404690416893960) (lf 134155788370084) (lf 134155788370084)) (lf 3178761))) (node (node (node (lf 872488965) (lf 3211609) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 9371810766343270563868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341871) (lf 135799215603724) (lf 8523341871) (lf 8523341871)) (node (lf 110621361578709332299202606) (lf 6936714440123032567822) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 81605370723245044522893318) (lf 1026904287588679704) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4094009357) (lf 8486529186987256873000) (lf 4094009357) (lf 4094009357)) (node (lf 13490512009) (lf 1044933530578911264) (lf 13490512009) (lf 13490512009)) (node (lf 16443416757) (lf 8781496943784004911136) (lf 16443416757) (lf 16443416757))) (node (node (lf 88520954929289) (lf 1135009370343440442) (lf 88520954929289) (lf 88520954929289)) (node (lf 8855234388183685070992) (lf 1080980471284629562) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 69825498701855) (lf 1153049059969204328) (lf 69825498701855) (lf 69825498701855)) (lf 70927023841345)) (node (node (lf 18144022470681) (lf 963880281621315608) (lf 18144022470681) (lf 18144022470681)) (node (lf 9150449853405299277976) (lf 1135039061720793200) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1908841) (lf 891790796242665484) (lf 1908841) (lf 1908841)) (lf 3162395))) (node (node (node (lf 4764917767) (lf 3457383) (lf 4764917767) (lf 4764917767)) (node (lf 1384489) (lf 8855446047466539712540) (lf 1384489) (lf 1384489)) (node (lf 70922862567457) (lf 135802974158860) (lf 70922862567457) (lf 70922862567457)) (node (lf 8657969257) (lf 8781541969884674048014) (lf 8657969257) (lf 8657969257))) (node (node (lf 97317584773257) (lf 1144000076923781148) (lf 97317584773257) (lf 97317584773257)) (node (lf 11879702671) (lf 954865387127128108) (lf 11879702671) (lf 11879702671)) (node (lf 1646737) (lf 891802890870874148) (lf 1646737) (lf 1646737)) (node (lf 141303956283577) (lf 7305757420083579682852) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 102265051635858) (lf 117661972430934) (lf 102265051635858) (lf 102265051635858)) (node (lf 11363716797751741530148) (lf 9371954901322555981888) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8657838175) (lf 6051171642093026263048) (lf 8657838175) (lf 8657838175)) (lf 70926084087873)) (node (node (lf 106113677910173) (lf 9298185917435860516888) (lf 106113677910173) (lf 106113677910173)) (node (lf 33539064504365) (lf 9150621013826612281444) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108608659657) (lf 846764694902669324) (lf 128108608659657) (lf 128108608659657)) (lf 3440943))) (node (node (node (lf 9740061028098481635332) (lf 3375473) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716705222821) (lf 900814494077648926) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115557105825) (lf 846775145766289422) (lf 106115557105825) (lf 106115557105825)) (node (lf 1007733) (lf 8781388854094412939290) (lf 1007733) (lf 1007733))) (node (node (lf 14295474329) (lf 864783497096069160) (lf 14295474329) (lf 14295474329)) (node (lf 26941189365801) (lf 1117009267364134956) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631495) (lf 1112511165563125808) (lf 122609976631495) (lf 122609976631495)) (node (lf 1056893) (lf 8560136023695180660784) (lf 1056893) (lf 1056893))) (node (node (lf 12684861595) (lf 1035953268285292644) (lf 12684861595) (lf 12684861595)) (node (lf 1564857) (lf 1080981571735781462) (lf 1564857) (lf 1564857)) (node (lf 7181492323) (lf 7305631303900850290696) (lf 7181492323) (lf 7181492323)) (lf 141303956250817)) (node (node (lf 8265006124671624773784) (lf 8264898035527627112476) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557187741) (lf 74774776741896) (lf 106115557187741) (lf 106115557187741)) (node (lf 136904835670185) (lf 1044931877552914444) (lf 136904835670185) (lf 136904835670185)) (lf 3359035)))) (node (node (node (node (lf 155655) (lf 3227975) (lf 155655) (lf 155655)) (node (lf 125906229436579) (lf 7084387479601361141788) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401632412) (lf 999873890375589896) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1639378441600843820) (lf 6936669404126758780942) (lf 1639378441600843820) (lf 1639378441600843820))) (node (node (lf 106507) (lf 3178881) (lf 106507) (lf 106507)) (node (lf 11678351522) (lf 1008916278968844328) (lf 11678351522) (lf 11678351522)) (node (lf 1468229558850871302) (lf 806234503990509600) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 8121131061) (lf 8560027928508030550048) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671546503) (lf 109962840899630) (lf 10671546503) (lf 10671546503)) (node (lf 132503030849705) (lf 9297996781644673400884) (lf 132503030849705) (lf 132503030849705)) (node (lf 8389402715) (lf 1112516664597741638) (lf 8389402715) (lf 8389402715)) (node (lf 141304358756543) (lf 9445804931310846591046) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 105014032031887) (lf 954855490180153368) (lf 105014032031887) (lf 105014032031887)) (node (lf 8120639529) (lf 1144052857240010876) (lf 8120639529) (lf 8120639529)) (node (lf 108203214782563847118798886) (lf 8560181037701221892104) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178765))) (node (node (node (lf 106501) (lf 3244381) (lf 106501) (lf 106501)) (node (lf 6912548903) (lf 1026930676673052700) (lf 6912548903) (lf 6912548903)) (node (lf 12953575583) (lf 98417028366348) (lf 12953575583) (lf 12953575583)) (node (lf 139654084813030) (lf 8781388847497343172622) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 96217938911367) (lf 756690508969213980) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915728511141) (lf 9371972902526925963304) (lf 103915728511141) (lf 103915728511141)) (node (lf 745551) (lf 1071955128343183392) (lf 745551) (lf 745551)) (node (lf 1040503) (lf 9445624766435030515744) (lf 1040503) (lf 1040503))) (node (node (lf 101715631349897) (lf 1026926277821235264) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466419) (lf 116561655889984) (lf 1466419) (lf 1466419)) (node (lf 105785658228184424664121374) (lf 1153057310265835630) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023743073)) (node (node (lf 53328528793625) (lf 1135017067461705752) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819341499) (lf 8486511197877514797142) (lf 12819341499) (lf 12819341499)) (node (lf 66528037642343) (lf 1152999578522468364) (lf 66528037642343) (lf 66528037642343)) (lf 3178785))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 57727112224777) (lf 8486529180390187106332) (lf 57727112224777) (lf 57727112224777)) (node (lf 96718788228421268288241696) (lf 135805256138764) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13577380161132323209264) (lf 9445732842930482954254) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 792721505079378056) (lf 109961767157790) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 105015240155279) (lf 8412580083304722071596) (lf 105015240155279) (lf 105015240155279)) (node (lf 16175079625) (lf 999889285216452644) (lf 16175079625) (lf 16175079625)) (node (lf 9445854497302812360888) (lf 9445579732637779984420) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537319477275) (lf 131955623592048) (lf 33537319477275) (lf 33537319477275)) (node (lf 134702591025317) (lf 9298276011418640646208) (lf 134702591025317) (lf 134702591025317)) (node (lf 70925010329633) (lf 8190993954647226564616) (lf 70925010329633) (lf 70925010329633)) (lf 141304359002337)) (node (node (lf 123705863954585) (lf 9372080980121890029592) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570860061) (lf 9298240002412830916708) (lf 68723570860061) (lf 68723570860061)) (node (lf 136904835915977) (lf 1071944679626637324) (lf 136904835915977) (lf 136904835915977)) (lf 3211569))) (node (node (node (lf 92918464454791) (lf 3539315) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521160357) (lf 1008916278297755678) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197695665) (lf 1112519959374577678) (lf 141300197695665) (lf 141300197695665)) (node (lf 2007267) (lf 8191147086930162090010) (lf 2007267) (lf 2007267))) (node (node (lf 12147990661) (lf 1026913083681701928) (lf 12147990661) (lf 12147990661)) (node (lf 62125695688745) (lf 8486529189186280128556) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951430) (lf 1071955129416925232) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1024061) (lf 8560181059691454447664) (lf 1024061) (lf 1024061))) (node (node (lf 18144022454287) (lf 1080990364070707302) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564851) (lf 1035951073020133472) (lf 1564851) (lf 1564851)) (node (lf 126459139874978) (lf 6936714436824497684488) (lf 126459139874978) (lf 126459139874978)) (lf 9482770506747171700928)) (node (node (lf 1335331) (lf 9150341751067296202780) (lf 1335331) (lf 1335331)) (node (lf 103916399599773) (lf 639585921863368712) (lf 103916399599773) (lf 103916399599773)) (node (lf 9150634525732254580904) (lf 999902477677985804) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3277117)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 125906229469349) (lf 8855274910680699322396) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592315) (lf 1112516660436992008) (lf 4362592315) (lf 4362592315)) (node (lf 69826572574823) (lf 8781343811501069385742) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1206988890263601156) (lf 125358553464843) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1417261) (lf 1135017068535447592) (lf 1417261) (lf 1417261)) (node (lf 127007083520135) (lf 846764694902824992) (lf 127007083520135) (lf 127007083520135)) (node (lf 16712114405) (lf 7305703374689027883040) (lf 16712114405) (lf 16712114405))) (node (node (lf 1253401) (lf 109963243552820) (lf 1253401) (lf 1253401)) (node (lf 97318390276241) (lf 1080973873812209716) (lf 97318390276241) (lf 97318390276241)) (node (lf 191321466421276) (lf 1153030368271532102) (lf 191321466421276) (lf 191321466421276)) (node (lf 9445881521099734106302) (lf 9445804950002544263272) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122608365592719) (lf 7084324427007554584600) (lf 122608365592719) (lf 122608365592719)) (node (lf 12416622745) (lf 1080987070099226720) (lf 12416622745) (lf 12416622745)) (node (lf 131407277777095) (lf 8781695088973470040072) (lf 131407277777095) (lf 131407277777095)) (lf 3293453))) (node (node (node (lf 1351813) (lf 3162463) (lf 1351813) (lf 1351813)) (node (lf 11342766215) (lf 1144024266984898588) (lf 11342766215) (lf 11342766215)) (node (lf 17114325179) (lf 135800692178956) (lf 17114325179) (lf 17114325179)) (node (lf 139654017630382) (lf 8560081961807954444302) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 95668115996815) (lf 864776900026302492) (lf 95668115996815) (lf 95668115996815)) (node (lf 61026049777679) (lf 9371981909726180720680) (lf 61026049777679) (lf 61026049777679)) (node (lf 6375989319) (lf 1153057305031344160) (lf 6375989319) (lf 6375989319)) (node (lf 2023655) (lf 9445777888822361391136) (lf 2023655) (lf 2023655))) (node (node (lf 50029859676187) (lf 1144019868133081152) (lf 50029859676187) (lf 50029859676187)) (node (lf 417811) (lf 1035937878343729216) (lf 417811) (lf 417811)) (node (lf 140202699579551) (lf 738665108095467528) (lf 140202699579551) (lf 140202699579551)) (lf 70926889590881)) (node (node (lf 53330676293661) (lf 1117009266021957656) (lf 53330676293661) (lf 53330676293661)) (node (lf 138001394393243) (lf 9298185957018279116896) (lf 138001394393243) (lf 138001394393243)) (node (lf 62129454227497) (lf 846761396367736844) (lf 62129454227497) (lf 62129454227497)) (lf 3326241))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (node (lf 89464347826477860678582308) (lf 9150620974244193681436) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115691421857) (lf 135805658841100) (lf 106115691421857) (lf 106115691421857)) (node (lf 17248952559) (lf 6051252716781923729434) (lf 17248952559) (lf 17248952559))) (node (node (lf 10403111059) (lf 1080950781652107294) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 1026930677746794540) (lf 16040452263) (lf 16040452263)) (node (lf 131956429357200) (lf 1071946878650048548) (lf 131956429357200) (lf 131956429357200)) (node (lf 8523849851) (lf 8560289139485441769508) (lf 8523849851) (lf 8523849851))) (node (node (lf 4093878299) (lf 1008923973939626070) (lf 4093878299) (lf 4093878299)) (node (lf 9002857885867424759972) (lf 123159531028576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8657838113) (lf 6051225685288554807304) (lf 8657838113) (lf 8657838113)) (lf 141304358969537)) (node (node (lf 106113677893785) (lf 9150296715071022415900) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723839311917) (lf 9372063014101892137072) (lf 68723839311917) (lf 68723839311917)) (node (lf 132506789388489) (lf 891802890870751244) (lf 132506789388489) (lf 132506789388489)) (lf 3326257))) (node (node (node (lf 110512261111943) (lf 3424633) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104984289417) (lf 1135023664934125598) (lf 128104984289417) (lf 128104984289417)) (node (lf 9445602264933595545776) (lf 792718204798894106) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2023651) (lf 7305757414586021543962) (lf 2023651) (lf 2023651))) (node (node (lf 954848893111255172) (lf 1134999474738790440) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 62126769446957) (lf 9298276000423524368428) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798001593970114710) (lf 891816092325429308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975676) (lf 8781650074967428808752) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 86441664369572614550798358) (lf 1144046256412147824) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564823) (lf 1144037464077221984) (lf 1564823) (lf 1564823)) (node (lf 7047258149) (lf 8781388844198808289288) (lf 7047258149) (lf 7047258149)) (lf 9482761497348356702400)) (node (node (lf 1368227) (lf 7084324429206577840156) (lf 1368227) (lf 1368227)) (node (lf 106115557138589) (lf 806232303356608520) (lf 106115557138589) (lf 106115557138589)) (node (lf 876643) (lf 999907975236206604) (lf 876643) (lf 876643)) (lf 3408193)))) (node (node (node (node (lf 1335431) (lf 3293515) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 8265006121918684200988) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341807) (lf 1153019920025387016) (lf 4228341807) (lf 4228341807)) (node (lf 69826438291503) (lf 6936696425724523053070) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961448981879698046982) (lf 810731505474502680) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4094042157) (lf 1080980470076669992) (lf 4094042157) (lf 4094042157)) (node (lf 126457260597382) (lf 891811143248035872) (lf 126457260597382) (lf 126457260597382)) (node (lf 16980549845) (lf 9445525687243228184608) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214797321) (lf 864793392700719162) (lf 2214797321) (lf 2214797321)) (node (lf 132504104607913) (lf 9298023806540972556346) (lf 132504104607913) (lf 132504104607913)) (node (lf 1826911) (lf 1153057309192093790) (lf 1826911) (lf 1826911)) (lf 2105473)) (node (node (lf 8191210140627843104910) (lf 900815593186639896) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16711688377) (lf 1135032464651026532) (lf 16711688377) (lf 16711688377)) (node (lf 9076870068535266394278) (lf 720654007852449804) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244303))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 11745419399) (lf 1135023664799907868) (lf 11745419399) (lf 11745419399)) (node (lf 1581121) (lf 135801497583628) (lf 1581121) (lf 1581121)) (node (lf 7584210993) (lf 8560136005003482988558) (lf 7584210993) (lf 7584210993))) (node (node (lf 9731956873) (lf 1026906486611935260) (lf 9731956873) (lf 9731956873)) (node (lf 91277957943850287122137102) (lf 6862999537914772619308) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6375989263) (lf 846766893926080548) (lf 6375989263) (lf 6375989263)) (node (lf 8658034793) (lf 8191147092427720228900) (lf 8658034793) (lf 8658034793))) (node (node (lf 102815008792731) (lf 125357748519012) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466515) (lf 1144024269400817728) (lf 1466515) (lf 1466515)) (node (lf 1144037465621446814) (lf 999873890375270408) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70926889394241)) (node (node (lf 10625756967207516225564) (lf 9150593950447406153752) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1548349) (lf 9298276029010826690656) (lf 1548349) (lf 1548349)) (node (lf 13282196222757368004648) (lf 1071941381091704844) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3326245))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 9298275991627431346204) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197744801) (lf 1112477078420455438) (lf 141300197744801) (lf 141300197744801)) (node (lf 141303419314353) (lf 6493992588950267789338) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14295441555) (lf 774711504548495400) (lf 14295441555) (lf 14295441555)) (node (lf 131403384938639) (lf 1144024268058640428) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 1112492473865175088) (lf 14430134419) (lf 14430134419)) (node (lf 16980598971) (lf 9445777891021384646692) (lf 16980598971) (lf 16980598971))) (node (node (lf 4093878285) (lf 1080987065535823968) (lf 4093878285) (lf 4093878285)) (node (lf 516135) (lf 138552693817468) (lf 516135) (lf 516135)) (node (lf 17248821409) (lf 8781343808202534502408) (lf 17248821409) (lf 17248821409)) (lf 141304224751841)) (node (node (lf 106113677861009) (lf 6862945485923151052828) (lf 106113677861009) (lf 106113677861009)) (node (lf 95509714830349899919622172) (lf 135800021213210) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 128108474212521) (lf 1153011673150554124) (lf 128108474212521) (lf 128108474212521)) (lf 3359031))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (node (lf 8560081976655523119240) (lf 954857690277183528) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9445602263833815416992) (lf 891811142845382682) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2056403) (lf 9445579727140221845530) (lf 2056403) (lf 2056403))) (node (node (lf 954862087519273092) (lf 116559776448556) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 11216124826914795126824) (lf 1008916279371497518) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120967193) (lf 1071960072789655603) (lf 8120967193) (lf 8120967193)) (node (lf 2089087) (lf 9445732868219250393148) (lf 2089087) (lf 2089087))) (node (node (lf 122606352326811) (lf 5829873772398985314328) (lf 122606352326811) (lf 122606352326811)) (node (lf 2023575) (lf 1135032463845720164) (lf 2023575) (lf 2023575)) (node (lf 134155989721314) (lf 8191147077034557440008) (lf 134155989721314) (lf 134155989721314)) (lf 3318163)) (node (node (lf 55528894341157) (lf 8486276978811053899804) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472861) (lf 738665113665699848) (lf 139101174472861) (lf 139101174472861)) (node (lf 7181475885) (lf 1044957166320730124) (lf 7181475885) (lf 7181475885)) (lf 3178821))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 95119098552483) (lf 900815593455075356) (lf 95119098552483) (lf 95119098552483)) (node (lf 7084401006900703232156) (lf 846775145363636232) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8389435437) (lf 1153052355081388044) (lf 8389435437) (lf 8389435437))) (node (node (lf 7379454317793297612932) (lf 3441023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12550791341) (lf 9297996775047603634216) (lf 12550791341) (lf 12550791341)) (node (lf 1630279) (lf 1112516661644951578) (lf 1630279) (lf 1630279)) (node (lf 9224480056518695862450) (lf 6936714450018637217824) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429659287) (lf 1135001673762045996) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849709) (lf 1135017068938100782) (lf 132503030849709) (lf 132503030849709)) (node (lf 778331) (lf 1044943972181000243) (lf 778331) (lf 778331)) (node (lf 141304358985967) (lf 9445732873716808532038) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 122608365609119) (lf 7084261376612771282968) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362543145) (lf 1144046260170244208) (lf 4362543145) (lf 4362543145)) (node (lf 134155989721252) (lf 8560136001704948105224) (lf 134155989721252) (lf 134155989721252)) (lf 3211529))) (node (node (node (lf 2483101701) (lf 3277145) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855876) (lf 116561655595036) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341855) (lf 98416625664012) (lf 8523341855) (lf 8523341855)) (node (lf 132507192058031) (lf 7305649321597894688782) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87420906365063) (lf 1080947483117223960) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879686309) (lf 8855464068462118993960) (lf 11879686309) (lf 11879686309)) (node (lf 128106595147913) (lf 1044923082466983968) (lf 128106595147913) (lf 128106595147913)) (node (lf 9298276040562678857908) (lf 9445579730438756728864) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10805780617) (lf 109964048859200) (lf 10805780617) (lf 10805780617)) (node (lf 8855301943827497320592) (lf 1135023666813173818) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 69825364418591) (lf 1153049056546578536) (lf 69825364418591) (lf 69825364418591)) (lf 70927023808625)) (node (node (lf 35736342749213) (lf 1008916277895102488) (lf 35736342749213) (lf 35736342749213)) (node (lf 1531963) (lf 1144046260975550576) (lf 1531963) (lf 1531963)) (node (lf 62129454243941) (lf 999877188910170124) (lf 62129454243941) (lf 62129454243941)) (lf 3195163))) (node (node (node (lf 4765048839) (lf 3539303) (lf 4765048839) (lf 4765048839)) (node (lf 26940786647049) (lf 9150593952646429409308) (lf 26940786647049) (lf 26940786647049)) (node (lf 35737953509409) (lf 122057803939852) (lf 35737953509409) (lf 35737953509409)) (node (lf 7584161841) (lf 9445624756539425865742) (lf 7584161841) (lf 7584161841))) (node (node (lf 10805715081) (lf 756691608480841758) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 9150422824656682041388) (lf 16040468655) (lf 16040468655)) (node (lf 1974497) (lf 891802894159364132) (lf 1974497) (lf 1974497)) (node (lf 136905641238713) (lf 8191201135623248773156) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 102265185853586) (lf 123159530569824) (lf 102265185853586) (lf 102265185853586)) (node (lf 103916265447589) (lf 9150666030031676768320) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510338081) (lf 6493893499862860808200) (lf 6510338081) (lf 6510338081)) (lf 116061638510497148122693696)) (node (node (lf 123705863954589) (lf 8855473066865280729112) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570860085) (lf 9298194966416557129828) (lf 68723570860085) (lf 68723570860085)) (node (lf 128108608659625) (lf 891800691847462924) (lf 128108608659625) (lf 128108608659625)) (lf 3457327))) (node (node (node (lf 1188972293469052934) (lf 3482023) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 97318121808009) (lf 900825489194090526) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197728433) (lf 1044933529370951694) (lf 141300197728433) (lf 141300197728433)) (node (lf 111830139851395718072385586) (lf 9445471640749164757018) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12147957893) (lf 116559508013096) (lf 12147957893) (lf 12147957893)) (node (lf 35737416622125) (lf 1135023665873649708) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976631447) (lf 1044933531652653104) (lf 122609976631447) (lf 122609976631447)) (node (lf 8658067517) (lf 8781496952580097933360) (lf 8658067517) (lf 8658067517))) (node (node (lf 12684894365) (lf 1080989264559079524) (lf 12684894365) (lf 12684894365)) (node (lf 1515687) (lf 1117010368754810966) (lf 1515687) (lf 1515687)) (node (lf 15504023779) (lf 8560009900915381501960) (lf 15504023779) (lf 15504023779)) (lf 141303956119745)) (node (node (lf 8265006124671624773776) (lf 8412471988117571960860) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139101174472891) (lf 135798812934152) (lf 139101174472891) (lf 139101174472891)) (node (lf 9150666052579048063176) (lf 1071953475719790604) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440955)))) (node (node (node (node (lf 286727) (lf 3260743) (lf 286727) (lf 286727)) (node (lf 99517413531813) (lf 900822190524940316) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298010295745849426076) (lf 999897532694511624) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1639378441198141484) (lf 7305604285601620901902) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 122891) (lf 3211649) (lf 122891) (lf 122891)) (node (lf 12483674284) (lf 1026930677478359080) (lf 12483674284) (lf 12483674284)) (node (lf 1468229559387742214) (lf 738678307805233184) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 8389566517) (lf 8781388857392947822624) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429708439) (lf 1008901983707070510) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783057) (lf 900825490670485556) (lf 106114751783057) (lf 106114751783057)) (node (lf 8389353501) (lf 1071965570347876403) (lf 8389353501) (lf 8389353501)) (node (lf 140204578824415) (lf 8781695136252470034526) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122606218076303) (lf 8412471985918548705304) (lf 122606218076303) (lf 122606218076303)) (node (lf 8120639513) (lf 1008923978503028822) (lf 8120639513) (lf 8120639513)) (node (lf 108203214755541699262988326) (lf 8560289124092278980616) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3195149))) (node (node (node (lf 303109) (lf 3277149) (lf 303109) (lf 303109)) (node (lf 6912598055) (lf 1080973872201596956) (lf 6912598055) (lf 6912598055)) (node (lf 17114341567) (lf 87968916439052) (lf 17114341567) (lf 17114341567)) (node (lf 131957436235950) (lf 9445471634152094990350) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 783713206245908614) (lf 774704907478728732) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 103365905588388) (lf 8855473075661373751336) (lf 103365905588388) (lf 103365905588388)) (node (lf 876623) (lf 1071944680231256096) (lf 876623) (lf 876623)) (node (lf 974951) (lf 8781650066171335786528) (lf 974951) (lf 974951))) (node (node (lf 828750302635278472) (lf 1080969473349779520) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 434227) (lf 963880284305670208) (lf 434227) (lf 434227)) (node (lf 140202833862871) (lf 639585914816921608) (lf 140202833862871) (lf 140202833862871)) (lf 70927023743041)) (node (node (lf 53330676293663) (lf 1144024266716463128) (lf 53330676293663) (lf 53330676293663)) (node (lf 105016045559963) (lf 9372026971011221946454) (lf 105016045559963) (lf 105016045559963)) (node (lf 62129454243881) (lf 720660604922314764) (lf 62129454243881) (lf 62129454243881)) (lf 3211553))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061833) (lf 9150611967044938924060) (lf 31339370061833) (lf 31339370061833)) (node (lf 96718788228421268288176160) (lf 130849266098188) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 141303419363561) (lf 8781695092272004923406) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1237139) (lf 116558836924446) (lf 1237139) (lf 1237139)) (node (lf 131404458762415) (lf 9298023798844391161900) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101141137) (lf 1112511164757819428) (lf 15101141137) (lf 15101141137)) (node (lf 1153058410315284664) (lf 8560181053094384680996) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214830107) (lf 136353670103160) (lf 2214830107) (lf 2214830107)) (node (lf 12685058213) (lf 9372062987713613070400) (lf 12685058213) (lf 12685058213)) (node (lf 1056865) (lf 8559928836122088685576) (lf 1056865) (lf 1056865)) (lf 141304359002305)) (node (node (lf 106113677910161) (lf 7084261378811794538524) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738221977645) (lf 9298276031209849946212) (lf 35738221977645) (lf 35738221977645)) (node (lf 136904835915945) (lf 1153009474127265804) (lf 136904835915945) (lf 136904835915945)) (lf 3244337))) (node (node (node (lf 110510650499207) (lf 3252619) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447385737) (lf 1035937876062027806) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197695649) (lf 1153019920428040206) (lf 141300197695649) (lf 141300197695649)) (node (lf 2007251) (lf 8560081968405024210970) (lf 2007251) (lf 2007251))) (node (node (lf 14295474309) (lf 1035920282936459304) (lf 14295474309) (lf 14295474309)) (node (lf 62126769446959) (lf 9150611975841031946284) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553951382) (lf 1112519961656279088) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224768189) (lf 8781541988576371720240) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 52229017165851) (lf 1117019161089736806) (lf 52229017165851) (lf 52229017165851)) (node (lf 1466535) (lf 1080987069293920352) (lf 1466535) (lf 1466535)) (node (lf 1876069) (lf 7305649318299359805448) (lf 1876069) (lf 1876069)) (lf 9482770506747171569856)) (node (node (lf 11208532131) (lf 9297915703657241051164) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021037) (lf 1112467182413004808) (lf 139100906021037) (lf 139100906021037)) (node (lf 9150666052579047833768) (lf 1044938474622779404) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3309885)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 125905424130181) (lf 9150422815860589019164) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592303) (lf 1071931485487259656) (lf 4362592303) (lf 4362592303)) (node (lf 62129856897071) (lf 9445426598155821203470) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1206988891270258698) (lf 131955623329803) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 33538393350181) (lf 1144024267790204968) (lf 33538393350181) (lf 33538393350181)) (node (lf 127008023044231) (lf 846775146974248992) (lf 127008023044231) (lf 127008023044231)) (node (lf 16712114389) (lf 8191147090228696973344) (lf 16712114389) (lf 16712114389))) (node (node (lf 18143619768329) (lf 1008905282241953844) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751766673) (lf 1144024268595511348) (lf 106114751766673) (lf 106114751766673)) (node (lf 1567320846489042972) (lf 1044957171353976926) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 9445881521099733975230)) (node (node (lf 7010483411371519295630) (lf 900814493674995736) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16711622837) (lf 1117015867118256224) (lf 16711622837) (lf 16711622837)) (node (lf 131407277777063) (lf 9445777875628221857800) (lf 131407277777063) (lf 131407277777063)) (lf 3326221))) (node (node (node (lf 1105927) (lf 3211615) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 1026937273742819356) (lf 15503532199) (lf 15503532199)) (node (lf 12819226783) (lf 96760446189580) (lf 12819226783) (lf 12819226783)) (node (lf 1974385) (lf 8781442890692871716878) (lf 1974385) (lf 1974385))) (node (node (lf 95668115988614) (lf 109961632940060) (lf 95668115988614) (lf 95668115988614)) (node (lf 61027123585039) (lf 9150666016837537234984) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449731143) (lf 792723697793630244) (lf 7449731143) (lf 7449731143)) (node (lf 2023639) (lf 9445804910420125663264) (lf 2023639) (lf 2023639))) (node (node (lf 85232590831888008332066826) (lf 14228717712) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1482931) (lf 1080973874617516096) (lf 1482931) (lf 1482931)) (node (lf 139653010940118) (lf 792708304429219848) (lf 139653010940118) (lf 139653010940118)) (lf 70926889590849)) (node (node (lf 53330676293657) (lf 1144030863786229784) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325083) (lf 9150666047623862812768) (lf 12819325083) (lf 12819325083)) (node (lf 66527500738601) (lf 891797393312530444) (lf 66527500738601) (lf 66527500738601)) (lf 3178789))) (node (node (node (lf 13355901063) (lf 3342701) (lf 13355901063) (lf 13355901063)) (node (lf 89464347826477860678582280) (lf 9150666010240467468316) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 141300197744829) (lf 140749501890572) (lf 141300197744829) (lf 141300197744829)) (node (lf 141303419363505) (lf 6493974574551758274586) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14161207443) (lf 1116979578671136798) (lf 14161207443) (lf 14161207443)) (node (lf 12819226767) (lf 1080973873275338796) (lf 12819226767) (lf 12819226767)) (node (lf 1522266157846519826) (lf 1071955128611618852) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 8389615675) (lf 8781650068370359042084) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537319477261) (lf 1080981567977685078) (lf 33537319477261) (lf 33537319477261)) (node (lf 516153) (lf 125358554284132) (lf 516153) (lf 516153)) (node (lf 17248821471) (lf 6493947543058389352456) (lf 17248821471) (lf 17248821471)) (lf 141304358904001)) (node (node (lf 106113677893777) (lf 9371657643955939688476) (lf 106113677893777) (lf 106113677893777)) (node (lf 68723570810925) (lf 9372081028500401651824) (lf 68723570810925) (lf 68723570810925)) (node (lf 132506789388457) (lf 999889283538255884) (lf 132506789388457) (lf 132506789388457)) (lf 3375413))) (node (node (node (lf 92919001325701) (lf 3449251) (lf 92919001325701) (lf 92919001325701)) (node (lf 128105521160329) (lf 8855446048566051340318) (lf 128105521160329) (lf 128105521160329)) (node (lf 9445602264933595545760) (lf 846761396367941658) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2023635) (lf 8191201130125690634266) (lf 2023635) (lf 2023635))) (node (node (lf 954862087519273106) (lf 1144006673993547816) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 62126769446953) (lf 900818893197967406) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967255) (lf 1044938474622779443) (lf 8120967255) (lf 8120967255)) (node (lf 140754468946108) (lf 9445732861622180626480) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 88521357615255) (lf 1135043455203901560) (lf 88521357615255) (lf 88521357615255)) (node (lf 2023615) (lf 1035953272043389028) (lf 2023615) (lf 2023615)) (node (lf 827429) (lf 9445471630853560107016) (lf 827429) (lf 827429)) (lf 3162371)) (node (node (lf 1859747) (lf 900814493943431196) (lf 1859747) (lf 1859747)) (node (lf 139101174472885) (lf 1112477078017802248) (lf 139101174472885) (lf 139101174472885)) (node (lf 8389533803) (lf 1044943972181000204) (lf 8389533803) (lf 8389533803)) (lf 3440961)))) (node (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855906) (lf 8855301932278463594524) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341791) (lf 78068748238860) (lf 4228341791) (lf 4228341791)) (node (lf 110621361578709332567834702) (lf 8560009904213916385294) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 9961593097067773902854) (lf 864774701003046936) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3288702989) (lf 1135023665605214248) (lf 3288702989) (lf 3288702989)) (node (lf 1035945575462789254) (lf 1112497970349654048) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16980549813) (lf 7305757417884556427296) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410057) (lf 1008908580776837178) (lf 3825410057) (lf 3825410057)) (node (lf 132504104607889) (lf 116561655840826) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332690034719) (lf 1071984266676387944) (lf 53332690034719) (lf 53332690034719)) (lf 70927023841401)) (node (node (lf 8191210140627843072142) (lf 900825488791437336) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12416524441) (lf 1080990368634110054) (lf 12416524441) (lf 12416524441)) (node (lf 9076843046387410583718) (lf 738668406630367244) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260687))) (node (node (node (lf 4764803079) (lf 3342687) (lf 4764803079) (lf 4764803079)) (node (lf 15503581351) (lf 8265105201110486532124) (lf 15503581351) (lf 15503581351)) (node (lf 35738356162593) (lf 103366105989132) (lf 35738356162593) (lf 35738356162593)) (node (lf 70926084202601) (lf 8781496933888400261134) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 97317584773263) (lf 1080949682140479516) (lf 97317584773263) (lf 97317584773263)) (node (lf 11142328850567594819598) (lf 7084360466799689891884) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449731087) (lf 846775147242684452) (lf 7449731087) (lf 7449731087)) (node (lf 8121032761) (lf 8560081973902582349860) (lf 8121032761) (lf 8121032761))) (node (node (lf 837756402579759250) (lf 126457260146790) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482805) (lf 8855446067257749012544) (lf 1482805) (lf 1482805)) (node (lf 139652943757470) (lf 1044909887320064008) (lf 139652943757470) (lf 139652943757470)) (lf 70926621089889)) (node (node (lf 10625756967207516225560) (lf 9371954879332323426328) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738222026805) (lf 9372063005305799114848) (lf 35738222026805) (lf 35738222026805)) (node (lf 13282196226605860028456) (lf 1153006175592333324) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3375401))) (node (node (node (lf 9740061028098481635332) (lf 3260783) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318121824393) (lf 9372062967922403770396) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171377) (lf 806234502782550030) (lf 106115557171377) (lf 106115557171377)) (node (lf 16175145137) (lf 6936714446720102334490) (lf 16175145137) (lf 16175145137))) (node (node (lf 14295474323) (lf 783718703803252776) (lf 14295474323) (lf 14295474323)) (node (lf 131404458745999) (lf 1008922876307046444) (lf 131404458745999) (lf 131404458745999)) (node (lf 16376307922) (lf 891811144321777712) (lf 16376307922) (lf 16376307922)) (node (lf 17114816699) (lf 9445804912619148918820) (lf 17114816699) (lf 17114816699))) (node (node (lf 10478020867438799962124) (lf 1117015862554853472) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 516119) (lf 139652205445246) (lf 516119) (lf 516119)) (node (lf 140752589668512) (lf 6051252706886319079432) (lf 140752589668512) (lf 140752589668512)) (lf 141304224751809)) (node (node (lf 123708011454617) (lf 7084306414808068325404) (lf 123708011454617) (lf 123708011454617)) (node (lf 95509714816837451367415836) (lf 135805658841139) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 136905372803273) (lf 846773490995822604) (lf 136905372803273) (lf 136905372803273)) (lf 3424567))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118005452542083208) (lf 8412490009113151242280) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 2654308) (lf 1112497969947000858) (lf 2654308) (lf 2654308)) (node (lf 2056371) (lf 8191246166121964421146) (lf 2056371) (lf 2056371))) (node (node (lf 2080579607) (lf 1008900884195442732) (lf 2080579607) (lf 2080579607)) (node (lf 11216124835161333678124) (lf 1026930677881012270) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 189124053827670) (lf 1071960077420576828) (lf 189124053827670) (lf 189124053827670)) (node (lf 70927023726687) (lf 8781695117560772362300) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88521357582479) (lf 6641530511643681980440) (lf 88521357582479) (lf 88521357582479)) (node (lf 9076653869361316282518) (lf 1080990367828803686) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1099005867797004452) (lf 8560081958509419560968) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3449251)) (node (node (lf 88253503491431971867082756) (lf 9150359765465805717532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103915996946589) (lf 1112479277041090568) (lf 103915996946589) (lf 103915996946589)) (node (lf 8389484589) (lf 1071978764487606284) (lf 8389484589) (lf 8389484589)) (lf 3195205))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 99517145063587) (lf 8855220867485170778140) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808194401697964) (lf 846751504722788360) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1639378441600843876) (lf 6051225688587089690638) (lf 1639378441600843876) (lf 1639378441600843876))) (node (node (lf 7379454317793767399558) (lf 3473791) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12550791331) (lf 900825489865179176) (lf 12550791331) (lf 12550791331)) (node (lf 1468229559387799623) (lf 1071941381091909658) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 8389599349) (lf 7305649331493499338784) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546515) (lf 1144008873016803372) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783081) (lf 1144024268192858158) (lf 106114751783081) (lf 106114751783081)) (node (lf 745499) (lf 1044943977214443590) (lf 745499) (lf 745499)) (node (lf 141304358887647) (lf 8781695123058330501190) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 87421577519247) (lf 900806797093486616) (lf 87421577519247) (lf 87421577519247)) (node (lf 8120705081) (lf 1135043458961997944) (lf 8120705081) (lf 8120705081)) (node (lf 1892455) (lf 8781496930589865377800) (lf 1892455) (lf 1892455)) (lf 3227913))) (node (node (node (lf 73733) (lf 3178845) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 963880281889751068) (lf 1368103) (lf 1368103)) (node (lf 12953575611) (lf 135800021008396) (lf 12953575611) (lf 12953575611)) (node (lf 140203907735727) (lf 8191093037137563779086) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96216999387271) (lf 1116976280136253464) (lf 96216999387271) (lf 96216999387271)) (node (lf 12685025453) (lf 9150611973642008690728) (lf 12685025453) (lf 12685025453)) (node (lf 15638012041) (lf 1112516662047604768) (lf 15638012041) (lf 15638012041)) (node (lf 2023543) (lf 8560181050895361425440) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 116561118625856) (lf 12416458905) (lf 12416458905)) (node (lf 8855301943827497287824) (lf 8486529196882861523002) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 105785658228184424664186958) (lf 1153057309863182440) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023808609)) (node (node (lf 53328528793629) (lf 1080973871933161496) (lf 53328528793629) (lf 53328528793629)) (node (lf 11585104751533025091634) (lf 1135043459767304312) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 66527500755045) (lf 1044913185854963724) (lf 66527500755045) (lf 66527500755045)) (lf 3490077))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128485) (lf 9298167905236374257692) (lf 57727649128485) (lf 57727649128485)) (node (lf 70922862469153) (lf 135804584968204) (lf 70922862469153) (lf 70922862469153)) (node (lf 8657969201) (lf 8560289127390813863950) (lf 8657969201) (lf 8657969201))) (node (node (lf 11879456905) (lf 774706006990356510) (lf 11879456905) (lf 11879456905)) (node (lf 97318524477583) (lf 9297996777246626889772) (lf 97318524477583) (lf 97318524477583)) (node (lf 1843345) (lf 999889283538378788) (lf 1843345) (lf 1843345)) (node (lf 141303956185273) (lf 8560136017098110894116) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1286173) (lf 125358553825380) (lf 1286173) (lf 1286173)) (node (lf 12685090997) (lf 9298239982621621616704) (lf 12685090997) (lf 12685090997)) (node (lf 8657838175) (lf 6936615357632695353352) (lf 8657838175) (lf 8657838175)) (lf 141304359002361)) (node (node (lf 88521357598865) (lf 9372026936926361485336) (lf 88521357598865) (lf 88521357598865)) (node (lf 33539064438813) (lf 9371981942711529554020) (lf 33539064438813) (lf 33539064438813)) (node (lf 132506789404873) (lf 999887084514967564) (lf 132506789404873) (lf 132506789404873)) (lf 3522863))) (node (node (node (lf 1188972293469052932) (lf 3539313) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 128104984289445) (lf 8265006123018195828766) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197728417) (lf 1112516660839645198) (lf 141300197728417) (lf 141300197728417)) (node (lf 2023669) (lf 6936768489915630878746) (lf 2023669) (lf 2023669))) (node (node (lf 14295441541) (lf 963862688898400296) (lf 14295441541) (lf 14295441541)) (node (lf 62125695688749) (lf 1144030865128407084) (lf 62125695688749) (lf 62125695688749)) (node (lf 118211661586583) (lf 1112516663121346608) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658067517) (lf 9445579739234849751088) (lf 8658067517) (lf 8658067517))) (node (node (lf 103364831715482) (lf 1117018061578109028) (lf 103364831715482) (lf 103364831715482)) (node (lf 1515671) (lf 1144031966519083094) (lf 1515671) (lf 1515671)) (node (lf 15369789603) (lf 8781370829800298774536) (lf 15369789603) (lf 15369789603)) (lf 141303419248833)) (node (node (lf 8265006124671624741008) (lf 8486258964412544385052) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 103916399665325) (lf 639585917299965960) (lf 103916399665325) (lf 103916399665325)) (node (lf 9150666052579048063144) (lf 1153018270220419084) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522875)))) (node (node (node (node (lf 286731) (lf 3293511) (lf 286731) (lf 286731)) (node (lf 95119098552453) (lf 954865386053386268) (lf 95119098552453) (lf 95119098552453)) (node (lf 9298023808193998979228) (lf 999873892053663752) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1639378441600794668) (lf 8191048001141289992206) (lf 1639378441600794668) (lf 1639378441600794668))) (node (node (lf 221195) (lf 116558701756427) (lf 221195) (lf 221195)) (node (lf 12483657890) (lf 1080973873006903336) (lf 12483657890) (lf 12483657890)) (node (lf 12027736550504854511622) (lf 1112479278651703328) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7852564533) (lf 9445471644047699640352) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429642887) (lf 1080959577745129518) (lf 14429642887) (lf 14429642887)) (node (lf 132504104607919) (lf 9298023803242437673012) (lf 132504104607919) (lf 132504104607919)) (node (lf 8389402653) (lf 1071965574978715718) (lf 8389402653) (lf 8389402653)) (node (lf 140203773386943) (lf 9445777922907221852254) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122608365592731) (lf 8486258962213521129496) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953526453) (lf 1117010369560117334) (lf 12953526453) (lf 12953526453)) (node (lf 131407277777123) (lf 8781650052977196253192) (lf 131407277777123) (lf 131407277777123)) (lf 3244301))) (node (node (node (lf 1122437) (lf 3293533) (lf 1122437) (lf 1122437)) (node (lf 11342766243) (lf 1117002669220626460) (lf 11342766243) (lf 11342766243)) (node (lf 12819325103) (lf 135800423710732) (lf 12819325103) (lf 12819325103)) (node (lf 139654084812974) (lf 6936768483318561112078) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 86871083442310) (lf 783712106733486108) (lf 86871083442310) (lf 86871083442310)) (node (lf 1433647) (lf 9150620980841263448104) (lf 1433647) (lf 1433647)) (node (lf 876635) (lf 1112519960582537248) (lf 876635) (lf 876635)) (node (lf 2040055) (lf 9445732852826087604256) (lf 2040055) (lf 2040055))) (node (node (lf 1269787) (lf 1116998270368809024) (lf 1269787) (lf 1269787)) (node (lf 483379) (lf 1008916280579457088) (lf 483379) (lf 483379)) (node (lf 123710025162911) (lf 693629111150673928) (lf 123710025162911) (lf 123710025162911)) (lf 70927023611969)) (node (node (lf 35736342732825) (lf 963886878691082264) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685107355) (lf 8855464099248444571744) (lf 12685107355) (lf 12685107355)) (node (lf 66527500754985) (lf 738675003700232204) (lf 66527500754985) (lf 66527500754985)) (lf 3277089))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128457) (lf 9298185919634883772444) (lf 57727649128457) (lf 57727649128457)) (node (lf 96718788228420168508112928) (lf 130853897093132) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 16175194345) (lf 9445777878926756741134) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269907) (lf 963857191340261406) (lf 1269907) (lf 1269907)) (node (lf 131403519221903) (lf 116561655726124) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174882961) (lf 1044933530847346724) (lf 16174882961) (lf 16174882961)) (node (lf 1121531563521933496) (lf 8781541981979301953572) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 33537051025421) (lf 138552693358716) (lf 33537051025421) (lf 33537051025421)) (node (lf 16443220149) (lf 9372081002112122585152) (lf 16443220149) (lf 16443220149)) (node (lf 794657) (lf 8781289765007005958152) (lf 794657) (lf 794657)) (lf 141304358969585)) (node (node (lf 123708011454623) (lf 7895918118056491204636) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738221977629) (lf 9150666050922397696102) (lf 35738221977629) (lf 35738221977629)) (node (lf 128108608430249) (lf 792723697592205324) (lf 128108608430249) (lf 128108608430249)) (lf 3260721))) (node (node (node (lf 92919001325703) (lf 3375481) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716705222793) (lf 1080973872335814686) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197630113) (lf 738675004706947098) (lf 141300197630113) (lf 141300197630113)) (node (lf 2007219) (lf 8781442897289941483546) (lf 2007219) (lf 2007219))) (node (node (lf 14295670941) (lf 1080956279210246184) (lf 14295670941) (lf 14295670941)) (node (lf 35737416605737) (lf 9298185928430976794668) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108003719927611542) (lf 1153019922709741616) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224719037) (lf 9445624775231123537968) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 52229017165839) (lf 1117024658647875696) (lf 52229017165839) (lf 52229017165839)) (node (lf 1466519) (lf 1117015866312949856) (lf 1466519) (lf 1466519)) (node (lf 860261) (lf 8191093033839028895752) (lf 860261) (lf 860261)) (lf 9482770506746634698944)) (node (node (lf 1351843) (lf 6420241642551826022428) (lf 1351843) (lf 1351843)) (node (lf 139100906021021) (lf 693629112828510216) (lf 139100906021021) (lf 139100906021021)) (node (lf 9150666052578913616040) (lf 1071960072789655564) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 9297996768450533867548) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 1071955126732570632) (lf 4362592287) (lf 4362592287)) (node (lf 69826572574767) (lf 6051252710184853962766) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9887652997285959254020) (lf 1080987063388209163) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26941055082509) (lf 963886879764824104) (lf 26941055082509) (lf 26941055082509)) (node (lf 126458200129735) (lf 846764698862321696) (lf 126458200129735) (lf 126458200129735)) (node (lf 16712114357) (lf 8560081971703559094304) (lf 16712114357) (lf 16712114357))) (node (node (lf 1677910025) (lf 1026919680751468596) (lf 1677910025) (lf 1677910025)) (node (lf 132504104607917) (lf 8855446060660679245876) (lf 132504104607917) (lf 132504104607917)) (node (lf 191323345469468) (lf 1071978764487606323) (lf 191323345469468) (lf 191323345469468)) (lf 9445881518900173848766)) (node (node (lf 8191075032088930599054) (lf 954857689203441688) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953526441) (lf 1135030265627770976) (lf 12953526441) (lf 12953526441)) (node (lf 128108608413863) (lf 9445804897225986129928) (lf 128108608413863) (lf 128108608413863)) (lf 3162383))) (node (node (node (lf 1006706695) (lf 3244383) (lf 1006706695) (lf 1006706695)) (node (lf 11745419427) (lf 1080980469271363612) (lf 11745419427) (lf 11745419427)) (node (lf 17114325167) (lf 98418102239244) (lf 17114325167) (lf 17114325167)) (node (lf 7584211049) (lf 9445525677347623534606) (lf 7584211049) (lf 7584211049))) (node (node (lf 88520417992841) (lf 116558702706716) (lf 88520417992841) (lf 88520417992841)) (node (lf 11142112670088899641358) (lf 900815594528817196) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5302181903) (lf 806241101328810020) (lf 5302181903) (lf 5302181903)) (node (lf 2039929) (lf 6936768495413189017636) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897477251082) (lf 117661167124566) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1532083) (lf 1117002671636545600) (lf 1532083) (lf 1532083)) (node (lf 123160269340830) (lf 846751500762972168) (lf 123160269340830) (lf 123160269340830)) (lf 70926889525345)) (node (node (lf 10625612834976808796184) (lf 8855401009271242670104) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 16845856923) (lf 9298240000213807661152) (lf 16845856923) (lf 16845856923)) (node (lf 66528037642281) (lf 999883785980035084) (lf 66528037642281) (lf 66528037642281)) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3162479) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824421) (lf 9298239962830412316700) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691323553) (lf 140754065293324) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175194289) (lf 6936696432321592819738) (lf 16175194289) (lf 16175194289))) (node (node (lf 10537345171) (lf 1134993977180651550) (lf 10537345171) (lf 10537345171)) (node (lf 16040583343) (lf 1117002670294368300) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 1112519960850972708) (lf 14430150867) (lf 14430150867)) (node (lf 8523833403) (lf 9445732855025110859812) (lf 8523833403) (lf 8523833403))) (node (node (lf 2214830093) (lf 1144031962760986710) (lf 2214830093) (lf 2214830093)) (node (lf 466983) (lf 131955624050800) (lf 466983) (lf 466983)) (node (lf 15101321377) (lf 6936669400828223897608) (lf 15101321377) (lf 15101321377)) (lf 141304358772929)) (node (node (lf 123705863938193) (lf 6346436651858344083484) (lf 123705863938193) (lf 123705863938193)) (node (lf 68723570745373) (lf 9372081032898448162936) (lf 68723570745373) (lf 68723570745373)) (node (lf 136904835899593) (lf 1044925280483049484) (lf 136904835899593) (lf 136904835899593)) (lf 3391797))) (node (node (node (lf 110511187370117) (lf 3473785) (lf 110511187370117) (lf 110511187370117)) (node (lf 6789194545579406164104) (lf 9371954882630858309662) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602264933595480224) (lf 846761400327438362) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2023603) (lf 8560136011600552755226) (lf 2023603) (lf 2023603))) (node (node (lf 954862087250788484) (lf 864785696119324716) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 11215908654132681343016) (lf 900822191732899886) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6510272537) (lf 1044938475629772860) (lf 6510272537) (lf 6510272537)) (node (lf 139105000128700) (lf 8781695110963702595632) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 88521357615247) (lf 1144050654458658936) (lf 88521357615247) (lf 88521357615247)) (node (lf 1368215) (lf 1080989268317175908) (lf 1368215) (lf 1368215)) (node (lf 128108474425509) (lf 6936768480020026228744) (lf 128108474425509) (lf 128108474425509)) (lf 3227907)) (node (node (lf 1351717) (lf 954857689471877148) (lf 1351717) (lf 1351717)) (node (lf 106115557073053) (lf 738665109102297096) (lf 106115557073053) (lf 106115557073053)) (node (lf 7584178221) (lf 1071965570347876364) (lf 7584178221) (lf 7584178221)) (lf 3522881)))) (node (node (node (node (lf 89070240841860) (lf 3162451) (lf 89070240841860) (lf 89070240841860)) (node (lf 8412490009117514285188) (lf 9150449837458353291292) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341883) (lf 98415820259340) (lf 8523341883) (lf 8523341883)) (node (lf 110620845065368920025317422) (lf 8781370833098833657870) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9961593105863866925062) (lf 109961364504600) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4094009381) (lf 8412724196293774934056) (lf 4094009381) (lf 4094009381)) (node (lf 126458200121478) (lf 1112511164489383968) (lf 126458200121478) (lf 126458200121478)) (node (lf 16443547861) (lf 8191201133424225517600) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805780631) (lf 1026922979286351930) (lf 10805780631) (lf 10805780631)) (node (lf 7084346957107568115856) (lf 1080973874214862906) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 69825498701911) (lf 1112519965414375528) (lf 69825498701911) (lf 69825498701911)) (lf 70927023841393)) (node (node (lf 8191210140077751713934) (lf 8265006119719660945432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16711622825) (lf 1135033564162654310) (lf 16711622825) (lf 16711622825)) (node (lf 9076870068535266164902) (lf 792711602964119564) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293455))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (node (lf 15503515783) (lf 9371909845535072895004) (lf 15503515783) (lf 15503515783)) (node (lf 35738221944865) (lf 135802302988300) (lf 35738221944865) (lf 35738221944865)) (node (lf 62129856913457) (lf 9445579720543152078862) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805715087) (lf 1116978479159509020) (lf 10805715087) (lf 10805715087)) (node (lf 11879702695) (lf 9297969755648862617644) (lf 11879702695) (lf 11879702695)) (node (lf 1843401) (lf 846766897885577252) (lf 1843401) (lf 1843401)) (node (lf 113643749955258445950943288) (lf 8781442902787499622436) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86871888846994) (lf 131954818285680) (lf 86871888846994) (lf 86871888846994)) (node (lf 93091568025198314593337380) (lf 9150593972437638709312) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1843297) (lf 1071931485486940168) (lf 1843297) (lf 1843297)) (lf 70926621089857)) (node (node (lf 10625756967207516209176) (lf 8486529178191163850776) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738222026797) (lf 9372081019704308629600) (lf 35738222026797) (lf 35738222026797)) (node (lf 132506789404901) (lf 738678302235164684) (lf 132506789404901) (lf 132506789404901)) (lf 3457321))) (node (node (node (lf 1188963496369373188) (lf 3285391) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 128104984289447) (lf 9372080982320913285148) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115557171361) (lf 1112479277443743758) (lf 106115557171361) (lf 106115557171361)) (node (lf 17248952497) (lf 7305649328194964455450) (lf 17248952497) (lf 17248952497))) (node (node (lf 10537345157) (lf 810740301567524904) (lf 10537345157) (lf 10537345157)) (node (lf 8781505959783715618958) (lf 1026937274816561196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 1112497971423395888) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 7305757426680649449520) (lf 2072701) (lf 2072701))) (node (node (lf 10805813403) (lf 1135030261064368224) (lf 10805813403) (lf 10805813403)) (node (lf 93696104730989123072213014) (lf 1008923977697722454) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1859683) (lf 6493974564656153624584) (lf 1859683) (lf 1859683)) (lf 141304224686273)) (node (node (lf 7084274890716363292816) (lf 900812294920142876) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557187765) (lf 74770213339144) (lf 106115557187765) (lf 106115557187765)) (node (lf 136905372803241) (lf 891809487940616204) (lf 136905372803241) (lf 136905372803241)) (lf 3473719))) (node (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123400) (lf 8486276985408123666472) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 2654212) (lf 999897533902471194) (lf 2654212) (lf 2654212)) (node (lf 1859795) (lf 9445732849527552720922) (lf 1859795) (lf 1859795))) (node (node (lf 10268893331) (lf 1026915282704957484) (lf 10268893331) (lf 10268893331)) (node (lf 11216124835161333661736) (lf 1035937877135769646) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 189122443132952) (lf 1112519962461585468) (lf 189122443132952) (lf 189122443132952)) (node (lf 115457138711704186634747966) (lf 9445777904215524180028) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122606352326807) (lf 7084252369413516525592) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362543157) (lf 1117019164847833190) (lf 4362543157) (lf 4362543157)) (node (lf 127558718603428) (lf 8781442887394336833544) (lf 127558718603428) (lf 127558718603428)) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 9297933718055750565916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971885) (lf 806241099449761800) (lf 139100905971885) (lf 139100905971885)) (node (lf 8389533797) (lf 1153043558988234764) (lf 8389533797) (lf 8389533797)) (lf 3227973))))) (node (node (node (node (node (lf 90119) (lf 3211591) (lf 90119) (lf 90119)) (node (lf 99517413499043) (lf 9150368772665060474908) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401697948) (lf 891811141637423112) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1639371844128374828) (lf 6493947546356924235790) (lf 1639371844128374828) (lf 1639371844128374828))) (node (node (lf 7379454317793767399556) (lf 3539327) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 102266259734690) (lf 8412580081105698816040) (lf 102266259734690) (lf 102266259734690)) (node (lf 1468220762757849094) (lf 738678303241830432) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 8121131109) (lf 8191093047033168429088) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 864786795630952494) (lf 14429642899) (lf 14429642899)) (node (lf 97318524493969) (lf 7084387492795500675124) (lf 97318524493969) (lf 97318524493969)) (node (lf 6376087579) (lf 1044943973187911750) (lf 6376087579) (lf 6376087579)) (node (lf 141304358887615) (lf 9445777909713082318918) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 122606218076311) (lf 8264852997332330070040) (lf 122606218076311) (lf 122606218076311)) (node (lf 3825541145) (lf 1144050658216755320) (lf 3825541145) (lf 3825541145)) (node (lf 61029942616135) (lf 9445579717244617195528) (lf 61029942616135) (lf 61029942616135)) (lf 3326217))) (node (node (node (lf 2483134469) (lf 3195229) (lf 2483134469) (lf 2483134469)) (node (lf 3154452519) (lf 1008916278163537948) (lf 3154452519) (lf 3154452519)) (node (lf 12953575599) (lf 87964353036300) (lf 12953575599) (lf 12953575599)) (node (lf 140203773452463) (lf 8560027918612425900046) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96217938927759) (lf 711654512695427100) (lf 96217938927759) (lf 96217938927759)) (node (lf 12684992677) (lf 9298185926231953539112) (lf 12684992677) (lf 12684992677)) (node (lf 127556839325832) (lf 1071944679626792992) (lf 127556839325832) (lf 127556839325832)) (node (lf 991351) (lf 8781541979780278698016) (lf 991351) (lf 991351))) (node (node (lf 12416393353) (lf 1008911879311720512) (lf 12416393353) (lf 12416393353)) (node (lf 8855301943827363070096) (lf 9298194943326812946490) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 105784551419033653416149022) (lf 1153052358504087662) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023808577)) (node (node (lf 35736342749209) (lf 1117002668952191000) (lf 35736342749209) (lf 35736342749209)) (node (lf 94905178124558541550665754) (lf 1144052858045317244) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 57731273498665) (lf 1071934784021839884) (lf 57731273498665) (lf 57731273498665)) (lf 3440927))) (node (node (node (lf 10134560903) (lf 3309929) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999397) (lf 9371954881531346681884) (lf 57728185999397) (lf 57728185999397)) (node (lf 96718788228421268288241712) (lf 127555362160652) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70926084153393) (lf 8781650056275731136526) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 11879587985) (lf 864777999537930270) (lf 11879587985) (lf 11879587985)) (node (lf 131403519221927) (lf 900825490133614636) (lf 131403519221927) (lf 131403519221927)) (node (lf 1974417) (lf 999897534573559844) (lf 1974417) (lf 1974417)) (node (lf 1153058410315284712) (lf 8781496945983028166692) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 18143888236557) (lf 126458065453158) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622757) (lf 9372026958916594040896) (lf 12416622757) (lf 12416622757)) (node (lf 6510338081) (lf 7305550239107557474312) (lf 6510338081) (lf 6510338081)) (lf 141304359002353)) (node (node (lf 106113677910169) (lf 9372062965723380514840) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570860077) (lf 9150666049822886068324) (lf 68723570860077) (lf 68723570860077)) (node (lf 132506789404841) (lf 1044923081459761164) (lf 132506789404841) (lf 132506789404841)) (lf 3178801))) (node (node (node (lf 84122371432583) (lf 3506547) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716168319113) (lf 116561655611422) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115288670369) (lf 1071955127135223822) (lf 106115288670369) (lf 106115288670369)) (node (lf 2056437) (lf 7305703371390492999706) (lf 2056437) (lf 2056437))) (node (node (lf 14295670937) (lf 1008898685172187176) (lf 14295670937) (lf 14295670937)) (node (lf 35737416622121) (lf 8855446056262632734764) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976533143) (lf 1071953475719815216) (lf 122609976533143) (lf 122609976533143)) (node (lf 1024117) (lf 8191246178216592326704) (lf 1024117) (lf 1024117))) (node (node (lf 1302559) (lf 1135032460087623780) (lf 1302559) (lf 1302559)) (node (lf 2023609) (lf 1026943873765376096) (lf 2023609) (lf 2023609)) (node (lf 15504007331) (lf 6493992579054663139336) (lf 15504007331) (lf 15504007331)) (lf 9482770506747171700960)) (node (node (lf 8265006124671490523280) (lf 8855193845887406506012) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 139100906021045) (lf 806222407751811080) (lf 139100906021045) (lf 139100906021045)) (node (lf 8855486620552901755048) (lf 891816085010481164) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195197)))) (node (node (node (node (lf 9518673074317735018500) (lf 3342663) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 125905692598437) (lf 8486340029205837201436) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 1044933528968298504) (lf 1564735) (lf 1564735)) (node (lf 1957999) (lf 8559982882616152113166) (lf 1957999) (lf 1957999))) (node (node (lf 1206980094170578948) (lf 123159530176523) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12483674274) (lf 1117002670025932840) (lf 12483674274) (lf 12483674274)) (node (lf 127008023060679) (lf 1112485875721568288) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980582645) (lf 6936768493214165762080) (lf 16980582645) (lf 16980582645))) (node (node (lf 7895918115861830975622) (lf 864790094165835828) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751766697) (lf 963880283500363828) (lf 106114751766697) (lf 106114751766697)) (node (lf 191323345518682) (lf 1112519963132674118) (lf 191323345518682) (lf 191323345518682)) (node (lf 9445881521099734106334) (lf 9445804944504986124382) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122606218043535) (lf 8855193843688383250456) (lf 122606218043535) (lf 122606218043535)) (node (lf 12416622761) (lf 1026943874570682464) (lf 12416622761) (lf 12416622761)) (node (lf 128108608643271) (lf 9445732839631948070920) (lf 128108608643271) (lf 128108608643271)) (lf 3260685))) (node (node (node (lf 11074084997) (lf 3342685) (lf 11074084997) (lf 11074084997)) (node (lf 11745435815) (lf 1135017067730141212) (lf 11745435815) (lf 11745435815)) (node (lf 12819325087) (lf 98417296834572) (lf 12819325087) (lf 12819325087)) (node (lf 1144046262788341934) (lf 8191147080333092323342) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 95667176464518) (lf 810733704497758236) (lf 95667176464518) (lf 95667176464518)) (node (lf 61026184060943) (lf 9298194933431208296488) (lf 61026184060943) (lf 61026184060943)) (node (lf 1486246157188972554) (lf 1153019921635999776) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 2089207) (lf 8781695102167609573408) (lf 2089207) (lf 2089207))) (node (node (lf 32437673631771) (lf 1135012668878323776) (lf 32437673631771) (lf 32437673631771)) (node (lf 417827) (lf 1026930679088971840) (lf 417827) (lf 417827)) (node (lf 140202833862815) (lf 720650709317550088) (lf 140202833862815) (lf 140202833862815)) (lf 70926889590897)) (node (node (lf 53328528777241) (lf 1008922874964869144) (lf 53328528777241) (lf 53328528777241)) (node (lf 16845873339) (lf 9150612004428334268512) (lf 16845873339) (lf 16845873339)) (node (lf 66528037642341) (lf 792718200033984524) (lf 66528037642341) (lf 66528037642341)) (lf 3293473))) (node (node (node (lf 11208351879) (lf 3260781) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999369) (lf 8855473069064303984668) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115691421873) (lf 130849870561292) (lf 106115691421873) (lf 106115691421873)) (node (lf 132507192074417) (lf 9445804900524521013262) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1728659) (lf 1008893187614048286) (lf 1728659) (lf 1728659)) (node (lf 11745419407) (lf 963880282963492908) (lf 11745419407) (lf 11745419407)) (node (lf 16175079569) (lf 1112516662316040228) (lf 16175079569) (lf 16175079569)) (node (lf 1153058410315186360) (lf 9445624768634053771300) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1946378253) (lf 139652204986494) (lf 1946378253) (lf 1946378253)) (node (lf 16443154597) (lf 117661972889686) (lf 16443154597) (lf 16443154597)) (node (lf 8657838113) (lf 5903651732698609958920) (lf 8657838113) (lf 8657838113)) (lf 141304358969569)) (node (node (lf 88521223381137) (lf 8264852999531353325596) (lf 88521223381137) (lf 88521223381137)) (node (lf 68723839311925) (lf 9298276037806919712880) (lf 68723839311925) (lf 68723839311925)) (node (lf 136905372803301) (lf 846766893925957644) (lf 136905372803301) (lf 136905372803301)) (lf 3309873))) (node (node (node (lf 110511187370119) (lf 3408249) (lf 110511187370119) (lf 110511187370119)) (node (lf 128105521225897) (lf 1080980469405581342) (lf 128105521225897) (lf 128105521225897)) (node (lf 7121298999747529801888) (lf 738675009270349850) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2056439) (lf 9445525683944693301274) (lf 2056439) (lf 2056439))) (node (node (lf 810733705035399300) (lf 1116985076229275688) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 62125695672361) (lf 9371972904725949218860) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568553853078) (lf 1153057306105086000) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754468946164) (lf 8560289146082511536176) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 52228882915343) (lf 1135039057157390448) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564839) (lf 1135030264822464608) (lf 1564839) (lf 1564839)) (node (lf 7047258149) (lf 8560027915313891016712) (lf 7047258149) (lf 7047258149)) (lf 9482770504547611443392)) (node (node (lf 15235063971) (lf 6862963500321660567580) (lf 15235063971) (lf 15235063971)) (node (lf 106115557138605) (lf 693629117391912968) (lf 106115557138605) (lf 106115557138605)) (node (lf 909419) (lf 1153024867290284044) (lf 909419) (lf 909419)) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 1204359) (lf 1204359)) (node (lf 125906229436549) (lf 900825489059872796) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523358271) (lf 1112519958971924488) (lf 8523358271) (lf 8523358271)) (node (lf 61030076833839) (lf 6493974567954688507918) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1171471) (lf 756688309945958424) (lf 1171471) (lf 1171471)) (node (lf 3288703013) (lf 1008922876038610984) (lf 3288703013) (lf 3288703013)) (node (lf 117661167575174) (lf 1112492472791433248) (lf 117661167575174) (lf 117661167575174)) (node (lf 16980549861) (lf 8781442900588476366880) (lf 16980549861) (lf 16980549861))) (node (node (lf 31338296188937) (lf 1080962876280012852) (lf 31338296188937) (lf 31338296188937)) (node (lf 106114751733905) (lf 900825491073138746) (lf 106114751733905) (lf 106114751733905)) (node (lf 191323345518620) (lf 1153043562411065438) (lf 191323345518620) (lf 191323345518620)) (lf 9408965512754617893054)) (node (node (lf 8191210140627843104918) (lf 8264916047727113371672) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526425) (lf 1080989269122482276) (lf 12953526425) (lf 12953526425)) (node (lf 131407143297191) (lf 693632409685573644) (lf 131407143297191) (lf 131407143297191)) (lf 3211535))) (node (node (node (lf 1543577607) (lf 3277151) (lf 1543577607) (lf 1543577607)) (node (lf 15503515811) (lf 1117009266290393116) (lf 15503515811) (lf 15503515811)) (node (lf 17114325151) (lf 96765009592332) (lf 17114325151) (lf 17114325151)) (node (lf 8657969263) (lf 8191201123528620867598) (lf 8657969263) (lf 8657969263))) (node (node (lf 97316511015049) (lf 1008892088102420508) (lf 97316511015049) (lf 97316511015049)) (node (lf 11142328850567662002214) (lf 8412499018511429255212) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449862223) (lf 792723702357032996) (lf 7449862223) (lf 7449862223)) (node (lf 8121131113) (lf 7305703376888051138596) (lf 8121131113) (lf 8121131113))) (node (node (lf 85232590957988797898440714) (lf 123158725263456) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466531) (lf 1135017070146060352) (lf 1466531) (lf 1466531)) (node (lf 139653010940062) (lf 891787497707765768) (lf 139653010940062) (lf 139653010940062)) (lf 70926889525313)) (node (node (lf 10625756950164884652056) (lf 8855446045267516456984) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9224227824150620029082) (lf 9372026976508780085344) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13282160193960349040680) (lf 1044919782924828684) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3309861))) (node (node (node (lf 7305658333200028598407) (lf 3211631) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 9372026939125384740892) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744817) (lf 806229005224329230) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248952553) (lf 8560009910810986151962) (lf 17248952553) (lf 17248952553))) (node (node (lf 12147957907) (lf 1144001176435408926) (lf 12147957907) (lf 12147957907)) (node (lf 16040452239) (lf 1135017068803883052) (lf 16040452239) (lf 16040452239)) (node (lf 14295916691) (lf 846775148047990832) (lf 14295916691) (lf 14295916691)) (node (lf 17114833147) (lf 8781695104366632828964) (lf 17114833147) (lf 17114833147))) (node (node (lf 4093911069) (lf 1026943870007279712) (lf 4093911069) (lf 4093911069)) (node (lf 466967) (lf 136353670561912) (lf 466967) (lf 466967)) (node (lf 141302345490593) (lf 8559982879317617229832) (lf 141302345490593) (lf 141302345490593)) (lf 141304224751857)) (node (node (lf 123708011454621) (lf 6420223628153316507676) (lf 123708011454621) (lf 123708011454621)) (node (lf 95507501207548606221221916) (lf 16576307212) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 136904835899561) (lf 1071946878649925644) (lf 136904835899561) (lf 136904835899561)) (lf 3424565))) (node (node (node (lf 92919001391241) (lf 3539321) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118009301034123428) (lf 900814494748737576) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9445602264933327044768) (lf 1112492472388780058) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2056419) (lf 8781496940485470027802) (lf 2056419) (lf 2056419))) (node (node (lf 954862087519223940) (lf 109962706681900) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 91882494649641645491191848) (lf 900825490267832366) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8120885273) (lf 1112516663926652988) (lf 8120885273) (lf 8120885273)) (node (lf 140754468896956) (lf 9445624781828193304636) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 105014166282395) (lf 1144052853481914492) (lf 105014166282395) (lf 105014166282395)) (node (lf 2023591) (lf 1117018065336205412) (lf 2023591) (lf 2023591)) (node (lf 134705812644005) (lf 7305703361494888349704) (lf 134705812644005) (lf 134705812644005)) (lf 3252619)) (node (node (lf 55528357437477) (lf 8264916049926136627228) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472877) (lf 806234502379896840) (lf 139101174472877) (lf 139101174472877)) (node (lf 8389484645) (lf 1153030364848504844) (lf 8389484645) (lf 8389484645)) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3195219) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 9298023790048298139676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228243487) (lf 78073311641612) (lf 4228243487) (lf 4228243487)) (node (lf 110621361578709332567638062) (lf 6493992582353198022670) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 9961593105864873598986) (lf 1008889889079164952) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3020201997) (lf 8855446054063609479208) (lf 3020201997) (lf 3020201997)) (node (lf 15638012103) (lf 1044923081459916832) (lf 15638012103) (lf 15638012103)) (node (lf 16443547829) (lf 8560136014899087638560) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893321) (lf 1116994971833925690) (lf 10268893321) (lf 10268893321)) (node (lf 8855301943827497320616) (lf 1144024268998164538) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332690001951) (lf 1153049056546455603) (lf 53332690001951) (lf 53332690001951)) (lf 70927023841377)) (node (node (lf 1318945) (lf 116561655562264) (lf 1318945) (lf 1318945)) (node (lf 16711622809) (lf 1117024663211278448) (lf 16711622809) (lf 16711622809)) (node (lf 9076870067985174806694) (lf 846754799297871884) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326223))) (node (node (node (lf 4764852231) (lf 3359079) (lf 4764852231) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 8412724189696705167388) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 70922862567473) (lf 108863664209932) (lf 70922862567473) (lf 70922862567473)) (node (lf 70926084202545) (lf 8191246159524894654478) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 11879456911) (lf 1134992877669023772) (lf 11879456911) (lf 11879456911)) (node (lf 12819243183) (lf 7084387488397454164012) (lf 12819243183) (lf 12819243183)) (node (lf 1974473) (lf 1112492473059868708) (lf 1974473) (lf 1974473)) (node (lf 141303956283625) (lf 9445525689442251440164) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 102265185861787) (lf 138551888052348) (lf 102265185861787) (lf 102265185861787)) (node (lf 11363716799950966136882) (lf 9298167925027583557696) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 794719) (lf 1152996279987568648) (lf 794719) (lf 794719)) (lf 70926620958785)) (node (node (lf 88521357631641) (lf 8855464059666025971736) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723839311931) (lf 8855473108646722584676) (lf 68723839311931) (lf 68723839311931)) (node (lf 136904835916005) (lf 792721498568917004) (lf 136904835916005) (lf 136904835916005)) (lf 3359023))) (node (node (node (lf 1188972292462395396) (lf 3309935) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 128104447402121) (lf 900812295054360606) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197728441) (lf 806241099852414990) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153054011731804336) (lf 8560027925209495666714) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12147990681) (lf 837761899331797032) (lf 12147990681) (lf 12147990681)) (node (lf 1450033) (lf 1035944474071318572) (lf 1450033) (lf 1450033)) (node (lf 6376054855) (lf 999897535378866224) (lf 6376054855) (lf 6376054855)) (node (lf 1024123) (lf 8191201142220318539824) (lf 1024123) (lf 1024123))) (node (node (lf 103914654638235) (lf 1144037460319125600) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515699) (lf 1035945575461994582) (lf 1515699) (lf 1515699)) (node (lf 6913040483) (lf 6936696422425988169736) (lf 6913040483) (lf 6913040483)) (lf 141304224555201)) (node (node (lf 8264866511433774596240) (lf 954855490448588828) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557187757) (lf 98415417589768) (lf 106115557187757) (lf 106115557187757)) (node (lf 132506789159081) (lf 999895880608120844) (lf 132506789159081) (lf 132506789159081)) (lf 3522871))) (node (node (node (lf 7379382255801213173892) (lf 3359103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034107016) (lf 900815594260381736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 21744091140) (lf 1112511164086730778) (lf 21744091140) (lf 21744091140)) (node (lf 1859763) (lf 8781695098869074690074) (lf 1859763) (lf 1859763))) (node (node (lf 10671562903) (lf 1080958478233501740) (lf 10671562903) (lf 10671562903)) (node (lf 97318524526761) (lf 1080973873409556526) (lf 97318524526761) (lf 97318524526761)) (node (lf 1549304248956272664) (lf 1153024870713393212) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 115457138711704186634616894) (lf 9445804925813288452156) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 105014166282383) (lf 8264843990133075312664) (lf 105014166282383) (lf 105014166282383)) (node (lf 3825639449) (lf 1117024662405972080) (lf 3825639449) (lf 3825639449)) (node (lf 1099005867797004452) (lf 9445525674049088651272) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3383707)) (node (node (lf 88255274414894044026257412) (lf 9371720694350722990108) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100905971869) (lf 1112485874110955528) (lf 139100905971869) (lf 139100905971869)) (node (lf 7584129069) (lf 1071984262045827084) (lf 7584129069) (lf 7584129069)) (lf 3260741))))))
set_option maxRecDepth 524288 in
private def p32177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x249c392892ca15b153c28950ab866a0eda854c2d70511429e1b2846ea14b19ac33c86f50ecd13b635984eca14710f417d50a18f1621ec3c1909f8232017284ec12303bd426e0f6828ca1331b143b747d18fda1f4284bc347043141ae008906aa12b135434150938d8a0dea848c24d1e99423e00b8142a11b006410e506b80320862823c2d720d5212e425887b208d422e3828651202a416c314817d211308ec22c5087805215b47b250858a9a1442841d083099e132449150839256132c5995081849a41fe08c8062a0fb04640db478583163e62032c86b0f0a018e032800100c541ee1b8846e9f2703fc7c950798f1e1eb40de507783da087a83ac7fb0f5541ce02280b901591e863d088790f5141c600c8286a0df0b5c31647b18fda1ec27e8c6b31fa141b621e81b8a0d70a3c00c80b2a0d311641bd86c50ee1419e15588f4a0cb152c287506383e60a3a80ac557202941863868536a0bf00bc0948267010d417633486770de9416e328827ea0b31a3c37a505783da0a1a82ac1ed04311f9e43d87e6a0a70e5c23750518a82144a827c12300fd413621c82faa09700641475049808a02e405747e990ba1fa23c9c7ed0f250cee19d811101dd1eb642e87aca08f1f2417d501b851e406c145504590f6209a821cf5d0a25410616b86f6a07f055c289503d808a02d4056503b8042024281cc6b30d5e14ea81bc6b30d5e14ca81ac2cf03e20a22819c191086a02ca818c1ed003940be2b68dfea05b0dac33f8598a0571644814c64f0c55409e1338082a04b00942b88249108f211c23f50238176408616680aea03f1b0c341501d8042017a80dc1ed055540660f6828ea02f060429b50158e0a14da375c6eb0dda1a0a7b7c2451edd404e32585910c51404615381ed0439403e8028090a01b0aa418e500b8c124026428882c88b31164235837aa00f0ce419b801ca00b1ed430441fb848607ea801c021049a3db2800c2d7015d1f3e41c87ce9fff03340ba813c9ffb09cc09380829ff705ec0bf837a9ff308a478a4851907221427fbc39b02553fd608384ea8fb31abc21887d88e271abc3894ff3873a09f27f8c6d10d521c7430a86fc9fdf15643b847958f2a21e43c04fed829e36fa40dc81b095d3fae21584709fd30fbc0774f838d5a3e0a7f3c03501221e3402f887f90d61e12367c6ad0d9d218e431887e9fcb1e5c7f1c87b10953d2e3568f4a90fb21f419f4fe1873e3d2a1d3c32d025e0e9a7efc32d074d3f761b2836103253f6e3f78fd9910221fa7ebc37108ed3f367e680909fab1e5c3fdc87b0ff53f4e0148fcf011d3e0e2f08f829fa313542764fcf88fa3f363c987ed10051f8e404886b0f311f5e43987d68fc322043f0477b8fae0e943bd87e29a9f053c6a74fcb83320cfa7e4c6ad0bae1b227e3c6970ddd3e1e21484769e6f10d431547a784a20d7479b87ba82e305c41ae8f870f4d0cfe195833e9f8b1abc36b870e90c7220443647bd90c61ef27e1c7f310e321cc43841998faa21ba0cac19506e206627e0c78b1f7f21ec3d54fbd8d2e15e43fac6770ddd1df63be87f49f77158c2bc484190c621027dcc6ad0d223ecc1b186c89f6f1ab434a83930d913ed61b183610e2219dc2cc4fb38ac6166a43ec7f10fab21f43ea47d98db61c4a3bfc77f0fb20d7241fc881107d3ec633d837a9f5f1b5c341435186660d427d6c6d3074b0cb41d24fab907e22043dd4fa98dae1c4237bc1ed05111bce37b86670de53e9e359810309aa13aa7d2c6ad0d223dda7d1c6990de93de61ae8f370fdd160e3568f788afb1ac411b85670b3111e62be86690b0511d623c836108e93e865a08bb70e7a2eea7cfc36106de09ea7cecb43179e1c845e84f9b82f23e66066813c9f2f1a742bc4f95873609f27c9c397038e04aa7c8c46908ae0dea7c7cf670ada211e40085b70ef31de44234f8d9ec23e2e7b38f89909a1ff643587fc90431fec43d88209f0f21cc3ed4f858d5a3e0e1ce86ce9f030e541cd81e49eff16ec425887b10893df6333867909b51f0e43187c284ff1c14316427984f20d8c13f4f77873a1b324d8cf7713613dee1cf86ce9ef30e7c3664f77935e26b627989ac9eeb08ec2b185989ee71a443634f71821614c421b84eb0cf21c4a7b7c027052a3db60488f6b85f21e2c43d87c89ed30b0c3154f678ada009423f4f6581223d8e3c687778eee1ff423f4f618ada181a7afc78f1ebb21744154f5b8ae611fa7acc573005611fa7abc0230492017a7aac8010f6f20e43db43ab875605dc09d4f53807e3d46157809c8e93009c3a48091811202427a7c02b04863d3601d805e9e971a3c365409d811602727a4c02b048a15c40fe4f47858202ba7a2c019002a3d0e13880809e830e7413a4f3f810201fc79ec39b04ed3cee1cb8476900b21e44024f398c72181a79bc8810fb13cd613180809e670064798c59109313cbe01f809c9e5b09ac04040dd886e1b5c06e4f2b8f123ca643c87949e4f04841bd4f2590f21e823dac85110721e423a4c1fd0f1a0d6e43587b486af0d5c1ad844881bb1abc29787490e25035606a80dd00393c8e358823306f52f3621886db076d2ace1cb81d902552ab65598bcd0b622ab2559c5a30b4e2aca790c5a316fd3c7e11985989e3b0c441554f1b820613aa78cc26f04ba0dea78bc37d0776111a78ac55f0b113c4e101820d0039) (ReplayFast.packedGroup 6 0x473e016807ea39b0e5413b51cb857a0a22350c0ef0d4203c281ec181207947261c78350a38f12cc2c38484a38b1e5c86a8090a38703bc07886a106a144b6091912c8c771ae431d85baa38312248dfc2ad0b0a18aa8dec809105146ee3bc85baa3731e4c40d51b785ae0a3a8dac811106546062599180a3670e4c36551a5a34a43aa07cc4890fc63cba079c0f9002603ca87ec24121f946c60bb9112a35f00841249183222240728d6c0bb1ffa0b3416c817f02f63fec8d5cf1908ce0c928d4c175229d469e14a8f4f234b435c81d493589be24d28d1c25b00f9468601a805ea33f10e40f2519d8ee21dbc8cdc6d70e2d466621886db0e2d21062b1859886bb21041ae5197815a01341bd519589aa13aa8c9c1f30519163625d858ca323093402f911108f9463e2828136a31b140c2884f2782523c9a8afc50322bd462e3c9808ea313121c8c3d18508f946062b89180a30b20143fc51838ae211fa8c0c47f0b0e1fe44028488a2ff10b4855517d8a4e45ee41b880aa2f320143c05177804a45d63fe847ca2e71c1480951718c0e1dde3bb884ca2df012c03f516d8e0a14ca8b5c37b020b0414084801ca2d33ca404d51678dc2191430651658cfa16028b1c5910929458689c87f8a2bf14fc288515d809600728adc6e10c8a18228acc0230486017a8abc4df0f0220142435155904a14428a9d0f100f9163601a8f50867707bc2c642018492016c19d8200a2a311b406081e4a29f05747cc514d8cf213b28a5c2c101614526281881aa28f07ac00e488788da194c19247e58fca221a8a2c609228712b4289459382ba164a8a0c7050ed944fe090825aa27b161424651138062444a89dc85f0c3944e628287daa26f140c40851358b0e1222899c61d2263217c406512d805e44b2897c24100bd44b6131807ca2031154880512b8042023a894c02908f9449e78c8324a24b1644315510f85820c92866c433057a0dea858c0350135427614d903aa05b0474092837a8b1b15d42c685689ffb02ec16680b09ff300d402e4ff5806a02727e9c05120013ed602880b28b270334078423f8b2608fa790c03f1e2f137c2434f15855e3cba4d6c009013522062f782af0c3d096e12d826d06f521ee01f848690f301440564873806a1e24794809c90d7012c88747a780421e9a434c1592139219e33790b090bb0a64866485581123f4a41ec02d1ff920e63558ff890631abc7da482389f226b235ec6ab1e29162e355858a8b131aac2c446a78d4e1af237fc6a90dfd1c0635487008dfb1aa437e4137811a04da09ac08d02691fde2d28f2082670234099409f8116027a19ec32b06790d0619583408133022c04c40a18116028204dc08b01351fb62088f16811f022404740938112024a04ac08901291f963fb87e48f8b1fdc3e2477590e61dd23dcc7ed0f711e7e3f6879e89a721ec269481190f620423d2c83d0f491efe44087be8fd720e43f5481f90ba208a007c86b001d20264358808902b21e440a47db90f21f6a3b9c8790ee5207643c8854903321e4418466390d2198a40bc8670cc5134e40f84d2902b207426944af902e12ba409c815095d204640984ae8fbb206425747db902212ba1aec7dd06b91dd63ed835c801f1dd400747738ee6003a797c4b501163cba7f0c6ad1fc13fc62108ff09f9313647fa4fa98d5e3ea27dcc39d1f9116fe2df8fb89f671ac47d94f718d5e3dc27bdc6ad1ef53dce3568f729eef1ab47bb4f758d623dd2387c6af0e1d1c5e35787168e231abc38846cd8d5a1b32364c6ad0d911b1e35686c68e2b1abc38a46cb8d5a1b2a2cdc6b10b35167e358859e9e3f1ac478f45998d6216622cec6b10b393c6e3598f1a89d31acc27444f18d6613c2275c6b309d513be35984ee8ceb19d48164fa58bae3e92891c0bb22430b0488fc1750161447605d911b80a23d1a88cc61f0a52216e42d883790ba20da88bc2a30ded445635c85baa2270dec092834701dd44463fd8782a17b0a8c10e478b8f1621ec85e510f805e40c2886c4df095e121c409887b100d442e162837a90bf20e442f51098546441e16086f6a20b1bec30f5103828a048c0f3510188ce43c287fc56b21fb07b487dc03104393d96014829f0ae63d9287cc6d9051943de04587830f2e017404d90f58222059c0ef50f1808e43c2879c45505960c92878c04906f51e9e80e805d070e1e9a7d5cfab04a11e1e3f68786810f09c4042c0850022021a877c2c3051143b63748512a1d700ec80e50e9823215340de50e78076427a111c26906f5086e111801504350b6602782d9015d43960c2837aa1c700a47b250e182ca22aa86fc27306f51f7e1ae87f70fbd41663b690590edd437601890768f4721ec3d14fbf86f6013c16780b2904f3efc41350db8bda17ac2b1859ea13b05140a78e0902f24272864c18b2191395672a8dc1029636c272ac155029e3952866c29b219943661268062a1af1e0c86ac87b0f15434e22290d18dc224ba841d083124d433e0109090a19b0a4414b90411b9d2f3619a8bcc905720ac42e87fea19711c40f250c9827a431e00b80aca18b05640a88db4a1871ba430450c185a60dea85fc045005a01f285ec78300b942ee359804d09dd429e21490a7033542e623a88b0876f0cd421783b6a16f133c5a250b582ae05640a88daaa1671ba449750b18cee166c31850af9262)) (q (ReplayFast.packedGroup 6 0x4a7e0148fcd9f9a11f2926c6b10d5e18a28c8c29d1b993f560298498972700c40774b8d819603ba5c5c025232126c623d8fd51e5d208e4d88823171a13d45c94823904613dc5c54fff806203cc078833324993e6e8788082951f2a3c7cd8b750b662dfa7cdc5b10b6a2dda547ca8d151e16bc5454ed189be377a667c15f255106fe6ea81bf24023a224d6c18b20e51eae14d86390c111ea60b38534837f37540df8e5f056f053c42a41bf837e453c0ba81791c4e12e476841bf9baa00a40df87892546024466787ab1cbd06fe6ea8089056e3b442818f291e4a1f6c3d48e27037e453c72f814f02de26b409941bf82ce026c01f80351d9635bc06184a1005a06fa3d4cdd5017a3ffc3d480af016200640b38175051e397c1d18134856f37540148fcf1baa333c15b4ebb9ebe1442667c1452542375215bd2a12546055472f8f9b1d11094612882b70f7e1eea666c03f09111eae14882a125523b123d4c5ef05ae3b5a0dfc10902ce4b247138ebb06de0d8494f81bf04ee02040258ecb096a048c7448dd5022215343d441bfa53e04440848ebb086e0d8496781672592389c6678ccd0f563a240c192bd039206fc7688e5f1baa14fc0a788b68f571eac268853d0c5a375476b84bb0f511eae32e86551db23b5c2a784bb1baa1ea60aa81b70f561ea486a8f292556023a94fc1091d7610bc967904b00fd042608480ff00fd3aee96792c91c4e333c66692d100fe020494f839b1d760dec791822d12120abc76b86310c560a3c3288ed90fb214bc969c54b126d4b4696781672592389c6678ccd003200cc02590f11d9612d404d879721aa049c042826d051e0a241488dd50556024c1d6814f1cbd4b3e6678ccd08664b3c94f804721e2096c0938084a59f10cc15681672592389c6678ccd1d763cf400b803321e202643cb90d5024e02141c78dd50536024c966c14501dd4b2e014926e9e7b01fc040822f1e794b266ea8855029e055472f92b31d114b1e7ae8516a58b1bec29452c390321fe2960c39b04f540168028094a57f05e429a52bd82ee43c494f52bb8dd2145295cc82b0a294ade23e882b0a213ffe0a2814f1ffe397a8d1c123005a11542308467238643c406591a2a56b05d405652b382ea41ca958c021006a3fd404d901d00ba107c07d82e1044e1e9a957c127255b0d1407751a38182468a955c00101354aa61d6814100360a32953c5fb0fb54a9601d8486a547053c950c029011d4a7e03f808101fe096a94ec0cd075a0502387c7150e1e0d8433386caa53717847bb52998c464a5e11d8598a52b0074803823506f54a4e1cf812a85b70b6c948c17f01614a3e251804b1e614a363b7876d0d1e3dda7efc6d51fbd4a2e21290aaa513014405752878da21bf2942c7212507105c2245281882a112293fc139076d414636b87129eb7140c82843878f1a43543fe8f5b070e11fa93ec027053e024293dc001011d49e628185248b6f16dc3bc880ca4ef10dc38b48398fb62124304438780761e0c403805d00be12241c38838a42f485c7cc51ad8c9e46b293ac46d03c949ce0268f90a4e30084937c155011d45a68b48780a4db12bc935cf5d0a1d49a60ae8f9aa4cf1ab42f25265801e1e32931c181015949868af85032425497e23683268f731ee4429525da1ca17bc919525b9fc6181a92ccf290f8d409e0939026a4af16541bd435b8ff611f202dc84d10a621fc1ad87d103fa0bf400581ad00b549563fc9230a4a71e7c40d5251804a12d4858924f9faa11fa914c69f24514936065837aa4970d6c0fe5249a2761f72923c00b00bd3d3e0128f4ea36b46d429352458c863e32921c6d92155490614b9240a43b00ac90e52418bde48dc9024f559eaa07f291fc025247b4214415847ca4771e1c02f5239831e02b2916c01701e93d3e9168f4ea46f21443ee5235807e12d404d52339012204a918c02508f948be842882510523c943fe8133000a11f2916c7830ae61fec23f522b8f3e4782914c21506a1489e29384dd092d4896157809ea447488c23e4f5189763d42911c82b23194886370854f0a2d487e1c086a6a43b460c7aa8f48a437206441244318db610c4388521982ce42c290bc42f0281485640f880a9ef33de422352139eba12ba908d18d23c21e7c417520f892a1384341520d82d242c2905c4df16c148262829084a40b15cc79c40b7808a02dc885825b2409481e26f8526a40b049c85f51fb821613ba79cc5ef1e7147c602291fa904311f441084fca1bf097c86f51558a0a47c42a18f2522a9480e25b87daa21702b488580aea403055442a50c1859e43028ffc18f03220dea885c433221547f626c84eca31b150c8c651fb816e3d1a8fcd12b21cd455e873803b0962455a895c78321aa44aa8fbc209003947d612085eca3e70d840cb51f182d6141c0995135809a013c1bd50e5896644d27d5c18921c920e61148fab10711e86282816902661e840db51ef87660dea8f6c12721e147ae0f8837aa3d3006410f47c38f860ada8f3c167013547963c08f2923c1478e02a837aa3c312e40b6809aa3bf00fc25a8169028e026c795808ea17b07b485e51dd872204aa8edc1191ff14766014856d23af3d8c04751d58a82143a8e9c5910bcd1e563ca805ea3a30a5404841f383e615a28d9c695236547168e28f2e810f030404351c789be471a5afc58716bd) (ReplayFast.packedGroup 6 0x4fa66f78e791b0e00b425293e91d46030c091808500fe09ac13980172386051442a53e9a40237ba9f3d37b1dca0a6c6f7537ba7ce39e46c38271018a1294025937aa7cf39e46c380c5094a09c49bd8d011cf2361c77b8def018a129413880850cb601240228e3d096a4f9c89491c10ff14f9e86d839f0d9619a434893e58b3e179a9f1c39f0d954f862c388469cf339e46f74fcda53e3bfe3fc88031e521e1c9584e799cf221540a28f651d923f34751802508fa4a7c3fd829b1dca031c85a91091dfe38f425d93df806a43da73ccf651d923f3475180250aaa3be423e929f0ff20a6c7948ee51cf2442471e517781ae007287ed1770f193f366f7802521fa0a447e651dba36617b287ecdef004a476c048878d0ffa21fc6f7802502323d9423f80631d9215ac87e51db9bde476c9eec56b279705548eb51db9bde0a7c76481ed05363b940128031043a099477e8f6710061e1c9e591daa7b715ac87d53d9815e02c41908323009a10a478c53d78a06144a9eac0bf22354f4e14d9086a6b74d6c3c653d190064f3e3c390e6a3cb00d48f2909ea3b7476c71e48a189f222829e6c6930d8d4f2e1608288a793193c7b450cf8042433c86b931ea78f140c25887daa78b14bc38953c380763c5a9c7c4b923c13d567aa847e9cf312e401a809b02ce14649c78e79229e3a8a41dc16d0972150c281883aa78303340a1538f812e3be49c784b9013548ee91d8802a77f196c26853bd811600fc92e53bb89aa13a2901c50324054ee62f786350c0d4ede3c6887f248d42ae43390aaa6fb0114839937d26714ed60e38472a74b107436a83a50fca1bf20ccd3a50332487a9d9c0cd02754ec60b9914ea28f01548a34f1789623c5a85ac2c3222d395685a8e54a75f08ac30986bca75b0e243534fad8fc23eb23bdc6d30ef60cf29d5c6850b6a1a9a9d4c68b067d4e9e2ee8f84a74b1a2419e53a3871a4e8634d8350a73f1d6c1cc8f4aa73b098c10e539b8d1e1b1a9cccfd9250d4e5e0ed8326a72b10d438a53938e424e4636886fe9c27053c709538f9c7a05bc77c538d8d22160a9c5c5c90c514d1625d9344a0a310d482853898daa1bfa895c021006a44ac02f5387893e3cc29c2c69507261b329c1c3930d2a0d429c0c4b523814dfe3fe88129fd70e643a88feaa6fb10cc03f80810212049c117837aa6f700b404053798d26160a42dc709030614da3f1c7e321c91886310885b0a494dde7bd8f85010920ee41d852687eb0fd423a46e5887e1b943a152078a06481a9bac15501254dce017834304ce08629b8c2f907060bea8e8c02723a11e563ca858ca6df0d2c10d536d86f643041d48286a6d72f3429c5369875a04ea9b3c16125394bf601b92fca6cb014400e5363868609a410c52ed89724bb29b0d25905f14d7e21e90e8a6bb0e6c13a535b90fe41fa9acc05110f2125c0b384dd0a4d4d5e2d288eea04f00bc8135345a68a02729aac04b01014d4e1d98286a6a300fc87241bd822206f29a7c2cd25114d36148831ca697048c04253498d42136c07853478e5a2cd2846c01121194d163ce885f0c3d4d0e00c857d09314d062598488a26712cc8998488a67f00bc85e533d89424cee0258498907720ec3cf809aa6730114057517980763d348bc90e49ed73dac049533782c6079a99ac0d102e604f2999c15720d94cc61a582188def0a9c37b532f80a23cc2996c1610f094cae0b1846508194ca612b81eb0431446613180c1064d075605680af02ce0ab488c41c383aa070c43c53278dd217bc802455f8452157a2c5c0310696087c00d833703d6444a2afc55f0b1540a61669028a64b0eb4145522b896a4c928e0c03f1e5220148e0809c901f3c8401f922b101d04ce282814b0265489e0ab85430a0643b28f0c50310323ca42a191e102da00cc9135325900a3ca401f887b01361ea626e87a8a35f00d48d7532383da0eb4146448980761222990c6dd0c094c7e14d8090a63b0924401878700c547e6010815523f14c6e23e93199056143a98bc0ad03ca01340278458a62b20044288604a627055491f531189aa042c275530f8b7a3dd28c5c513231620ba986c0c709a14c2e08c899ea613060443c530790524c163fe847aa607116c13083269d773aec049530196ba066a8f1c05323c54bfe0c58142a5fb00e43bf52fb83da088297cd07705554bde028849688e70e5c23952f5820613b2979c01b043d47a68f4807ca45b00b4916807ca5e31374977c4b510f50196032878ca5db05bc85851698482018a5a7c4df169d3b4634c86ee95ab10dc38a4ad18ae615b47134acb893213b2562c4eb10452afe01a916900bd2af65698ad10b5e2b5255dced11bb92ae655c8acb157a0eec5624ab995722afc1e18aba95730efc1e78ab8a5d72d545ac860115994ba65e6862c96572cb459a84f316554b9e5e6863081fb040407e801ca5cb43c400e52e3804a0172970c2d105aa0dea96fc24515454b762b6847ea5b749fc94581e4a5b300d401f8d36a5af44447a651d78052475a96ac6cd10454b46083801ca59f13ac24e52c98d621abc3185191a322376a75ac2a1053e3ad26eac5731ba92d8e01a809896bb10cc217828e934f2d745b189a309e6269a5b1c4f709ea2db25aecb5d134213e45b140a1807e12d405052bd85360a5c14c8dcea5570a6c94f521f8d12487a954c5ad149d))) (q (q (ReplayFast.packedGroup 6 0x17bc23f9171108e2004170913aa8bb00147928132a47b14140a5923ca8b72004428860ca8b315cc7aa54578cfa15e2a2ac5730ada3a22a29c3cf03315146068801ca89f00ac2b9829722e1513619c833301e9512e19983370cda19fc2bc821ea8930dbc0cb544781962e4aa22c26704ae0deaa21c1611d9151060b08140a87f03fc1bd543d868e2e4a851c299214550ce0f69432a87710bc2035439800250de40290e4a86b007406590c0a8670a9c1ed5431854e4102a17c5ef22e148be282814b245d495e251883d24ae1262a16c5310ed5425e0178267212d50ae00d8218a8530a9c97d4149829241b2a13c70520dd430e14c90c2a18f062c8638142a84b3f2400e45118a0a1442a0ec645088a50748b348398bde18e441c5423a83a1832288c14b0a2150860f694208447096411147b9805615cc71e87b903f950861d682a7050d507e428860aa83b507417e500ba44e1ba4805541d9fc61f22a0dc0cd02c22e4a8dac5030a8646d29f7c08d27dd50662178196a82f15cc14b8606a82b3f244355413885211baa08c1570a86489c413906ca81f2074424540d808a014425351f7859202c42148322842f085c8fb512f806644bc846496192c2258c2d48964a8174f040b254098052053ca038f5f012948e60269238a80f14140a78512a11f062c84780b2a80b11842065403809e442aa00c2c901614ffe35886b300a212729fec159029e39da9fdc4d509b53f3e7e78094a2d30c9c8b481e6a7f31184236937aa7ef119c1378326a7eb1ac424e53f382aa46329f8c4b325494fbe28387daa2d304448b4434384c20d0a9f6c339066a0502728c14f1ca114a60b386f90a514fae133807ca7d31e3c7ae915ea77b161c9a053b5819a0584018834b01ed4ebe146917f05114bee018834b25f5140635c8500a757060405843438686086a9d1c69f06a1465e7fd9196a73b1acc085837aa4cf1ac4933539786420c8c9c9c39504f5441625b9104a7131bec4b844e5820e13926f7c0c11bdd3d560158f54a6fb12cc9de532785424c9a3d0c14b0f414da60469138901f12d44075181805646028aac14b22a94d26012909e910318e44404cf9894a33e2194c0c3065106661c0819890b7155c42d53398e5e4eaa790c4b51e413ad614d8eb4a55f00b495751838056460a998c0232305342e2528d0aa65310a49da53238b464eba971c02f2651105e20b9392999b12d466652c5883a4e222afc5a70abd4a4e1539322a4cb040c9494fdf883a3f7a931c179202948761f993a2a40b040c7e84fc98d663f227dcc6911f7147be4ba89310e6625da673c04b0942339a8c7d1b30bc944fe07f819aa09f1e3c9504f43888a0bea79bc38d08ed3cd631c861c9dfb1e4c9504ef984d6021268ac5030a4d342e0628f4499ff150496241ff806207fa67cc0c51e85139608184e52691339e0178cfe99a31a7c2bc4c8585860c8a625c2c32649164e01681230b25304e198832f005249949504bdb9e6e18a21ebc02f27390ca625280870cb609c49cb84d083f71fe423f400f98960cc4196800f25421e2479281fb231e32120fdcc4b0052022c198832f001e4a843c48773006600fc68580351826128424b933b17b60ca401680cd003a4d0c11b883d03f6059c7cc815d194e05b468a84e723de050a0fdcc4b0052022c198832f001e4a843c48773007e342c01a8c13006603343c787ad0f221fac0fd8ce7065a33444f783d71e69339e250802d02c2057467c8ca70a9a06dc999811119ce031403f400f989600a40458331065e3be43b9800f0f121e6477e8c85209e059c04d84b91a2a05e49658ca6a09f3bf46428c4b028a4ecc0ac8f35875a33e277ecc4b0052022c198832f1df21dcc3c492a29df3312c01f80351a16304c250802d17b60ca40a2814f02b205546428cf9194e03341d580c302464abc878807e9def158c2e18f1e9dcb40b49564ec9819a4da2668c29f10d633421edc031266107fe1a59147205a2e4a0fdc08b03f6304c01a8c4b05220cc4197802124ca02420fdc1fb19ce312c5ed8329054633440ff814502b205540a78cf9194e32140608461024600b406681dd255e0eac0b9825b22a507fe0fd8ce718960a4401380950f221fac14883d7054a33e20fdc291189607fc60981fb0f2240ea0fdc02105221edc3f581fb19a20a9c1eb8cf883f70cbc19581fa83ff07fc62543d7865a0cac0ac86e907b507fe14881ff19a20a9c67c8ec91a16012c2508029263e1e443f583d71ea6329a1ebc32d0656054c1eb4ec9811600fc0148331065e499498f41ff804e0cbc19580910f221edc2b981fe9d471d647f043d7887a0f5a73cc03b25c538f614b92048757057c1d54def9bde01fc89f80809bdf01240238f2704b602126c3c2a507520afc1434d0181724df243dcdef00163a8c43d92ca99ff031479a487b8f1a1ff49f540b78a8e137c2588526801737bc01493e91dfa39e46c38d0119fe030c43d8e3d008a41cc99c926302f605fc77c904f09423bdc26f84b1024602dc85f8ee5045e3fec1338ec923060a543fc921d100a002c243504f9cf2361c43d8e3d008a3d4e0618f5290f739e46c380c310f6012c2508f53805a413a43dcef71bde21ec3fd912890f700fc25a8797100e026c43d8f2102ce137477c85550a691f8e01f84b50fc63d4a9f5d3e91dfa37bc96ec02925b9) (ReplayFast.packedGroup 6 0xc8c0f0824104c20954a6890b5182e30546c282bf06f6058c723d50903cd0c7e0638559005211fc401879308da40ec04a8145029e05640f3831f291642d42f78d599b0a4d9c6ac431f8dba319c9c6877083c315b4014847f10061e1c3fc8f29006a01748ec805f0222051412081e1083e0c7a3d3d29f05420a4423680290112031c2ac8327064609041308255055a1e046088c0f1b0642d415f8d9106f617bca808d8b24061fe4a324781806a44ac80e81450f02078c794938a8beb00a481d80350f121e34794887f00ba017c08882410f4d07ee32e84e3005207ec568847f10061e4c400885108da17d47238291053e031c2ac8327064608bc161827b1c520e742f7863526421dc2723c4e303f62b448714e41858653aa633c6dd0a1a1dc49bc8b8e8beb389c14f8095029e056470793671c7107ee32e80c7216a00a40fd856d08fe20043bc8e41052211b419383230482098412a85591c8e17bc2fa8c6718d216ec0f682bf0d6a0a341bd876f2a024662723c46d03f615b4014847f100221443bc90b51c820a4419382410ab2095413088030f0e1ffc7ae930305220c8c6a68c6718d245a415f837b2a02457c723550981fe078aa68c5ef260718d42dd86050d6a1b743b85169852205148b441fb89c63904150829108da00a40448c6318ca38e4063865d0ab207b485a93031b0e0c9c72582550bde0deca808e4529a2480c0fd550182fa07940818534a9a30a8471c829129a1539e32e95049c83421c7204f318bde18d47c64e4189c611b4063865d0ab254140188c651a96318c0149231094e200c3c98095028a05640a781e71c72383c08e8125019a0eac8a3837a89c7138c32c84a52a09382e37c876c89c7539c705865908da54047208f3105220a7c1508bfb17ee35a406385592a0a0c8c19382bf0bc217342ec8f190ede1dc40f986d70dd61c5c271817d0a69541e04488010ff2200c42887db0f26182c28580949e631964a828f651c8211b46b89503018e15642f78089225253d43fc8d6902c6491c9e381e30a0a35b40bc8d508e0f19642c88f311faa1c1c78c4e418cb23904a82c0c729fd39062ac95051eca19642368e4122521c143fc8d6d100a3c82a82cf652a07127c6b55501a9ce382c7b28d409e63196479854ff8ab21342a7ec4a509a153ee3cc88091e4153e62f38585199953de2519354a9cf0994a7354f5805253c2a79cf2722a553c60ac8fcea9df0aa4193532782b24c9aa76c2a322315216a4286970bd953ae1528322a9d315dc34d821aa9a71feca6954e3a86638ea798c5911e6217ac7ea80550d8a0dec383c2cb0e0e18baa42c5ed0bd6158e2b185808f4f0794192841f82ce0ab45b140fb81f6107c15887a6a79316449e450fda90a1fe287bcf171c49382e32c80c708da00a470590fd01220a446424e0b8cb2156406384d11eca127c23680291c160a441918327048209942f0876f0ee210d436b871729c6388c7669231006a44ac25d87fb028a43daa71c519011243ac3c1878121aa48aca71808f028a078a705c6590ab2031c23680290122382c3c4878d006a3ca443f901d00ba0904088832503ca0ab49c5c167013139069c5876e9c17382c9184e3f84724a52705c6590ab2031c268849f005202243fc88030f260254a748e41029e17bc705920324d238faa74c55908da031c01488030f2602540a281e70222078c3c387f9100a02249e1803b00c20904a7394e30ae65394723814f02f23842a73c0c708da19641518326a9cb00a44018793012a1fe404485ef248e142ca4554e39c52491c71281790a0a3812856c6e1215953864d2889d099e268a354c6a90d56186aa6fc02d1a0153769ff8051005a401c680541b8696506aa6dc04501723cb2a6ccf651acd535e9478ebc8b17058c2c54065848601948e854d58536438a9ebc54327ad534e23f94d18ad64bea7b0c5ef0c6a3d82a67c56d299b00a431a93e0a8ef032ca3b54cb802e004407a54c989624fba7a1c6451e85531e11d859ca98b1a5c2c054c3a082359aa60c38d06f552fe2b590e2a97b0cd419b828e9e5b00bc79654bba9621fe2a5cd2b91eb152de28281510dd252d695c9230a96717bca58c4b727dd52ae9188505295552be06784daa95b1a0c2bb901ea957491c3fc52d7804a3d9c12692d6a49317bc92454a9a0121832a53c0ad002e03bc1c681dca94b0d1c0795045a08a2042a51c6b30d5e14e2a50c2990dd218321d0c3450741527e16b93aaa93b437c7938084a5cf0b5c0f692e72081407e1bd8223203e1792a4dc6e902a2144aa4cc2910c11525e5e6901aa92b057c7645493881a0a0c20353eb805e04a49f55491845e09daa47c42708e15236283925ca91711fca44cf890c15521e065801ca90b20149e154838bde480aa40c01b1725491e2f784b30fb53d560128f590ae60a5c12188031eaa1e1c923547f8a0a48fa41cc2990dd220e2a3ec24128651f363d687cca8f710ac38a52e7854e4b9c1475479a58e1ffaa3bc0cd032d51d63fd9230a8e7200c3c3907ea8e30fcc079546f8b0a211aa36c585093151ae08c88208f471e8c09a54698bde18228a2c2990dd2055c8a25045895a1fec822847b0bef17dc2875467804a439aa32c47f28c715aca1454618dea1da2a2fc6af0d620b5c318544f8bde18e4a27513b896644eaa1ec127287944ee2c3856d0c72)) (q (ReplayFast.packedGroup 6 0x17e40f08029080620442b6847f100221447b090b51c7632fc7274811880617e462e81e11c9a38e440890b51c9520460148e42880704c42fc8c5d00520ee423082a902c60d2ca0284030dba38a42b6948b0bde31a2098c5f918ba078414882a11c56468c0058131216a002c4088cbb08ce1154014856d08fe031c400885100622afc72f8cfb19fa3614091826322a52afe22a80290ada11fc4018787100221440188035203a090472f8cfb19fa07b410c821d069e15e433b93af222e03349d882bd22252046014856d08fe200c3c387f9100221440058cbb018e3ca45688e5f1b0a4464091826303ce13240424131854200a40f690b51df617bc25d8637026215ac23f880110a21b84302413199e633d4148803103ea02241eb821d1b060904927912b157e20440b38131229e39d28d1c1e10bf2118414881630696100ca0286d91f8f3f1ca144f838bde18dc3024e2b854217e462e81e1005238a42b6847f10022144715800b216a38ec72fc6e11ae538ae0148c5d0bf20a84714856d08fe2004428829108c2058c1a5940508061b746b98c69a16a31a26b9c5ef0c6a1812634c3350696058ca718c6904c209541d48d729c53318c6328e3903da50cc0b1834b1b0e098412a8d73a05a511c1bd4cbf8c821b8c3064cbb828a4762568c0351ff24074088824103ba107c18e45f983c231742fc8ad08c5f1abc3174c8582b2360a2fcd29f08f20a7c15085f91d8a002c2b68641005211fc40187870ff6031c65d8cbf23ae24e44b18145099219546428ec7234612ec9ef8d688bf3031c01485f908fe200c3c3816308c20a7c1488479127224a46428d730c660c9c1918f8312ca1cf476c82c30c6a3b6a6b9c479127213244b14c859252079c4ab811102463fe47bd8d730e7e25922fcc461053e0a442b685f9018e4d9c72f8e2709763b5c32a8c849c4f0224951850523712b4662e8ad121c638a4230802918ba2b4423f880110a211e40f08e269c53317456894089c4f0a7c7138e2b0c82031c49c892912c6132432a89571c521ce42f786049c430a7c71054099eca438c710c2a11c414ff61a2837a9c8f0d2c723538d8036005407b524f8f061e5c9584ec384ca50ca62ec0c703c2317494f8291053e196c194924f1d861184191832704824e3401a901d27cf51d43c1538d88c200a40448bfb17ee440c15f847d1ae23c643fc85ef2332480c6b64ec385420a7c9f38d690de61b84918854b127e1fe44ae849f100a15547608f211d85493e32d829106520a8413281fb064e0c849f382ad0de642d49c6924f0dc2152c42a895d27fa07348a7524f805218dc25d896f1fea180c927538d9b0a18dc370896ea71712b4287537b85460c828e9c49f23a54dbe252934aa6074ec487bc0cd2225391ea4083da9c8718dc9934e2585460a321c3c029070d31760f0865b1c8e390c148829f05420ca47158c5b18ba3884230910306460c9c71482ad057e3c6431b85ef2332389438a86fb220a2e0c42c849f101243da8ccc5552a01390e723865b03c2466472150f79a82388c01d90f69c8700a472186e1260645a62b991691eb1390e01480891c56393c23e85730bde1fe4a7292031c86392424f93218aaa13428ccce4703c253d48cc846122054c0e370802908fa152c3ff94091eba381428792690a063892881c2a5220546660148e2126f615cc7ac86e122d3152ca4587ff095a49aa723c65b03c209940fd8e4705220a849f38329064235141618e3b0bde18dc04486f324621b842a587f9176a480c2aa8e36a2a312940918086a207193c64250d7868e478a866c2a321193e7e31b94689c8f078432d826503f6391c0148f9f08fa1ffc4018f5d0f2602540a786e10a96143c704850324d238da7cfc0291ab20994018802908fe3b2e2b590bc9c8f00a4a78887a9ab3200c3c981590129305e31b942e870f12d41c347a7a076435c7fc44e3813640ea0fdc46129dd07860f080c109c611b4014865d0ab2539c25087a703f60a4414f9119064e0c8c120807b055a079c8a8814502ce305c2b6847f10021fe442887791e52534405082c31d99305e0148d59011d07ee236865d0ab2319ca7380c1005207ec2b6847f10061e4c04a81451c8e079c0f1812900de01ec03a9007219a0c920fdc1fb29ce12842ac865d018211b40148c1700f60c9415680911ab31e243c68f290ffa3d647978eca98cf1ab4357876e982f0304236802903ce45440a28167012a1e243c68f290ffa3d6491a8eca8f4f0784a7384a10cba0304271846d0f4e0a4414f9119064e0c8c7138e2315a2090416194cd1c511e9e0f080c10ab2138c23680290f4e2b4423f88030f26440c04a47a783c207ee32e81fa8f0305e476445f58ce215e218fc2a926dd07ee23694ec83c3138c0fd81e108da00a4063865d0ab20c7c2fa8291053e0c9c1918d6f04820b0c2b68d7108fe2004428877929a117d632e80c70ab211e423680290bea15b423f88030f2602540a2814f02b2079c7238c67291617bc6ac865d018e11b41618323110e18ac1528f9f0736300c79145f5805235bc7ac88030f2602540a781591aae4d9c6c1431f8bea0a44193832304820ab43c041e18cba078207dc1792929026e25d80350f121e34794887f0136027407d805c83c3138c0fd87a70ada11b4014847f100221443bc80c70ab20c7c14882a1064e) (q (ReplayFast.packedGroup 6 0x3d9c40187870ada1684014847904024764843829108320b0405783230642013c9c94419817e24e42648957035e06c402e892900660c340574201813607bc05f8f6710061e1c3c988010f6e15b409880290832025416086a9015e005c008803302b205141008e828d5302fc16082a51c51106605f8f670ff220140988291053e0b0488d80af1d0a00649de90ef1d150e1e0f68d87286609540f68031286609841bd91e3290d07be0f78f670ff2476484382910542445c1c341ef9ece200c3c992710ada3d9c3fc88030f0e4764843829105420e1c0a28f291002214409882ad0b42106401a8ff5203a12ec12081ef216a3a8220cc5a11c3207bc1a590b5060a387420686dd1ae50e1e7b28f2902620e1c0aa8e83264a39421c3cf65026205541568e151fea0b0c25d8e8a84a3116c19241358bfa24fa099c3332981026e04d929e822f0b0c147409b822e442409a90b505420a4416f813323ae15ac128912b01360904a198efa84a34bec71c413584ca07b4148813327b6475a099c1550d51045e1488117017e38ea08bcf65037e196c35482a11eca0b7c0998c13022e3b1c9e48c911d81045e16f86a918263d940148c952256023c3c4878d070e3ca4792887f1ff2045c09a93671cc24f2472e4135a41a05a4254813516c6089c20c8250992b051c9b3865b1cc24f2472e8c91896a470492a4c1382aa026e2f780351eca00a40448c13011e475c2ff809a82673d940148e2102aa023c8eb87890f1e17fc3018f251eba3244004803b1c46127c5c08a2b02c20fe47028b33280e06ac0994c9182aa428404746a99996442466582a105223d9409880290d52328c64f8e9f1c3642d475784bb29a6493a354c1311eca0a8466582651921026e3c8885f013612ec3544c91806200a485a90bd286615ac70c8ea11922325423f84bb1dfd332e1488f6502623a246448c8d0cb6332c70a80bf19ab0b049ec4ccb82623d947448c8b190e332c74593c91d0a12d4a3a924e999704c47b28c8b190e00a425d835b249d331e382831f858618b20f7c03106960c7c1ed801b03de3e5c07b45e18bc243ba60bc1311eca356a443c2a104ca50cc6af41c18df242bc393872d12b504c609881c11cbe41222e6c6650cde1abca3041c1826202ec0e082cd1ffa408c16c82db25124eac0ba80190b9a1954315862d0b3619dc3898ecd0bc30b34147906f054a1b6c1db45cd8262070416680bb19aa539c44385cd2051070660b8131017600a40e08e5f25124eac05780b1009e05fc2f08cc708fe15b467a8d1b1a3a3c4469291970cba332a663c7f9100a331c25394e6998f365478493c31e1d178605d80b102fe02bc026804f2756196c2f08d271a5246ac8cb41c19c9604c460b8029198e3b4c0e080bb1cbe02c4057804f1a4a05fc9d592890bde3b5c192827b073a38ac2ac919c9c5700a476985ef1a3e3c1c23f84b32a0d349623684671a4234947fd41c1826244240e045e18cb611b4a828559064a17848ce41c19cbe196c09880bb016202bc00b801103820c941378323054a02c40bf8175015e013c00c94bd051e465c33783b6838307047154edb8cca19c435685810bc53b668ce928d1eee199c38b4ed78c66197468f91709da717bc2b6863522e13b3e9019254998f04c4148829f198e397c88481310176305c7668eda9cc7099432c8326998f0a8414f8291182e04c405d80891cbe4a249d58cc7015e02c4019804f02ea44247314ecd88da19741914e639d9a197476c8ed51d9e398c25b948c998f4fe432d8322982f04c466387190176305c16682d905b6195494493ab0c5618b42cd86770e253b36191832108ce09ea73fc15d21ed305e7258c169cbf0b040984c178262331c05d80291cbe305c31b864119ea11fc4018793012a053c160911f1cfd305e72f8cc70052305c67a847f10022144370860c982f00a467e8c169cbf0a4409880bb1c770b04714c0af1b2700641444ccb84c20c921a1c2a90685331e098910902621c6466a8e3b223a331c6654cd58cb638a2665ce5f0dc21c640988ccb19aa15042818d9326323d626c9cd711d9a348e87e923099ab1b8401491691da5332e05d81810aaa4eac91c82c90a6e14d48a68710998f196c38c80bb05220a7c69191f727ee364c38a8ed704ba331c6658cd519a6465a665c6372711331e6638ccb232d3b5e14880bb05820c8272fc6e100523e7c727d175109939362b9948a9c9744240984e4388c24032714c0bb059a4eac16d924d1c5218b271dc65b01761294839808703921342715c46108ce071c8e14e29a35a19ec3894d9381760b049d54d238522408c00c90ee9a3f15cc2b68ed899fb15cc2b681be83c30a940f04cf58ae615b476b4cf38b22458c7ea862917b613ac33c8712997f12e43ed4cbb8dc23e7a642c2a521dd31a6295862898bb16042f44ad18032005403f44af895e2afe7ae85148937012c24d45758cf21bba0f9c57503e520461f3828c83e7163c0f945f984c64cfa271d45b08fd100e6088c0f06f50f5e8f184e70939078615e831c826317e462e81e10262100c84390b521c620440fa82df005215ac1eb8f111a3e348c2718d9304c6433455f43d78ad61b841eb4abf818244b21ebc03103da0a8c014821d07ae090455f8fe71b212afe01485ef1f3e18dc42990050f2640ec6424811a97e0aa497d44038262) (ReplayFast.packedGroup 6 0x1262895c335067205d40ae813aa23f19b434083330672136c07b50ff866a0ce487f511d866e0ccc018821ea2270cdc19c9364a20f4bf43f748eb8b5216d447550ff82f2050a87ec2ad297943de19b8335236d433660e81692199220e3eb8882a1df1c5c3b3497d866e0cd41464919923206a40d08a18923326740d2897c921f0cd4199890f12320f0c49750e5a4b2428a08bc337066a045a866c167066a0ce40a18c22a1430a8c608509f855a0a3a608c263182140a619b833922b921f602590228fdb0df41dd887d0fd9282650f83c31411226608c8898a04700b4803500d80a24bdc9a194249c2338446e943b1819a0ec4a204e3b82ae38ea7fec6eb1fcf1dc43b686c50e120dea1a4c3490aee086a7d8cf5f0a2d3dde1d1940a9e233b4c7b08001286e21226c8c0cd02c9203637d8d9110193c1e0c580b09dff062c29a438785520e1a76bc2c1054a0eb41434837901620dc2924ec7a7a248c2762c18b02793b060c593c09d370334a204e898a0a052c8564e6380763986259925c9cbf140c91993c29ca33d9c8c293bc9c971b847c145b78b0e18d4124856f0b6e4d0271dc6e90a2d38e62a98dca9c5702fc7a34e2980023c5a711c54709be2ea2710d3691049387608184ee90b3215c42c87fb101211fc00090e49c3718d44234e19984a308c1bd4bab8df62eaa608c02f182138562b893e09c231bec6ec4a7b95d229ec2d68aea9c0b05547284d958d0219d49674d9190be186a6c4c0ff032d361e29684ea98bb1ab435886650ce231726c1c2a5051136063378fb09a9f05546a74d718d3a136c33e857e9adf053c7084d6b999a35a62c28f689acb19742368ecd23320c9c15f82548a03152c2804261807e460212ac26104aa0dea6b1c2bf26a535868f3914e97e316145f84d5f8096128424b4d5ba52a08e41bd4d59809612847a94d57819a05740a04d2987464f02693c16308c2079a692c1f1051d33d65b58737165933569268c1299973e4c20645f9819a057407743d7823e454a09ac787213d027e33984da81370f5c843809b013e04d4665409f8bf204d404f8cd502a633d268ec16d246933d609a802907ae02543c687fd19fa11fa66acf651d8917e61eb8135013e04c42fc81350136332e04f8579854615e22fcce9f0052515422dcd5908fd0f5e04d91f10136027c09a802902620a7c150845b07ae332a2bcc263005e30442fc81ed0432425c34f85790ce219dc9d78289019a0afc9724ccb805204c404d809f026a0a7c150845b1d8a4f742fc445b9c323a7c741856d08b642d423f803f1d4250dc3fc4c95805a02048f68084992300b4025807d003a047c09391ea991b46cc3658691043d322615182bf0641304e1bd81ef064a221e215862c88b7339c74d413588b6026c09a802f04e23b2c871445b813604d4017827105223044062865b094a342c67c8321064e24f484b842721e10b1e40294f8826b026c252865b08b6026c13880c5026907be16381ee88b7026c13880c50cb61294443409f88b6026c04f94bf0bf1116e900845b1825305e2a984d088b7026c062809f0cb61294138813589a2021422d8134927b1ac435685ea826b438c09a893c9827027c098945521c53046199833704312d8e0c580ac870f118c731409f813647c404d809f16c60f5c1c34c0f857e113c18e4b63870e168423c809b005215b423f87f9053e04c45b18e1497e712849aa4bf18caa3da25b1c0c5100a24e42508e85096a00fc8728e8b0caa4702443c08509a2106422dcea329090e1e098809b05220a7c9008386883324f4300893e870f00b404f80c51d123234644865b04e2342c67c83271b0e116c87841ef85960dea04fc2632865026e04f9087110e00a404f856d08fe1fe440281ef01360a8485a8d85070e02fc88d82c11b0210640574887813e421c1c381ef0552441a04fc1ef2212027a20cc03321c90f5e0aa91d8870f0e1c014809f0ada11fc401879325950e1e150809f013604c46af8131013607bc85a8d6517e22fcca1983870482533c6b0409f813e4a7a1a1cf2f0c263332100d1b30435027e0f7809b026200a4150809f0402303c6088d631a96360ca108d5723be0e1c6c44201852207bc13282a1013604c420c81551abe50846a7409f84020ab40f7809b216a0af415f88871a9636440aa85ef09760a8404d8d831822303c0f78029011e475c3c887890ad617fc42f8f2906861874797809f080616146c4816d07ae362a443c15503de09941488419a1fe475a100c09b0262358c098809b110e07be0148419040215b423f88030f2607bc14f8b6283df00a4100856d08fe200c3c987f9100a10640f7809b16c602fc14882c1223602bc6b58019006643948778d7096c7055404a4201813607bc1008b6297f700a40aa8fce840302fc148829f1ade2fec5fb865b19a907be10081ef23b108061008b6380523f3c0f7c09b02623d940f744198136305a100c09b026200a4148829f054235bc6ad8d691a82196c0f7808f23ae1e443c485ff0c06217c7948201083228ac5c083ed05151066014950323be4d9c6a84201855a0b0c6b885ef09761874797809d0b0a35aca818033093107be0aa8d5a813700a404d85a11ece200c3c381ef017e08048438291058202c40578011003200cc027804d225e4074120831d043210a4099869f0be9080604d81ef017e))))) (q (q (q (ReplayFast.packedGroup 6 0x2362339c12302c60772149c12305262dfc27b89a485273d4c02384ef16c1067614980c3033a13442528d590f024acc839804522ba19cc0bd8045207a04c401491290ff21ffc40188191eba1e4c71b8869012a0a6c14f8ce119be1a4475c4869a07a05140ac814f1ce631f463f88688ce701148ae8131005244a440187930ce605140ac814f18f639c463c8869a5e2048c11790be8f030a4c061819d09a212946ac8781026200a489488030f2619cc0ac814f263e3b749b38e668ce70254148829b053e0a8466d8edd1d6e07b49b986728f030a4c01480c3033a134425282ad225220043fc880310be3ca440287931c1a40dc05089b1053602540a28869029e315c3c08d6f1e22383a62bc0c31ab2067426884a5052644a440187930052200442f8e0d206e0ab43fc88051e5202844d8829b012a053c0a2885118be05e462b8e0f0ada048c8b381e72116384a62fd03720c214d40ef8121025201bc03a91fd252926c609882ad1c62411471989b1029e49a470349b1826238c42b68c5f26a60a4414f82a11c3e26c47164e0da2521fe479482ad1e5e38324d8c02f03da4dcc4d84e0d805244a43fc88190ffe3d7471b81311c1a38ba71bd15f028a430a706d12910061e4c3fc881900520a6ca7a8095028a053c8618e3726ce3832861c53f0a0612c426f882121ea149a3d4c4ed0cfa166a348d3eb2181187e9a882f7a2624112149c0c3033a13442528d59055a187c348922d08f2375423d88010ff21f3c3bc8f29100a048c14982f71b3a3c840508dde85ef1ea479080a105ed1ea66d28d9b25aa45f2050c0a10f524bba17bcda31ba637e40508245052e190c0b3919f05ed0a4e156819d018613442528d590c3e1a4491684791baa11ec3fc90c302463df43ff8f5d207a4acc85f822f04ee0e541c781e7028a058c96d915f055637a47d18dd30526377a861cb97171e14fc861903d1bbe190c6fc50c3900a3ca496a80a125de059c26e853521864f7c6ef52d59b3a190c6d2522d818635640ce84d1094a187c96a93db06ca0d84094826727d6011491653df8ada190c5cb53db8186067426884a525aa356430f8673824619ca861c8051e5236940508f2102ce5012339c67321854b56017900700e2512a861d3db005e454c878822f27be5112348cdf31bba310461f856d08f6200442887790d2237d416b82d505a23c9c96a802f218626c296acdf30c8611e46e8917d937e2eb4122910189f216ea861c365187e31047938267245926c616a82d11e4e4b8487893df22a51a466f9856d0c8617bc71e8f391c9635cc8618dd1052237dc36e8de7005e07b49b984650ee24e1436686910441187e15691f1136237cc6d0856d08f62004428885f058637d431a85ef0976392c6b9861f1bee1b7437c846d0ed926c68f882ad136236942b6847b1002217c82282c31b4d411631a85870bde12cc30e49b193621414091904482df141429f816f22f94116339904506da1a041af866d23b213b496a467386f219cc356809f206e2b12822d3db055a44040b393f9208a14fc8be510183ca00b4880830500f94fe60b3817d0142096c3cb87fb08fa11ec00f856b217a33f2822cdf926fa0b0c6fd49b1896a022c9fc89b10a7e3c848228806a80b14d46fc53f98a0626c64d88df924d236da4d8c2ad0ada26c2916c02f00fa012416e924d25c20d1c916907727c33e5c34e867d09b54f7e1b2827703da521a7e7c0291f9d4f7621a8710a1971a5c3fa85809f03004c00b80808bbb006400a8080833b048c25f8d5901860214117830927b606742ee864d05ba40f4839817b09de269a0cec0c327b612fc042830915a235649ee86510c4a3d4c0168017008a011c7c0905f27be14cc98c859301e206740b190caa633027c8ec94449f034c647c0838f0a663f4407a53df8d66021498c802f00fe011c878933f8d0213b27c0d3db26320d941ca8f8103ce067409c815f267e0a329eecd5901864f6c25f8085061208bc16e903d20e601140bd84ef00fe00bc98c839d134d4f6e213843303c94f669b48f9d27274da49c95389a7b23e749b49388a7b31c8c395871d16914ec633e8f1aa7271cdc5ea53698e7a1c9c9b453898e461c6c5a253698e662f4a9b2c71b0e4a2cfa9b0c36d0d0213aa9aac08503ba0c141ca948ea6a700a49a94dd58ada37529a9cf6301294d169b0809ca67f0bfc155531986125242984c78d0ffa44a2978d02d1ff611740f352c389be14fc89492c31a2945ee9f98155242220bc000879324dd02de78b917b016d1e669a287990df220249788532a5fb502c09f52fb9e523d42972c18b218e0a0c05852cf8bde18e486152a3831614da8a0c557228149769188135804a00d409a8802a49f02f4984523588ea23d2919c0210129159e11b85670b35450e04987910f1e21447ae91430c1548360f69434a2fb12e426f917d25dd47de11b801ca3db1ccca2945cf8b9e3dca8f5c0cd287a027c8ec802f21e2479e0669030813f199404f51d98d0219b426d51c3829e31da8e0ca5714a61c9452051aba356470459e872b17750a4e1498ab8a3831ca43a08b4aa3571cf439d87231681468e018834b0441466629f8c42820303fc08080aca2eb1c6c49751698382257a807c6e1201d45760578433015944be36a83a4811f053c04748e18d261b2a46dc8ed11c20bac46d512d80a2) (ReplayFast.packedGroup 6 0x39c0e380d701c607440ec81ed228e3e6494586d9147a0a0c5678b6902a2358463c4b6996d236c26b0c1511b3e05bc6f34cd9a4d233648a6928a99b349a49b549d381ce07640e889d319b128f61448a3b8472095a4e9c159116927364e689d31476148c52349d38a42147c51e49cd939e273428e89d299b3076c0e38d6118f214fc66c4d61a4d22f3429b4cd981ce076c0ec894299af1b6437a42c5809e02b2055c04f058a02aa5b4c6e912992b3e02780aa94d73e64945451b842e4e8a118c39106660dec118822d04af038c8bb41df846242ea084d15f237a3c5a038c10918f2140c0388d75246214fc3ff88030ffa3d743c9850f03be38b404584b91026376c2fd903a83bf01c46ba810918f248c43fc880527863b7428180250a7e4adc91b8e8f00a24894732814f1bb5042691b8e8f1bb649a415b8e6480e3376c014847d0ffe200c3fe8f5d0f2601c491b8e8f1bb600a481e8e2d011249a46ac8e651dba14140a784b5102614542fd8094810b09ac9a5407180e248dc7478d610246077c042407198f248dc7478d6119b2335c038802f04d6099c12b8ee103be146c0848ffb288a38b40bb8e650a0e29aca7f8acf0ca23b749be8ee28a37077c038826b0a3629ae43d8ee11ac21bcc37093770d722e1228dd0731c5a077c038826b1dc2095c63c92371d1e35842ac94ff0ca23b8c5678edd0b3a161c9be8b690a3629aa567d2231bb501c603892371d1e077c7a9407180963b74038804718f213bc26f82ab23a62b3a6b0cddb1ac2030c9008e8ea4e7152c3709406a4af1b847ad4d619bb648dc74780bd1c5a0adc732926918f212e46ba803524621fe47948d60a46f48046ed4e9d896a3a72911cc791ab2488c74741df8942077a911c02902aa488a0efcedd18f2137c25884c1097a376c29f8503258600a441092b702ce04440d0814503be3a3a7b1c0251ec640ea07cc03f096a03e28fec4df106e3c8283cd27102aa41e28bdc16d15a1455e161828a9f87082c7e150bb845a007282fc6870b5e1a9a821c65b2619218e30a872308421a9c43187009de715cc8fe445b8052116a776c709086614da75fc879217602b274cc3f90de539be79091851eb1398e74f856f1d05397e282808d1cc52afe55f884e9c9b4c1c28b4e359eb238d43ff84ad208538d60158e4c9aff12c472f4cef8cce19dc2c04bbf8cfa19a426d4aab8b562a92550caa1177e2a8c2d28aaa977f16cc2d68bbe954316d42d485af1541124e7e4801d0926043427747b38f663d22676cde5261237949508ced1de6055474c814f24d239ba2cdc62d0c5208ec2cd483b8972055441d4ced8a063afc74c8ced1afe4c4c6f24ceda2ae3bb46768cef20be38d48bd8de49d7f14fc8ab8eed0a063afa916c793011d3afe6ac8d7f1bca00846768cef256e053c0ac8e6f10f603341d581ff1eca3afa912c0bd2569485e06691e1875607fa8abcde50962478474c91571afe203c71a907302ce4b0a8abc02122ad478642a9129029e1fe4737880523524782861c7e1218547f614f9352a3c33c8471a44d789ae05028cdd1a10f061fec9984fcb8fb20a3a7e1c38f27411706199838f06f5113621a919a889717044204353889a0d4c2254b078e562ef21e9c3d3078e2c1a584c6891f96487a1e5c4471f86487a1dec3bd07a20f2c5844f9da2fa3e749b48b46a3a74af475a8ddaa33f090c12681bea2fb1be49c451398e4e4d92607c2a5181d3b360638ecca26319348e9512f89425372440c4bb110143d60669216a1871074897434984d20d22712c1ed1c4942fe25294daa1371a4c9fd508b87124ce2083c10723f9075625b81d483ff058c0ff4621896e188267accf516dd1d269db87489d77153475d505f8942537a807c1690a9a141484292b728ba20927f4c0cd242e47aa7f2c4b125853ec6a3a88069077478441d878924f502ee0ba80bb10f13b7e01491de9d3b00fc38280f98c5a18a4156858501f139ce24f93be9c6f0b6416d91969c67012c92b4e31831a0ecc9e04e2f80963cb2709d02105b249ca707c5ef246e3ce2706cfe51e2937a62a5895c8b1b1634a3a87969adf111443d47ab8bde1eaa66fc63d055e3dba63ec155259615347d84c7998f24aac6f44c799dbe37a463c92011d3931e60988de898bf17bc89c4c57853e18dc2f7900e98971b84320896e95a312ec91246238c464c3a4d8c0bf015d236610291c890d30a9462547818ada1fec23d4293818612940eec65729fd002e37086e90015075e153909a833b0a4c0ce84bd098615542ac80c302463d4c0168ad1010a005c023886903ba05140eb81630de6026c3c089b10d5e10d43ec8713051a19eca2282aa8f0300a498480950542002a0eec017005a048c07780f1071e0772149c19d097a130c2aa85591ab2030c46c81231ea600b43c08085002e011c0eb816305fe21a437982ab0526417c10580f5013e476498c92e1086a26c45b0cde50c72380a4d8d38927b22ce246cc19d097a130c2ac80c302463d4c0168ad1010a005c46c838f03ba03c40b186f325d507761998123013e03b40ee48d9805a048c07a80ef1efa058c0ae93ae90d346cc1ce88e101e907768788427086607723c0c19d097a030c0918f53005a447c3c08085002e03c421980ef013e0e3c8784781833a12f42ac80c302463d4c01681dd26aa005c7f4469185e6)) (q (ReplayFast.packedGroup 6 0x126e038815902a236ba22bc9d311d60c3c21481d901ce14dc0a293b308aa250c4658521129d0d46291835111ae14744664455a18a31e21a8c51f0a422552187c23913a60e44099866520320d4211cc0ab13a6039c1c8842708de07640e381d1084e04cc9d9830f116908260e38429032d04ee2138239026502ae4e980ab00322aac22b80ab097e0e44037812b08da46cc22a89d31c4a0ccc9d183510cca04cc8f1823d027502ae4e98391145a19941c889d3015625ac09540ab93a6037c06b839108ae0f24199866522161fdc4a8869b0d2a19ac055807b145e3c6c2ea88eb1f2204cc10484270f4e126a517c5350a6e13b42158c90945b38941a8496b88aa175409947f7838e1fda4a8c4bd08ad1e9e18a828a8f43026c6fc45d5857a3492104c9cd0a72026c6fe414d94b21cbc38d8a568277179425340ab815605144e98a8281570824055813b0f4211540ec80e301ae25441188cf7190605346244231872204cc1188e3f06410c4e6db81511bd5082632d8208861f28b40ac91c284130c4c0a2845713a60e44187869f274608242ea87a706e619bc357896b0dea1d9c9948473276604c4516c37706e638640a88c3c92d7115c1c8896b04ad1e9e1898391061e4e8c10487a713a602ac51747a781560c842138a3b02650c4e0a289d307220ccc13283510cca28b478c430f81560ccc933830f0bca4e0c87d91b303d63e42187c0ab08ae28f41e4832081570e4491489d302760c545578455038e11b4558830f236602ac3d38151072236dc1898e188f4f04ec61e8deb02660c4e55685e481572abc4e9831308aa071c5588123052204440ac814f18ee3554099802101561e9c7044ab1828a4eca557c14513a63954541c0d7028128362ee828688af115c4a8c9d3062a0c3414543c793ea28341e38a3888af115c34f895101be035c34a813b13a62a0c0ec8317062617b40df8aaf02821e82557c9dd145207dc4f94a8389a2115c34f80df0d2a19944e98333150617b478c8a2d11652a0e09d81db01be035c4e98391025647c43fb93b30f4222ca4a8c34f08af0e441a8845703b211b48d9895113a6037c0e393b308aa035c071813b0de62a0c1808305155e04cc6418c49029e2da2557c1eb0472085c10e4a8387220d444e98a8292a309942f685eb042a28f4190452392be254429188ce95070a8c82b4a7b818a0c8252ec6ad0d5e1d9a52cca5514b21c8c52e449ba382126c39a871d148d126e52c873b1489115e22b849a8f431e8474f814b1ce91e860ab81511cad126e1c8849b08e6109c4e9835114f6322224dc473084e274c1c88351061e415a22bc39106a2115c131812a88af0e4406b80df0276274c08884570d661ac449e8ca5025647c424d814118ca3124684854d1906477c00287a088af0e441a8833308ae274c8ee8a83192928be1859056827716849c2813a878b28bc50583c713e504ee4e9813b078a2a0e1858a7b8626415a4f5c9eb14a227942d489e694a316d495449eb93d2294c2d58a508fef10a40c943c58276274c1e287f692d701bc4b048eb8d5e10ac099405780de12440588056878b25ac1e2830d147a23ac2da85ad12d123ae47588ec92d70f144f5830d147a25ac5504a3d884e1ac411d813292d727ac18683c50b420e441998a3d11de25b42d5896a947b1ac40f78f74832705040c94a2d88521154509d3b31ca927ae4e9813b0fef1fdc82b496183b604aa3fbc3c5027616841c88333040e085418a8a8f15421ac455682570922304c2ce43c58276098c8ee813b04220c5c18c83c507220ccc22a8f2312c10f1609d89d3078a0c141878205050d0f563fb8b7d0b5e2dea1e4c07915650f1609d80311d9604ea0a3c9dd0b6628b209dc39106a219a433280df243a4e0c9d185a113a60ccc4f581331f2210ac09d8291028e0f148ab8598878b2a8418d83c907aa2c945248bc117862f141e2871b10f50f566b0896487930f5443d83c90b4e4d5a1e4c96b0b662abc38d8ab0828f0e441a8866927064e8c2d08319062e09ec0a3807b079224ee5bb8b730b522dd21e4c7f7127504ee1c893832746168409d8319061e09ec03d8abc828f0c7c78f413b81be035c214813b08560e441a88669243a4e0c9d185a1028e166418f831522ad051e22a85a115420c5453d83c9142615bc7318dcf028e396a509c9fb0b4a27e24f5c39101ae038c9c193a313a6077c5568aa1062a0c3483881f104ad0f261e485a50b6628f21e4caf113f60f2456149d994a2169c4f443d593d60f1c1ea89d90b66284a4f5ca83078a27ac2d98a5895072c9c2d38a829ac316b44744aad846e3582555c305051d2a865508aad178e2aac5e049d3884a0e444e983510cca199c6ba928a9bb7129464a4d75826607c406f8d75038e3e626bac391066604ac87882569ac308f412b4cd9809e02ba64bc157053a1ba471a4a7d8a1a250a51ec9e514fa0f5455748638712218a4e9c42513a6325c1c880e708de037c51e9117061622d25b4cc4916d233da64bc391084a07b464b833304ae43c47c94c97992e0e4421289d308de07b415191ca992f0e442128d812516037c7cc4b6985421ba44fe4a3d947a30b40ab8c3c947b05540ac8c9693a7076c0e380e301ae28f44e98acf81ce0744535c1d9116928f621294a319b2451c09949d3838e07441c8842513a6360453549d393a6) (ReplayFast.packedGroup 6 0xf1602b83f301ce1d941e284530e324eb42d6845717350f163428ba086371d543b2805708a61c641f783f107ba0fcc1dc831b078a295c1e38a05274a186422b8a4e878f015c1dc83f10e321d941c883f307ba0fbc055875506360f145298a5714aa430c4368685147a0f1c4f3831714550f1e52893ac878b0e4402b83f307ba0fc41f780ab0e321d943aa831b078a27ec4fe89ff0d0a1b4c20e83c710da3f6437e8ff10c2227b451e89f8878f27ec43189d5062e27ca1e2c60100ae039c1f883f314710c6e4f78a110c022852118c6d50fc23f641038fdf258a08c4538431780f62582118c12d0a320822055c0570d5a0fbc1ee80ab2365085e21587128277109c09d9294828f10ac3a8847682831b846f2407381ce01ca03ac523144501ce10b807500ae0d2c0a083ef07e20fcc1c88333028e08c428f807323660c5c28f814703b20f1418d8a8f26ce38040fb86e114990f161e28e011bc206fc370829715d901ce28f846308a61d8c1e280731bc206fc14b8adc8463050402b834b00ea085c0ec83c704620e440a38dd5062e15cc1f783f107e6148430183c91bb2153c5b743c987de0f740554317899e232c26791da842f015c1f8834b02820fcc4a28317042e0f1e2b98dbc862f015c1ee83f100ea05041a589451d3622cc0a585731b5908c62b98c30828308c41c88141028f076446b414180ea015c1a58147046205041f783f107e6148418b83c5899e2a3a18bc02901221e343fe84cf0bda095e7ac81be828f08c40ec814100ea015c1f783f107ba0e4412b80e306960c5c0a3829b053e06fc1e28c5d1d021244950936702661e3c72c84531eba14148568cec862f01dc18b85a4878b0ccc227831b078e40440df425783b2015c1ee834b1d36095a118c3910a36076c095807500ae0fc41f788f90a36076c0a083dd07220ccc07180d7069608c43fb93b31166095e14f8e04846347c4022823108a61d941e38f3d015d08c68f8847706e63402039c073078d050603a823115660502118c69500ea015c1c893850d960504229876100ee115c2f341418d2a1ab402b839106664e14365846508a604ac099825f192901d602b83ef07ba0e4403a86ad0d2a1b2c055c453092204ca03ac0ab0baa0f2402b83ef07e20f741c881db12c2156c03d8075094a132425080d70696095c22791f10642050451e8aa1078a08c212bc477084e38c414385671542095a2eac3c90a37146c02b451f8a3e28ca2d2c49104e9085e0ed82168a4327d4571850d15b507ae47581eb026502ae1e4805707221194095807b0156146a28ec49111d5146e1f883f3042d12460f8828c8157015c23284530eca015c1f784910696115c55081bf07e20f7474d80aa88af1ac422b44918bca499c22bcaad02650f1e2f68f230bc50f166528c491906342476f8c64874f109c145430f83b647720f5d4a303d5095e0df80ab815607de12b8db702aa395a0f5c6ad0d660d4463f8d1903ee07aa170c3772805095e0a5814f1b8d08e66998de10492373210bc51d116907de0fb8217025e22dc39888be842f2484398891a83ef233c39888d483d722f448f812f11a502ae45488b903ee22aa039c1db0eca11da02bc3910156015c4e9833300e6085c9d080e301ae0dbc23781c703a207ac238874b03b2076c1bb801d23c608e429b93b308a908e628c8e1d06a1085e03983910156015c1b7846f03b6039c0ec851c840f106c1d342058a42108c9c840738156015c1c8836f159e11ba02bc2070b424e1410385a101be035c22b823911d602ac1c8807300ae146c1e38147040a169431642058afa095a02bc8eb061e115c06b80df040e02ac03985a1085208e410283c7028e015c248862d0b3908161c889d308ae035c06f8207042e02ac03982390d3e4e8c9148205097e1852102c9dd078a280c4f982e100e101ce2d0839104ee3e54039806d040a00722d2c4cd114d015e2668056878f0f1c4ec8a4a878f0f1c4f185a513c90f1e2d685b31491085e10380df08ae02ac1c8869b274224ec1e386150cc217541038391274202ac10b86618b4208147ca806d04ad085e11c830f08ae037c103869b07224e84055893b078e18545478217085223ac1e487a7117918562d082111f7627aa1e3c75d0de5085e05583912742081c06f8457061e10a4207823911d6039c10b875d1299085e1e38661042e28d451985b50422277a10bc9d114b6281c5258a530a4248a410887290c2a1bfc4fd89e9110a0b9411387c2840f0e44103869b042e1d6c36542178156081c49d869b01be035c22b830f08520dcc475833312a211643ae8955042e14644e6896b1e35085e1c893a1042e04aa4b5c6790de9085e03c806700ee14dc4b582170bd925ae42a8df892ab039c45a49518156037c22b80e7129b29ac23a493b83b61a1e3af8474878f1a1c51b420793a608e41e380ab0556081c14748cd80b204aa1e3c0df08ae08e405589d3119a039c1e348d780ee04aa466c0e713ea415c8e948ad917e230438d88bc90c716d49d647a7915a23043d388bb115222e42d7886291971d8c2f648a7917222f42d988a88f4f22dc45385211181051e0a38a288bab290c51f85b313c1115e187842913a605149d9845687ab0f5449d445788ae076c72a4457828a0c3c21489d308ae284a291cb510a1a2d6228fcb8f0a1a2e6228eca7d1299))) (q (q (ReplayFast.packedGroup 6 0x2f41b5836906be0db413e812d080642741878788825b0db434084ed0cda0d7c366812d180e093447288e709e623ba096c5ef219e161c259812d0c0e2124402881d238e186c60586f9202d0d4e0398657040e31346238c2906323c4461f431986da01449278d94862f01cc32b867501ae0c5c6268c470bde0c6461f933d248a2f7a18ccf11188d0c5e26180d7011201cc32b8675040e18cc19a833926ea1e443c48851062e02e4266912d03d617bc7b08d05248e4f1c2828d1325fe320218bd3750f221f3c4288789062e4f4c68d41eb83d6305218bc6750cda0d7c1b687ab0dba0c5c028849d251221e46ca86cd0a620ab4826876a862f3d84187c5ef01120cd46829247278e141468990c719010bf694f807306d219ec38880d7040e18cc6268c530bde52f415682fd061e405c621910510ae3f8c8ad430f8bde15546219105281e32ea17ec3690cf601cc3888c53297a0bf406b835f08ee30a462984450cf619b437790d085fb01cc6268207099e029c05e8c2906d60da41af836d066a0ce40a185371c32310c0b586fb0a9229d20f5cd0d219e346a06bc07303d6035c61a41eb8bde33a206bc63301ae181c014877681af081c17e81eb217e035a0f5c2fd0ad607ac88e80d683d72ff40398207048207ac2ef912d234a336a17ec56d19c5094e336835f0d95084615784bb2689081e039836906d60b74a5e41eb8b8e19d20edc40103cd04ee01f92fa81af15cc65a40798fe20d4a03ac381161101ce326865500e630d48438ce280e701e4328865521ee1934319836b06be01cc03a824104ee035c1af836b04ee090419b8335051e25f415382ad1ed605640aa8c9281af0cdc19a833918a63074614844505fa1f1c147886b1e520ab47978c3e80eb18cc32690f70caa194403c8073066e0ccc06b802f0432087c2b5813b066e0cd419c828f10d60a9c1568075195e344443d90e51e5d01d603a8cf119263cbc92c8f4282770cdc19a8c6b051e0a9c156807518c1035e32680d7027630ba06bc6330c9a194403c835f0caa0da40398477066e0cd406b80e30f221f3c0ed8d211942427c7a141db866e0cd484f8f6e81af19b433f857b18a6311c2b68c29048a1114543407380e6090406b81db188e091461741db81c61e343fe8f590277421c0df40e380524c7a039c0c30cf619b41b4835f06660ce4016812301de05140b186ef08e2038c62980731875038e19b8335213e3daa06bc02f289501e6328865521ee1934319807906be0dac13e836906da038c06b840317be306487e8f6f00ea2fdc60182a712f9035e19b83350276318c06b8c1c82770cdc19a813b188e42743c8878910a23ca40ed8606827700d419b8335049a427c9a282f90956496c3e440e38276038c096c36b06d20d7c1b6856d0805038e19b833501c6311c84e87910f122144794812d03b712ac84f8ff4827715b4631412d81c6456c69040e38ad615bc88e8337066a30bc06bd09f200501e632a864d19c630d403c903b0f1a02ae3fe8f6680f71b845c240798caa2ff203ac6e3087e212c3064073887e243a02bc073156601cc1c88057025501b64ad895d0e36257a02bc05708ca11440e3806d07de0fc41ee83f3276612440f540738246015c1a5805700f6114c231806d015601cc34f83ef07ba0fcc1c8833300ea0064024804521e223ac33887670afe192c16e828680eb01cc06b80e3003a159434f857f00ea01cc06b80e3003a01b402b807b01560fbc1ee83f300f214743b340798ba617442ee407581ce015c036807907e20fcc03a407b80ae0d2c1c8807b040e015c1f783dd051501ee1c880d701c601ec055805707de0f74199812d089e04ec0ed85eb127a04cc87891f683b7129409dc05700e61a7c09d85650afd04ee1f783dd051904b61d3847680f701cc1c8821100ee01ec12984d100db01cc34f805707de0f741c881db025a04ec108831701c6035c187807700da0e9c00e84770aca3d142bd42538632174c23b836f04ed04ee1c881db025a04ec103805707de0f74267830f0992283209dc07300ae0e441a5813b12c2129423c413b80ae0d2c09681db00e61a7c1c88389027611dc213856304a50e26338893d0af504ee02b80d70722113c071813302762ab4129431b8e3623ca129c0ab00e6015c1ee85eb0d3e0d2c831857a84631c7452d4209884e0c2c23b4207884e0c3423b412d81ce02ac02b83ef07ba1c643aa812d040e082411886b10c0229e45728ae115822b7c845841d0c224e6443642318412081c096875500ae114c38c80e701560fbc1ee8133044a0c3c02c860114f22b945708ac121160e242da86d1083a21b443a8fd90f7a1bf431c82528413076c1c8812b0722015c22983331e46039c03b894700ae01dc06b80e307220c5c229831b040e04b43aa871903b6039c1ee83b90412077c09942098412253c58d841d0c223f7c3f292868413052c0a78c2c840f04b43aa805708a61c6407383dd07e60ee41c8833316462e9c1038a9b1e462e7430893a4840f015c1dc83f303b6039c38c831b07ba2c8c3aa8ba704621eec0558ba507de2b8c096845307220bbc1c485b5025601641298225045204cc3588b9c825b0c6c3aa87650e32039c055805707ba0ee45cf83c510da1f847ec8ba316421b547ef92c5040e04b428c820914dd0f163b280e707220f1454c831716a9) (ReplayFast.packedGroup 6 0x129a33dc39b0ec50c2e185867a85ff194c17f49d1859e33624b0c39712c10f4e1e883d2932b1cac4ca49cd805211fa102c71f0409051e1cc81468ebf1d7c74c49b598ce3f9a092c125294d26ae49e90da932b18cc9c9497d8296403a2e6c6ad0b991ee614b87b887bb10941c683dd08e125ae29681968bb7176c9e64967886e4f124aac3ed03ad254634786d70ddd221e2138886929f0c54144494d9f6e4f347bd80f490230ff44084947886e3ea2227c37d089d251612083da9277009476343439e5220141a143cb86fa0f2a494d1b301e924862f78cfd22e1247e124919a923b0d947eb4915a42a13f2487ca0907760f3c50a481b8586206a47cc179027d23ce07994af01dd23960b280f291af140c2a0931a9083140c98d46918d2223fa10fc57d1082087a46ac1b3126d084631c829b04220abc0008f6c91a70b54147828907520aaa465d38b22b51fde1cd87f6917310e431982f311b522ce0f682a726e522ae4ca84f915c121d602394508cff1fac1ec4411a60a204a207c429084e02c2182c3050cfd03960858d8680f32e1c03c8b1316e221d40738b5a80f32d6c5c38b7116721cfc27c89ab11561a241c280e501c20cfc51887d5036201e2072cb8716722dc427c89ab11561a241c2833f0faa1fc407281b101c228c2072cb3909f226ac455873f070a1124207841308222c1458f833501ca0e6c549828305da2b62455c3cd146213e44d580e116b522a609c842f06a5229e1fe8fc290eb13e44d541d183a2414a072c4f909e62d6c4d58b65240a1acc08184d501ca03648f1837b23ee2b2a223c413088d0dfe43a837e914b478c24e4885a26a02ca2d6cd2506f50dfe1bf93a8825f04bc0d285ac83b3076479d48759f5a1f4a1f7c38d07de11c2439c6b104760dea431cfdd2825215e314823b0c59212e5998b81077e2c7240ec08d2955206e1478d83179a42aa406cd4f0262354c0ac8d5500524c7c3c687fd00523d6424094631aa11fde117845689c715b427147ed8dba1f961a582a726551f1e5d98bb50e662cea3e1c58717510bde17b91c68f7b091470a47bb8d661ac424a47ab818e39ca3d3d11121b11e5698f8f2b1ea11dde01d8f170962161c406476597762ef43998b4083370d941b0819a8ec703fc21b8f228ec31094213828e8eb70e341ca821e8eab1a6426d4751895a181237fc5030dc2475237ec36f06c209f236ac503096e49b2369c5030a411b2637094a924ad1a7e12a83248d2b0a6c79c884910a63ca43c98f5100024c7a340c04b0946020a33fc395045e09d233dc1cb014e0322336d433019651121d7c3af03ad198662c93ff193518561cb80f28c0f14142a5918a8bbf177c50e8a210e4a28622efc5df14b61cb452145df8e4e1cfc52345658b5a1594729829b1b5517568ae81968ba700d45c545d180aa165c24c45c58dd251e491845ada53e36aa2d2c0350f2915fe28191670dc21504935884e8af71ae48dd88008acb026c6d545638022125a2a4c029029e141495b45238dd2462a290c08b197d147e45488bb05e622c228ec0312419146e1cc876311c11246219916a88af10cca1f444f8d160f3c19e44038d264f8a086c10d25a1015e07e805686a70fb4921433784e253da188c0f101ea0d2c0b24301895a14fc287425f84be0124023949c84bf01fc040825f1e4d0bfe2369140840f1c8c4da412d92fa0bf433f866d025a0a8c2c0412d825a0a4417e8207004a026c6238ed306a5081e187820705f904b617e82a305fa0bfc0988c2f0ae604b424f94e7060104b618782fd02622f7c012847f0ff22014336836b06d20d7c340836d187e13b49e18c4321fe155470c84db011a14149238b8f025a152c8b68c5285ff0c3c17e82ff017e0c4419b809b17be30bc6148c3f183a15cc8669250866f0c3c898833701360bf21e3c5ef0976206a19bcbdf185e30a460e8c4d219a12ec85887970ff63d62180c67b0cda1bbc62986e116f10bfe18782fd05fe026c5ef8c2f185230fc01293d11eb104b609682fc85ff0bf417f807305220c3c17e867b0cda0cdc19a83332262100c37a911b051e0ab418083c7089e15cc4b1891d122a24a44b386370d161fb2227cc2f17ee316c81d84bb10e50f1e1e3857319a5100e15282fc8793099410d430f87920bf433f866d018a113c201857f061e33f4039863512c5100e201844fa1420bf2201c67f0cda160417e83c90c1e00b406280730cfe0dac252827117e64f921e4c2fd01360d4a1e3c1170cf619b437a8cfb0dd2259a1e2c6e91c990bfe17f94bc874f0cd419c92fe871304644524353822e313218cc4a501864c82181d17d27b22d3217ec97d05224a7c61a41eb8ab233b2039c073052225f206bc05125ee171424e407383d6035c039867f0cf619b41b4835f05fa196c32e86750e221b2499e8303182215ec18c8cfd15d22bbc57586190e4e2adc1868ac88607035c19b833506060a3a18ccd211e22344218bc87320750bf606b865b05fa0c3e04d8c4685fb07ac2f786331f1a035c103c09b17bd07ae03980d7025b026c62640d7840e01cc17e8657062e035c8898319003e32a47698ca081af0bf418b865700e6035c6548ca11e22326206bc2fd062e0d4c32b80d7040e01cc2ac812d03d60114811412d81ae081c319812d20e640f40b3830f070300a4769430f9a0a344c25992c2825b)) (q (ReplayFast.packedGroup 6 0x190c56d4b9ba1ea4c0a586d1fb1d7d2b068cf8ac0960f0a9c57344a39f92128c07b4adb8ade4b7a56cc16d28211a06281853f0dd2143a2a3c1190a8e13f22afc50315b1128e7d380ee8027006c009435d8dd231e20a4c169029108a62518e2e842300bc13581230d0100f614d86390bde0abc25d869504223d444408f1515a24dc430e82290abe00f4211835c8f3f07b424943c78f3e0f1a486ce8b02aa375a1f3c69b07cd241e5868b07167d236e0b08a408de31bc439948ab91562b6a378cfc514090f4e8d583d30de21cfc3968bd08de30f4c8d58b470e4a2d0a1f3c6d907ce1bc245cc8db121a22e4483490d92560b9c486471b96fe2e0c38d8b8096132ccc5848b10971b2ccc39c8b80967b058c0918e4693bf1cf45b6497193be2cf44b6872512e1277e4af895b0e4625622f0d45f0bc104361c989de8027004c0864a019ee628025a0c73517192c3639b8b4094bb1abc5864a098d662822170c36b05c10f0e52e9068862300c4188437f87860dfa1e3c08b078d0b861ba82e0829b1ad40a64a438cd613b2483c2e9120d136626c815902a236ca393cb6d165a1c9c03c44d99bce053c73843bf877e285a086c4d9021928761c6821a89e301e42789139268d13c65b88b6f0e362db2086c10d09e125ce04d8df28e671ccc50e87370e7a25ca50ec92d0e5e24ba500cfb71f0a086a4bac7351401070685781c122d21cfc4ba45cf8b9e281a50dca43143a294c39f8a1a943b1d0450e4a439486290439e8a18973325b44b8871b12dd2cee5db8bb50e422cea59ec73b0e5225d251fc92b147e25ba564c013285528165648a050e7a1cac4ba4a0592da1c9c4b8473392de25b4399892a94031cec3a08b4893cf2e1439d8b8093af275c50d89e705ce28124ebc9d705d60ba44ed49d793ae0bcc50047c78f8e2cf45dc873d167d2cf639b87350e5e2cf25c6c7410e522d325a0c71d0e6a2d02503d1ef140e45d4496431b91e20c6c47747658eca44e45dc872116792c6635993f4959324ac4968723126116d601891e68b672b242d985b50b622592189c31302b2053c73a4437806240c2219c437086618b2586c6991f5d2ae638285570edd265634c93fa87a746ac7d08bb30e4e2cea1e0c3bd15720f4c58683c116310c0e8be83031f3a26543978b4a96fb2dbc3978b6c877b10e41de8ab896f303340188fe901ed2dce8cf8e9496d348c4888915896cb058c7724b5ba4d22032593c4dd22c517562ea80ac964b00ac91e4b238f1e3d749f9412182420dea590c02d15312c7e1229114963705f429b4b1386ca13aa08ec0310696058c08e8b8c95832b0469d4b09879e2e020efd15303be09da2c9c09b1a550f5e16b906f20022f34825423f8b2605748a7817723d5048601683d6810f09c47a2808721e624f409081291e4e07bc11f4a1d8e762872578c10d09dd0cc60ba833095df437c64a4aed83064182574d30923a12b96222854f03712b8e047926f0ac92b860b38adf8962137c29f8d1495bb11142a78b3a95b3055475d4ac1958209146984acf806203d46c88a569597059407b4ac991da23a42d788ee95871c142a985369583467c11c4abd804a48ec23f4abb85420a6c0384ab7829e2032559c1e30fee079a191c1e303ce1fdc1914ab19ab62212555c26315552abe7238070955b0d2c0b18b92847b08f42cf4aab8182390a54dc033005e479a54cc0cd00392a4e4e8837a820b07b4082466d869600c40f682a703ae22cc37b92e307524b8424890f10cda03f4086810e951f1c2c4334a8789ba4afa541c505293529f600992f294f34a3492f4a1182ba36e212ec25d04de284253ad45f235929c606680f494df49a46d64a6ba4d239620dec24105e606f4041491f804a247a32cc65924bd296e2b6847a94af52947ff4a55a4d239b2528c4750882248a527c263286615e2526c04d0a39292e1d690c6949350cc6f64a3582ae4d7a3a8c6e90ea228d2523c36f135511065188ced088201c251fc72112e128ee4078df894734d9c69a4143820e050a51bc50324a6347251ac6e9207d28ce29b939d0a6528c621e8d6e826f3c94004813685970b2c3b08324945f18b40538536945b053c2b24a2987520b4c145423fa1e208fa511d2b908f528863298f68942b194c66347bd8c963a7236dc02b0f79094613782508bc30b34058902100322d74147804d0c9e3c6418f85e1064a1b6c0c58e13042d18be358862e9427026c6e34a11a3fe2212506c50508211dce0ac90ec866305749d9432f865e0cc43b949198466170c7d941a3923206ac0d381a312fd282634e9094940f1c84393897293ff13746af49fb8e323d2a11ec237047a00724b1c4351ab516ce4b185b312d927e6281910c93eb19445d6460d8c1a27d415282a713f208e2306c9f5054a0a9c1488d5f13f637744ff8d9d007e12d46e6856f1e22460c6f188010ff221444028ccd090e16142d5860d028219443148705157527fe82482d71e22378a4fdc9f513f30a44843477582aa3fb42b24247848e1dd24fac2a51bc20a9c7b281be93e700ec2818e6093df467c777824d04923ae21f2c28f07ca0a224f6c2ab275d27ae1b2907a93d3190c31c8efa93cb3c047858eef1c8a37e414d89e1855e00a48e2407780ee4d72223c2eb088d277e1b1838f135527660d5928093ab195c37949d386ce0dcc237476380b2) (q (ReplayFast.packedGroup 6 0x3ec6a94a6b90aa053c5354d579bc2373448f8d329947355c6514dab8a92399a6abcd571b23009c25d8d7fa25215cc2f7829f2a0d355e0df802908fa1fe4402935119bf356475b4ca39bc237347ac87f9100a4d446ac8ddc862f0a5415784bb19be0c5c6c54c9f852e15fa310c4dd0c412f1e09189a68b4b00842d24261813609825aec55924e90c8e1528322941b1b845e3856f27362f22423d0091c951e0e3b7844d0ee116b64b6939b12dd098616f812d193e09842d68783108e1e0c2f784bb011628345ae849f29ce48c42b984111002140c4288e4b1bf92d766fc8dd5194528362b98844908f168425d808b0bde15cc4238411053a14142818c7926ce36d2422cca31a711e0e06384bb011649a42aa8e730f0637546db85ef14191e0e23c84bb011617bc2b986351c1200d4011824916ba355c32e8bad1c2a1e0c422910100c1355e5068dba96bb18d435c8de48b5b022c2d682b516ba37c4690c5ef1d9d2d7606385b71b56196c04585ef1afe31149188573103a20046da885102ba355c72590f5266a37f478c846d16ba0a0c19245ad818e12ec04592690aaa34846c8865b0b5a36cc2f78e048b5b40dc70a880701424bbc15684dd0a6a14cc0be81831e320c942308467179a16b270ac7fb0976022c2f792311c1102863cb8807014138266968e058ae628326c8cdf31a7620746db4d218aaa168423c84a729ce34842b6854b16cd098664f84bb011645446ac82611b563644609c5030bde15bc20842619ab2048c8a88c9f018e12ec04592690aaa349c6b782611b6e37ac18985ef182537967bf8e4a9a4334846fb4dab92e636567378df89b2309846f84ca38a0610420a1d2bf028614da64fc0c7011617bc64f8d3114de36440df865b1b2a374424f8e7329ce4c8429e8dd91946374a6cad24724a936465378d878bde12ec045856d082129be282850314dd328e37086d4993f17bc25d808b22a235640df8dd1007e4df44fc850514df29bc6e94bf9a6fe3d6253fd45517f2009c53f8ca3193e024474a4a7fa8aa29fc5fc4d0b94fe3bbc7378ee8991b3edc9e680f297f31a5474045a5a33e16925facd6717f22fd40484a7f853e211a51dc2a10129211e31a802b12411b0e32d8265005e03146738d0b094a33e477c84d10092154c4d58c8d0d864f8a1bac3750b323f523e0d3851f4a41523ccca3b1be5186e57f8a7f05e62bda193c03f0f323cba190c16d0c35015e16f830f04c600bc15181ed1922415419383210ce20e3402b842722a5186e0b48db4856b34dc7378d38826b06fc69881351ecd050e2188142848f18d469d42278ae200ac2c384b30bde18d442c82b5208a4604423861b0f8210841138041048d35d69d88f1e9adf37cc6e88de700560a74769412183da0a8c84b9117057e0af40904d619aee35e47378d66928f251c29a4d55a9f63c526a8c4ed134d251e4a385329a9f15c41228846856b216482284b30c6a161c2f7861b0842460401f8043056921662b688589a4334fc2db8dd89a3b4ffc6204d1b82ce34a268ac09b1d010c8e236925f18ce0c8a689d4d71d6d34460b58a68990b296c6fc4bbb94b6378253cc1611775160633286710b02499a087c46105be0c3c881810e8b07367414c8d9e8753314c6ee42ffa57a464212dc14521ea39520edc65308c20bfc55c81db0dda160a0edca7908c20bfc2ab81da821f0b0c964846101820a941618c8522ae0c7400d80190ace07c41d4825b0c623c9c0be810f0a560792686cb09170a1cf459b4a798ca611b4382855714f12cf61548b3c87b7468c77b83da9a134d0c5904d058dfe3bc2680c19105a63ed25adc14f16b533ee9348d2c99ef21fc27c806299e3123c2994ce9891e45b2671c59122c63f5427544718eb611c2092c0ad00220492310c5850c41336e0c5887896bb3c6432c464f8c9e449a40dcb5d1035334e04d8d3499a304c469c4cc7826234d265fc14f02a234d265ac09b1a7532be9348d5298e3381c63892b0985f30bc8a0464b8e0a192c3144ca990aa053c7364ca185924a424b1c6af12c5326e012946a993305140a587851b65324e0188a9888c7118c7204c91a17a334482a4915a786137c48a4c8986ea51223fac6690fe9320e9b3807082e342d46984115822a05c201cd02d262d00de01c8037082a3de25ddc34b16f1214e5dd94428fa318e496782af10a61f448514c818dd210a62b98f5929722004256941e884b109421493c098ef09142b7942298d73c9c0f24c6581b60072631c02f288a01f2630c54b0a2e3bf44174c5b853e421a048c29b007a024262ccf892941314e14c829b1bcd00f63c8803d0f11311e7bd91b31f0a3dcc8f44bc78d7215bc5e34c438ade459a5d5c4df175530d697086f698633df476843b18de60ec43774c2f88ca01c260ccabb070130566338ffc980f155c6034c118dd21414608413b82761fe2609c6e90a0a12ba608c56d1445301e2328c06981700a42714c0782464cda601d2e920352ff628285031cf52e865d090ee97ef46149a84bd1804a47925e2c7f91eb12f0e00081089783467c546403d8f9e217c794803c977b0b5ca4b906e977743d489f941a976f190c5ba4ba9a30e3c825d3c2d722492e9636285ea878f0f1c8bd4ba39eb220ac3404ba18ee210ac3b34b9f811600fc4fc85f3173b00fc04584b11e4227e48de830095b7) (ReplayFast.packedGroup 6 0x2420a1c0850bde060c04580c70286196c13281fb02ba14fc90186d50ff21ba49188cc682bb060c0a182650cb604c416f812d018e02142f780570976022c6688c4524621fe43ed85051b6a00c48a7815d019a05cc0bb83631ab64dea0a1c131010a17bc0c180570976022c30786210a0637e4642856d0c6a20044288e4b0c0a37f437482a918f102160c18057018600bc19480850bde12ec045860f065e1184281920310261fe44048a5b1e4237cc0a18ee888c311840a180970c1e279468588070ff64b72230cdf11bf22fdc64242a98552118406385590cba3b340fd82bf1db115e62528ef8865f12840258d5f267a2fcc6ba807e8653060c1318b3d03060a8c194857885f715cc7ac829d291104ee96786e9157d027615785ef0c722204304937105f64a147ed8416811f17bc79a4057811e067c9558056811f025c0cf80570c3e026c2d08029013a07d409d84bb011644a43fc88031e521e4c3c3863b006a215494f8ff5065e023c0ac82ad18e25084038463b8976022c2f787db0a0a32ba30fc19f00ae04ec04d8029013a44a43fc88030f0e187c01a8855253e017480e814502b20a440888241155d187e25d808b1af617bc1c087db157614146f2413b833e04ea30bc02b1a9d17860b088528b4b0a5c63b458b823a162a208c29d19010c5e0178c4685c312c490342b39ef6323212fd0f70bc108461b182e083e712c44fc415d82ba2e6a0bcc63d0db504ee02b811502760abc061890905be183c0a180c3005e012c5f984a11abe4cf49f5932109ce197c42d86751e45050e0148695053615b44f08d031a0e024209dc115057a04b408a802f00ae183c061809b0276026c01484bb011649a40a18e6b225217bc8b041438976022c23e87f9100a4d4462f8e668277012c18b4057822a015c0a181790276163431c8bdf093e1eec15784bb011607cc93482111a5a15dc2828839249234d42c283af241d04ee25d808b0b1a34dc09d847b0ad649a4108cd2d0a0a50a441c8d3482f3050c2c68cfb0976022c282825e8287030c0a18085894a02120a1c60f0286084433a933c8287050c87f82b28287030c2aa802f0c1e07b41598179257e050c43a94a3020e216c00e804908b231aa159c2af0976022c12f85051b6e187c6d9425f8bde20e4208856b0ada50a46f54057822a12ec045812d00ae097c15986170aaa1eaa159c4bb0116185c2aa860f056605e4a5185370b4a10c471242b38976022c2aa85ef0c42141481b8db70b4a15b452d82b31b75188620887db0ada1fe49188cb48b4b0a8c0638d6484bf12ec04592d90b4a18846ee8d3324621fe4794880524d233346d7850504be1f6a310c60f0aaa031c32d903704ca0a8c0f69117057e472c712865927ee10c458d837a8b4b18846f08ddd0b4a34ca310c555094e183ca73930d00620a8c712911708620c2429b8533192205f433e84ec8b4b3ec49a84057825a045402b82118422012c017860f0186339c18bc4a11abe4cf45f993eb2642139c791885b0cbd015e096811500ae0af613580c326dd0ace7c48e4a80af015c6f08ddd26a203063c0880680af183c13180c30aaa00bc15181ed00ae324432e86710cee050c06093ae83cb2aec81d41e192ca22844ab40c19556030445984610552098c0f681e10922098c06082bd057e53cc7938def08ce07942649118828705e40a141158306045404e81831b7a371428182b18976022c2f78bf884c33a4c5d48e90823712840258d08813b060c04e81159b22322c64380290122345204ec1831b7a0984697923110061e1c3fc8f29006a00ac6138c2b0a3212ec04585ef0fb61414858809d00ba0ac4159811b022909860c18dbd04c21294a2785731eb236fc40080c50cb621442688e4b1c7109860c18261013629fa130c1831b7a371c015847d0ff220149a88dc304c2247c69742619b8e15c4015933d0b0a09846df863d1a9d098699e85851b8e03140168bf30482386a0c1c2610306169418b8e2f15d200a43108d551ab2330c66080908c4300a46648cc501210c5e18b944f055e12ec6e985030a7e163469882931bb2384431f863b1abe188499e463ba3fa37422d2c26103060c5c2d084bb0b4a18ec7b28ad0804f009c6bf4ad19ace32dc6598fcd246118ee18b85a5052633b466f802718ad16960458ddf0b4a348469945a5852633b431b8d56862f12ec045863b15a238242d283170a0649022d2c5a517e92b4631d8c1315d244a43fc8f2915a2059c6ac914f1c09304ea278dd3037e140c6c3463b982618ec7b28eb90a7e21542a481591906396231dc2791bbe08e46f08dcd1a6614fc2b8923110021de465185590c7633b2651ca9d1ae22a5a609cca31825342e77793511dcd328e6518cdf80523ae45d48cde994735646854c138976022c6ef8de1182637320c1c2611946060c70a8e2d1c5f16345748bf580522fd2716c58d289e34c270ac2af01862426252819d1211060e6518261025a060c70a8f6514d5385625d808b0c2f34cc91887f924d2317c6d7425f8c2e02720c1c5550186129481b802d0246097c0c18537085607926abcdcd028217bc7ac85732629328e6518d571c1216945ad88549c13513c0df85d31a61355e6ab92691ab22ba4702c1bf0fc60adc72e4d57855e513c0df8d590c3e3742651c2611946355c5359269056e354c8d78e6a9bcb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x142604b84e51abe1284947804905be06549b083210a12146e2a68a69099e29b4321850ba45e36da284c4a10ba21eec947804b005a19b479f44e5819a05849f692af09c913fe24f859122c631a426844e5805a4cf46af86b10b2e139487a837a89c71e6432184e30a122322271c4ff09c6233a284ca69099e29b227fc4cb099a29ca271c4c911a112ee6da880f1b65118e32185a4878f1ba463e41499506209c0a443c591a2230c17988c6866f1a849fd432f930e29940d689ce864f194474e42dd8aa2420a138cd3b17a237e20a1c64109c5015e26f80568093480401e81431bc6050c900854d12fa36bc0248bbb0ffe3d7471d8071252625f428d8dae80934974699897d1b5e1534252864d251e37741388a7904d601c40ab86e91c763934024882484e3373464b8c8282e30b0c6c185671ed1050e9008171007a09c4062802d12fa36e40a18dfb101e37d419b811a828731442a681431bfe296c3ff8f5d1c764d9c6f641438d86050a138d201025a0b740b8809d005a153419383c5065e296c3ff8f5d1c7609c4062865508c50f160628ce70942357c0258cfd08f22d4c7d3807e864f031432a855b09a212841978a5b0ffe3d7419383439be21bfc6fb432f9bf2203c4b942dd82e202740628655005a0b2c16e826d818a19542508d5f0f762fcc26884e70a5609b40f7862c85bb153416e86f3065e296c3ff8f5d1c76312c43d432f8a9a37ac0ab90b5057d0b764be82dd064e37dc37086410d7216b2193ca5b0ff220146b542dda6ce36da0b8d25d007a34f42a6897d1a5a05c464b886919a50b2e38285530a6e134442b916d094218a408587a8858f190450642afa7022092138cc790307203c6f3409da16a027208acebd18b63bd2024c56b058d011e32a8263018a12947968ef90092011c0938cd4813b195406284a504e23d1462e82cb1929015e243880b103e13fa01ec03d022a060c1e280570976022c04e85650a0a0adc69785ef10721f6c6e087f92866296c1358dc6813b07b401880cd25262a64019809d1a5e370443592cf1c1a370a04ec4bb01160a6c7a887970f3a43547f187cf10be024c0ac809d0bde44da0c1c057007a0cba090cabb29ea01c2048d213210901ae03584cb099e2d52035cb91099a2d4201ec343030617bc02b84bb0a9a1f440ae944f00d600f404881210c1e50a4a19826b1dee36dc99e87e31b650486a318694812336b46368c6f012100f672a8db118e631d401e92a080d70d0c9b38183078e513c3e886390bde0abc63c85090a16163406681210c1e025c718886b03da379c5908327009201ac26782dd15fd16360148a9b0f29142e0c187d1289e14241e38c79255630f461d80cd005a38c443581ed1bce21d43f194451bb637aa284ccb91b9e32f404843c78a060f1a1a1c5ef03060f1425d854d02ba0d0c6968bed17de02421a1c3c503064d9c2844091805202420c1c50b024212ec900854d0bde05746d781831bbe0d0c28dcdcd0a36055c6414343897617bc0ae8daf14f201c43748e3b105a209442880cd0bde30e417e8e3103da21ac5908ddd21e20d0ca4c90968a3710446414183824212ec045816d030646d44ff8ddc8a170f1409092011a6514263e88d351802301414d803d26e9118631a8968878b163402b925d065f048408a83299b7e215494f877525262aea187c657182d0aa608c854d20f107ee3da93b88287031432d84a509a209c416f830f005a32540a18bf3148d048604d812124ba015c09085ef055212ec045923110021fe442887db24063714197826500ae0ca46e184bb011617bc09092310ff21f6c2828565185a0b7c09681fa865f371c31a856d1ae6392c2848dcb0cba154c5d693e117210ca602b84bb011617bc09092310ff21f6c282856510061e1c4028025254a0cbc088941b06523702197cff902410ca606692310ff23ca427a85c5028a486409e42a98242497408a4247848e26944db84cb1145091e31994e10992133444f41fb80620a8c0f690551532358c86b412183f6091c09082a904ca00c42a68ec3217a34d42b581570789091e09084bb055215342f7815d1a5a022c1238d3b0c4215b452d884510021ffc4288f5d1c961d443028d3f1a6a142c32e855311b5048606281fb04c60b7c09683290cb6129449e81208653293c0fd42a983f60b7c0968057185a0aa469742b18ae6392a0fdc2b1022a15340fd8d31097617bc7ac815d0ffe34b47ae8e3b147107ee32d82df025a015c30780c5094a09c401684d1066e24f40fd8080856304542a682b11a6225f46968c9714710ac606281150a9a0ca40df82b11eb214143ff8db71eba38ec9b38dea8653375423c802d022a183c4be847b0ff220149a8832909424cf45f98b53177e3c7a194cdb326ce35ba15fccfd07890aa6062812184c604820fdc0491356050e64a8f81005a050c15f9383064a146c2128aca8307022c51b415d9c4214420a1cc0f192902160668d7717fe478403840578306015c25d808b0bde02140a181fb005205749309203175205643c487f9263e48c40968d7700e22ffc90b8ab682bb00a4154858d02b90aa62f784bb253e389c55d92931cd107ee04281430bde015c25d808b03f6140c29f92030fba49b43fc885f0dba1b843748a5b246234fc69a8d3b1a66156432b84651c1622020fdcd390b1a377a0aecc0d1812) (ReplayFast.packedGroup 6 0x45e0718049022e094c2e98dbf04c246bc740425384a634ba130c0490651045e2d080e30092195485a831f01363da46de94550df2296c6978585005620043fc8803006a0924812877910321e1c03085b90c8213dc27c8dcb142a371425c927881c70124071811704c20afc94783c7255601246de8dc30ae63d6414b8e6f1002371442887bd22ce372a1e3c0491b7e0d7674085731de60f641c642bf9b8e3a54a2a94d484c3038c024811704c200bc0f68335094a4a3c955864d0092370c15f80491b8612d46e28af1173e482a19ad2ab1b8d098601781ed009236fc74a8029251e098474891290f7a1ffc6768f5d0a961b8493985170aca05649498070822f026c08b809d1b8d038e02485a106ba15b452d864310021fe440188510f6e20143c994a101c6370419a8dbd08f20a5c7a4861722ce07a42c28dcb0ad24cf4328859b1b861c147908dc4866b30b419a435d80920d746df91290ada200c3c9838d078e3a0477983d9a6ce1dd21e3c02925262b8a1c6cabb08b601c2130c09904c10d762d080490caa42d418f80c501363da46de8dd508f216147ac87f9100a33346e1804b0942357c8e784d116a614ac7d342618092098215fc7bd1b961b843228b8118622d5212dc6e10c821812129d3d31ab9052606294fc81f333c43144069834625e403489ca8133357c249933c80cf127c6794049809200f4033809901f205241e381351ced052601e8db91bda15340a440f98132019c024803d240203e20a9c6e907b103e66f6854d0dd20a640ab851702ae10f4416882f0fd61ec41ec8d1b266502669b38067007a01bc42a803d00ce4d9c4be8db8810712848b7406f829605546dc4069822206cc197406780920b7c04b80f902a6019c23a87050aa601a4431853680d30b7c23a85530e0a19444e9842522da414c2378363071a0e643b3899505be2b3c95e82ab1155019e02480f902a6025c16f806700b201bc51880c900d20afa037c6510aa60324268832103f1019e0a980f900920b7c04b808300ce0324037847513d61944382855322da134431484ed094e1724852406f83f228c415f82df00d312f4528406782a603e402482df005a019c23a89eb0ca21c142a9916d04fe221c31481071fa228f482980f480cf054c07c804903f228c403381651caa22c42608a1680cf012407c815303f228c416f806f098213142638067257a0aac5634067819a00b40f68b2110ea00cc034806704a646cc5bc821925f203d40a285bf213618ac29a82ad02ce02643cd87ad0a9a06e2129cb2b1fa22ca2037c1f914620b7c718806f257a419a037c02d03da2c8443a806f125a1ab418b84a504a62bba037ca51097a01bc49384f9113507e632887050aa645b429b905902164532041c2df03f24af41558083019210a412d408385be0aac95e802d267a357c025928f094221f4358859709ce3cfc26284c703060dec0938083239a0e7445589950ee228c4563425b946248d20fcc2df03f2032412d843d085211d41ae8922885319442a9832109a10d7625e82bf8a9a249a12dd2011a6907e616f933d1abe012c94784a110fa1ac42cb84e7204e0dec12d8e3102ca060c1658a312171060e38684c7098a10cc29b416d82ca39544584153a4ba054a0b4c6e902ae10a20a9c1f901f2012416f92bd0556054c0b48d391eca35b20b4c2df012e03240b688c5214e23d421e855f1a69054e02482df01f20aac95e82bf030631e421e835d02a6024c3c8878f0fd61eb42a686e902d24ccc1ec81671eed0d766e9854d192d060e2af8ad903050afe016804901f24af499e8d5f251e12841ae8c790a9a055c15f435d89ba4a3c24981e915b220ec9c78deb0f66373a0fcc0f9009207e4138835d26ea2c8c1e38c7886bb34e456c8d3484e30b7c55d82991a6907e601880f90092025c0fc8271097614240a281ed164221d4019930106ba193427193750f222c8c3f58c79087a1ba47bb83d889c715349088c791be20abc71d435da40215343cc84e30ada05b41ae8e4c8a1307e425d80970a1112ee90084ba8a1307b4018887526023e62138c29918a6203c63c41f9a82a357a0b4c2df087a1ba40ab89f113fa1a1c4fb40f9a40203e209ac54d0a9103e602482df012e05a4064854d26ce09c40fc81350c9a142474e80f92702146c37c8889088a1b8432287428a1325f46d941358a9a129c09a41f9809205a416f809701924d9c13881f909ff193427f41f9809205a416f809701924d9c138854d0a1204d649b85530a3611143708923127e0fcc1f183f71f7a24440eb88f7127207e409a4509809205a416f809701924d9c138854d0642146c22286e1097e1914495896f0b5a25643af86b903ee1422190c6510e0a154c674862884e30b7c04b80c90a9a065419084bb119e156c32888d10c8609c424f88c88a37497469f4509916e14242a986430c8a3802284c8b7099222ea0b4d20102d10cd60eb83350cd905a60b4804926ce1424326897d184630946d9866d27022f146d6450992fa308c6db8c251b6615b452d866d10021fe46d6885127020a5c8b386511b7512ee25d8321245d05a6900816885971944165416989ca12843dd928f1abe4cf402485090ace16142a6858d02d2142c28d86430a5a131c5b5458d984636dc32186170cda36b22b3c04b0942174416f802d251e3cfc3dd887d0cd9)) (q (ReplayFast.packedGroup 6 0x1644130833b025a48c43fc87ff1eba043c27f84e103060abc314410fa2c6377c67186d3060213542f98b54810b002c0128049010a174c91887f90ffe200c7948f5d0f0e468412080c11bf249a46db8505286637ac18992ba81834bb43408db7252637aa042c00b009203042aa90b51bc23d9c3ff8f5d02860a440878ced1402152c32086b90109043e2aa865124c61c140878daf0a0a14540188145093611941a58ab9251a2b2407b93791c8d050e6f0802503be33b40a0814283bf37847b387ff1eba194493187051b5e14140878515093618a43f29429033b1a5c7dd410f8dba1ba461740c1804a012404590b51bc2377c7b3853f0a0612e43fc87db26361ba40a085fb0be601c42ac8651160d020e29f85030da64c6c2f98bac8017043c060808300164aac02481311ace358414f8334821f0304041800b009204c408781210ad65354a6c41778cd64592090c49f0ba2164432691311e82178a087c0c10106002c67e810f29aa0f1a087c08301820124098800b06ba5362060c08300160124698810f1a6e4b6415a84b51eb215543fc87ff100a3d7466684870b0a137495f8d2d0182141432581711a7d043e041800b1a6215cc5ef80491eb220043fc87ff10a23d74060864d04c2127c9c385911a6617447998053052e459c69f88d30ab2192c1e18d390dba0c0436940c18106002c6988f59100221442b98d3b08f203046998279052e459c56d86511a7d0306041800b1a623d643ff8f5d009219540638253095a05c469f846d142a390469c8ba3198d002e02480c30016021c08780c1094a04849558049026200a401e89390ae63ae45d48d128243002c043810f0092030c326819d0c5618b425280c1052604c467789190e261774469410f88f233f402481310052030c4e687f90ffe200c4028f5d0f264c7c0878555065233b40908177096a00fc24384dd257e077c12292731cd509164e688030f2600a414f8095028a00fc25a87f9100a121c26e931f009204c467688010ef2190435c85bb0c1a0acc57541dfa4e639620bbc02919fa27344018793263e01240988eb71dd20a7c3708316821f01240148cfd139a200c3c9931f025a1fe44028131021e3c846708eb9071a3bcc0a78123005a39a48a785f9019a05dc1a281de821f00a44e688030f264c7c3ff8f5d009204c4773853f22be0e346d581452539021e6ac8048801701240618d590016043c2aa83290182375423d87f9100a021c25a803f199a121c2c284dd086612fc9bb8bc682e31b8483240879be6190c043410f8092043c149864d094a067431687d9051e00647a9410f809235640058dd508f205c423d87f9100a01243218245021e333432885850867067431542458c8637c4043853f0ab227d20b8c1bf1b2a37ca087c8010ff21de44028f211ba62c7c6fe40879ba237dc7ac82450af5002e0248d59010e03046ea847908f620043fc87ff10a220147ae800b1be637845f88ccc80170124194800b19da05042a5938b04b5002e0618655021e3da4379800b0b0a2f2466686411bed021e0248d59025a109432a80871baa3da423d81710b0a1fe44028ccd1ba237c45d18de6810f19540618086884b37346ee8e6f1bbd0abe38594ac810b2db44ad84cd1765020e1578083010a4aac1e343d98dc2152c46543c7809204c4014833522522aec401922d1bc90216955808486bb00a498f878f1eba1e2414d90871b1614fc28186d30bee5352042c049026200a46bc8085175235da042c049026235e4241853f0a0604b409880290a924c6c6a986e901090cd65ad8fce8653030c19a42af8106012485a80c3057e0aba18bc64118150abe55d929e8183193418c408381062f845f18bdd17be012418b864d018234dc96c815b1a7249a4696850502de34d465f86e9055e14520b7c031023a025a0adc049033e022c2818ba9173a04240f9816f1e42137c00286e90dce1b7c0ad85f1100e134c3d2881681830cec3268be317be030424f85911efa17448b18fd517b61354504901e862f42d46998be31a7615b43218a5b10022144a508d3502c61bdca14943305a20b547ca93e114ad030632690b51a662f8c5ef849f270e16448928b5500a62f6c322822325c22e9469f40838092030c09185790092030c0f6802f057e08fc0918083216a03042aa82cb062e1bcc19484b5007e0d746f08db7062637ac700800b0a0a152c21f8a23167e15ac3b0847086bb1bcc2b68a5b00161fe4402848709ba208c5df8f9713822f2c27c8bb0865337cc6d984d90ada002c2828a2281830ca40608df91b6a31e422a8c10818300fc0608313021103060608f20865337cc5fe8de709b215b43748a228107030c02584a11632020c2e8902901320ca4793433585260b2a194c55515d90afe091803102c604741a58aad223e03cc4798017013e1a646318451287619ca130c0c70caa127c27f94e719e5094e02480c70caa34ec2b68a5b10021fe442886d304b6334469f855526421c1407c84a6810f1294043411782c64ab204bc1ed054e4d8c61a4049809200f404b8dc9009200f404b809b25563a5a071c4cb153d025e0718049022e094c04b8dbf04c20d7204bc253012e03240248335255619340248d2f24621fe49c08dc30b22127c27f8fd5092a46544994253809219545098f692792161404d8d2f1b8648c425a91850911) (ReplayFast.packedGroup 6 0x3e40888d270de637b423682611422079a07cc0c700c2140412082491c06497c1518dd6811715542ac8244810b03e40424087a55601240988029001600f40458eeb096a44a45d487f90ffe3bc47ae92691cda053c2828fcf254e1452042c085010e002c024803d189e04546fa810f1bc6003c6fd92691b72141401f8d3d2462174c3ff8dff1eba195c0b88e02807f378c0618123007e37fc14985791c06375c37081438a9600ac14b82ae807f378c31985a10ada296c32f8801180e2144a508dec801f00fc01e800b001e056a087c65d0cb6043a08ac00b007a02140438049022a378c6ac8d3d0ba637fc24f86571c061b840a141158016012401e80c71ce61974087cdff1c061ae4370854b172a2ee42ed8b6e810b021407cc0f9255600f4024800b013621540a78a5481f300f4005804901363d94189929f05220a6c55d932b06963af2042c085010e002c01e8df501f634f4691923101f237ea07dc00b009200f406184d1094a37fc52d87f9100a3c849158dfa810b021c0428049021e00f4005809b01f6045426841c58446162a08acf65253e215414d8abb028a053c75e81c51cd903ee01e80490016026c24f929f10aa0a6c55d814f025a33ac08a834b1cda03ec15a40858092021c087800b007a02146f18d3d006a174c012923116d237fc3fc87ff1006375c24f8f5d0f0e3fe408883011bf649a46dc850502e2380c18b846502c60d2c1638770860314fc2818521263617cc5b5410f818612842684085801600f40438049018e39cc9868dff0942296c69e87f90ffe20647ae810f0602380c370854b01090c062368771270a49a46dc8301062f52dc6f64301854a4caa087c00b007a01246fd8245097214fc281915f028a043a043c087009215542ac830101360c4e0149129001600f43ff88031eba1e4c98f8d0519d90c06005803d1bf6380c6fa86e11739021e0248555007a002c02483170992133c2ac8301010e091494f8313127d0c060058049007a0c0218bc4c5009215542ac84bd010e00f4005824508324a7a189c6e1053633b2180cd5901360912163c0f30d26426c2b188f2856b07b40188163054e50cc251840d07b61bf41ca88a4848b34f46fd8e03004a0912157c573291612b498d42618a0a0544a5a42538d2e23ca122c6e111ad0716a0d81c51f310856256817082df05bc4698011002e2d948f141f98cd615d20f5c6e9054228ec802878f095a3d743b941df852e310a0edc33b2959050606386550aaa4c3423681df03b610a40fc40858c822ed2041cbdb0785019e24f8ce30cf219ac8b19361270e014c00880170f7617442c8864d00ce44946798bdb0c52258c1e1902d022e1bd2033c64d0ab2019a005c083255605040058083013601247b2808514d5050600580830282028605081e58f2642720a0c00b0106050404d80251eca3ae4918929f0a7e140c3fc931b0bf614820a0c09b010b0214050c8032461021601280350f261e1c81d81e500be07b414889448107002c04180a1010903e691587f8814301242aa80a1018348ac92a40a18092155491892690ff21ffc6d98f291eba14140b88df70e0a14dc20f905a810b002c04280831eaa02846e88d231ba5028604280830016174c91887f90ffe3ca47ae80a10c9a03046fc40a1a4621ffc7ae85d3009202849268df3187e37c40b786811bcd02869c087f8810b020c02480850aaa05040508dcd1bba03e47ac40a18282012404285550106002c02c8655261a129c91887f90ffe1fec4028f5d03be07ac25a80a083d737dc6e8854b0dc205c428b84ad0a0a051417d8db311f20eb46f341df88da074e32585c91571028605091bf0911050602480850aaa020c00590b51bba48c407cc7f90ffe20147ae92ef09ba4afc6d7850502e20c9c67640858106002c04284250caa48c43fc87ff100a3d7407c8343096a35a424440f9809248c43fc8805018e195423680f91be212d42448585144103e691887ff1eba348c3408e411bcd021685a8ddd1a46377a041c0850016009402c804901060b7c2e98f55037e127c090856b02ee11fc6718a6f0ffe3d748b981711bb1020e042800b006a016402480830aaa03e4130849f024245cc8658ced0282050e2a58b6e81f300946ea847908fe200c3c381431baa155432a80c7261a03e4214870b03a638042a586e1171e3b445d841d383a6152c3208bac83a7009423f88030f0e1ffc7ae88010ef23764124806102223da42c292691a4e16e46dd887b09f22a0a041c08500160164024808304c2127c090817719c5020e042800b004a01640248dd508f211fc3ff8f5d010609e411c8ddf0a7e1bfc0f58a9c8107009423f87ff1eba01640248655018e074c6fc80830ab2077a0e9c049018e1954012847f0ffe3d7402c81d303be374c1638dfc83bf1a0437f8f69058621ec2cb82a5272d074e02480c7004a11fc4018787006a156423680831ba60924030811103ce349c0a2841118f1020e23f80830ff1050e6e68f571bc1043e063855908da1db429481e2810b002c02480850c9a0cec24f93870b22458c2e887bb0022014c087814309fe13840c186290e1652b40e7d1d9223e073ca264143893e458c024864d004a338c26a923116aa24cc401878723423fe412082ef05e604448988acd165208540e980f2821f4e1c02980490c9a127c3dd85d122c6))) (q (q (ReplayFast.packedGroup 6 0x158c26f8013005a140c4d0817d006604240d080b682fb131403f4013805a146422a84b509de47ec00993bb1c3a13a41b2837114ce03d47cd866b02d609ac0be91c882b7009469181190ac62c9c410403f89761944268803f018e030c25c84d302b645b424d818309c6458c0c341838c8609345c592d71f1e00cca368562807f12ec32884d10b1600fc24d854316d6060c06284d30326138c2b68f6716ce1ffc23c8f5d244e159c2f08575032a34420c9c4bb0ca2134401f858b0936150c5b58183018a134c22a84b50e0e061e69185628307126c2c584b90c8606f40ab814b0ace05f69b38574807f162c32884d108aa1c140c18857146605f426980c50972061c362876f08be159c0ab803e830f138c321854d16d505f68b687050a6e194413f858b09a20164185876d0ede2654932930a82b71944268802508aa031c25c815b093605f438284e30c5215b40c3415b8a7e056a0c3c643049a51ba0adc65109a2031c25c845516d6190c271817d16a2135467184e8820f15b47b3864318b10326370854f0c8a2b7452083f9176900fe22a858b096a12e406484c7098a159c00586e9020e05940668e31007e502c0b381871c66158c0ad8851259e13dc0c984bb0de6153c3228bb4832700b426384c1098a45b413f864b09ba356c2c281cb107a15ac019860b095612b424691bd0a29056e3d7815a807f0e8c09c803f0a6e1fa43f386f9109e222c96784f70e0a12ec2a786450dc9041e2c584b90ace10f4374800b08aa032426384c1098a012408387af105a064c1d1803f0fd2213c96784f722da1c1413f818310ae14dc141939d13fa09cc3628cd729d252120c9c5670b16064c97e92090ae9064e2c5816702b7153483641078ace1ba42c584b9087a012400584c510a21fac967803f09ee0e8c8b687050306056c29b810b020e064a0dec58b097206f42b3800b244e5044416816702d61fac2ba8d29007d06f6262858b0a86130451384c5098e162c2a184e30972032426081bd16d6162c28184b90c7217cc27b928f02c2158c2ba84b1011a02420dec54327ae20b441787b70f6217245b783ed08020a340eb81e90032005423d81bd0ae60a5c01581fc8b932ed41f6840115ce075c14b847a839709cc1d8417d90b64054382827f0c96072c0be909910e516fe160821122363d1c12f80b10032206a2d2c653059a40840588e13009a062434f458380a20752005c00b0b05164e00585928b37002c330458d8016307a2c5c00b1b3115ee0058d4c8573002c15c42bb80160aea2bcc00b1a8515d60058d968ad3002c70345678016367a2b1c00b1b4114ae0058d468a53002c70f45218016351228dc00b17d114260058bea8a03002c6a044ff8016385a27bc00b1b4d138e0058da489a7002c69544bb801636a225cc00b1b3912d60058c208937002c6d1449580163522244c00b1c91121e0058d4a88f7002c6cd447180162f9a22dc00b183511560058c1c88a3002c5f2443f868a43041f2434f869e29f2219c29902ae00fc3f587e9105a213c8a241dba4e21e3c3d681da884f005c00880ee884b00648db441f85ae12c426f853f0a06201440c82e10a4a059c37c80b30c6200cc89e44198cb60522208c4df106e3c5a206c28100390f1e1bd8a4d11090ec632b86c50bd90d767279468866b1ce45b84087833e21ec2a780868653211c910412185be067c37984750882434c09043279f160ad2191cd3d1c9634fa18bc5530cba1342189c50524263a22183c427086a1db2180c0f101e6032c9fe42fb8dd20bea163c85920890ad62b68d7285473f04572426da436140c67f424594be2a240d58a848473088c2f541fb8bde18d43bb41ef853e15bc0fd809483d738ec80492ce83b7153483e41cf946a04c683a9230810b0a6c14f8d6680cf04c40ad40558c9a4e1c24f80110f76019c02a81cf2641015632693870b22127c00c805300aa125403384e124d215549908085030618a438581db13d905be326928f270e164424f8cf3249a032402984950c522f6c67184d126c21d3c2f185eb044605da0add28f019213fa0a9c02d04d904c69c380170caa4e1c2c8902b093e13fc0088053092a07bc38383070bd6426c1cf8928810b02142e887bb270e3ccc0b74121a16621ea08ad0ad095a096a087c14f1de503ee0aa8a2c81f32b0411c40c18d2e0ec2045cf671bc1021e3798475088221ec3708645216e2cfa01ac03508f9021632a930c809311d43798a1e807f10f40a9403d8ad6048467e403590564882007c53f03d5002e0078087007a002c024809b25563d940968ceb19523af4066929f23c22aea007c0850016012401e8c4f018200d46ac8df5001e37ec2aa80f9007d00d6060800b007a02140248d3d011600d4012923110061e1c07c8de317163d548d08dff1bae0904a1989d481f3197432d8e0327363ef46ff86b90a9615b45d740c1801600f4627804901f237d40078dfb0aaa03ec0608d3c81f300f400580f91bc6021436e80491ab234f40458035004a48c45c58f550ff2200c6ff8dd70f0e127c8d08301048237ec9348db904c2292207cc00b007a313462780850dba012406380f91bea003c6fd855524d203ec6dc8d3d0a0a0984012931b296a37b42a581450646380a07cc03d0016012406380850dba356469e8035004a48c43ff8803103e1e1c0458e731bfe) (ReplayFast.packedGroup 6 0x141408c8575007f49a42c54013893e001427b800b08aa12d46af849709a6005c0298025002612ec31b86e10056126c918854b06ba20043ff931b052221447ae85051f06145c2ba856b028a04f4846818d0445004e6af84d30026126c015c503004a001427b85ef001648c429f87f9263652c437480968027357c2698025093e125c02980330016115425a85530a661c2411191e30d8a0ec42b5847f10061e1c02e8111134d001601f80470aa6126c29e802b0b1600242b1800509c6127c0094005807e011c2a9849b0a0614f4015858b0016296c3ff80051eba15d48af81450081011e01f800b08aa12d4073803100c246cc02381f90de63d2c3478ea306c60d8413484db060203d42008ac8808f018425d86e10056162c073864d0106002c22a8b8116b2191420184b91352011c08c84d280c300fc29e84bb0dc200ac2c580e7001619342ad808300f601845ac8b810c8a1c8c25c8b8904ca14bc2f6856b0aee393426d81450296033c09e857480c3039c22a803f0056156c25a853d09761b842c580670ac6193404181f9013a134c0128119246200ec98d88030a0a1e1c2ba8061018247d204ec4bb01ce1934041800b08aa09ac04e85ed097215dc32284db16a901ee041807b02121a645ab407b810601ec25d410981061bbc7be8b5681cf020c25d86e1007e14f4015858b09c615b435c8e4d028a052c159857516ee03045c24083897a00fe015858b001600fc271854d14b61ffc7ae80e6807f020c269802b0b16193425281490972153401f864516d5020e015858b010624ec2b140838056162c005808309c63d9c3ff8f5d0a9a039e71d8511012f159c949857481070094015858b093e00fc2a780428057002c22a84b50056193404184bb0dc2039c2b1849f270e4a3c008805309a6042498684b90c8a025c3798b808213009429e85551082126a073c0e70aaa031a073c08309761b840158109094a134c91880090a9600943fc849b26362014254850501ce4a92084c0830056193425d930d097219142a58b6a810700ac32684550526134c08480830ac6002424d9263228215d423294b70acd020e2ac864d093e16442e88fd50105042601581090e96050480985628283042423285670dba00ac14984d30012098424d92630ae90426015864d0016115425a81090ac6127c2c890131faa2f6c3a28238821300ac2ac87190c9a00fc00481d3093500ae271802b097203fc321800b08aa12d42b68a5b10022144a50856703da1bdc15382d505a200c48d187e50696058c816825281ff138c25d856d14b620043ff88511eba085412d40c59056296a025c66b28ad00ae85a800a803f031487384d2801711ec00f804b0b16002c2b1854d0012126c015847d10021ffc7ae851101fe13dc401878710a20b7c22d858d044e0ac427184bb0aa61064a3384d281ff15d464b88690acd03c67c482b08097012c27b801f05be11ec015800b0ac6116c2c6800908fa089c24d87f909c61554402841909a620749f880e7950e15d2025c47b0016158c00f802b001211f424d87ff02823d7425d86e102e2152c2568505055e0bec2ba8291199e159a00fc01f09c612e423d800b0ac6513c2b98f55052e3d6427b84d310021294428804b018f002424d404ba2ce12ec2a9803e803f12e400f847b0ae2168423c84c709822eda00fc00b0ac611ec015918310061e1c84884d3100221440bc84f70b42002424d82cb03be12ea005c00b09a6007c2c5811908f6002c269804b09c64c74998409982c203ca025c47b0016007c2c584d30a9a127c0118043a462046440188210f0e13749a48033092d007e00f849f08f6002c2698023008612ec370804b2086155446b849a80971b840a184b88087007c24f800b09a611eca738f550971007e00584d308f6138c1248571266220044288779003e13dca2786351c960c9c25c85bb09761b7423686b50cba3fba00fc00b09a611ec271801f018e19541618f690b0a165c81293970c820a9425d856729ce0c845d1849a803f11e400584d308f6138c998880110a212e413c81df15b6194425d400b809635642c5847b08aa007c02185750236054c272800b02d2159a00fc49b1ab2357c26e801e809711ec016804b09424cec67c85910972513c27b40439ab2162c592847a80833e640208567019a00c40048563228e140c28c8455096a010c2c5819b02ae48fc2698d5f21ea4e72021c0cd02e646c2020c0cd006200242b191470a7e140c28c8455096a506c1a584a31abe134c012931b0dba3b247c980ff080e10bc73f913e803f162c281853f000a15d406680090ac6007c3ff881f1eba151c27e918d09a604440a28d5f005a0cdc078401f8012158c28c923108fa134c00f802b013207b423d40098a7e140c22d858d09be039c003847d021200042c58f17016e202c0d0881f09f9001e26f84b10a7e140c3fc87ff100a206440f8f5d1e2e1214170852509f613f428780070012010402184230da21a141c593c7102a1f7c2b086628213348c26980c30a7e039c26f84b10a0611f4015847b02120afc2ba81510acd04268a7823f02ce11ec293802b06b620ca073c50317864ada009c01302b6134a002c14b22aa001495b40138b16146494785630b42156c38c801302122d3c26f84b10a7a044407080e710422894587800102ae01d402b4109a51e)) (q (ReplayFast.packedGroup 6 0x96c493844304a6256c9c2874d1226257c19f8883082d096e3a9845f07c20fc44af812b1236244c20e837f113d094e09a8d3b0d761ad401c80c1032608e469f85530a9a02dc0028d330c86256411f895d0dd234d45258d2d0dbe1b9c45b923917be2f8c21c843b0ed61c241298913067e1f4c3f083a512360fa447d82e305da242c47382cf1f2a227c0d3922e84a70d14549423f916e001401c85190eae1d743a3895b124e4a8c4af86bb0d6e10f40b283ed07fe246c48992c511060cfa11cc0b7026a34cc69d8643000a00e40608719088a1b8435c812108c616b469894310cbd08a60b3922e844f04d469e80b71a6600e406087191d1220b442883231976088e2b58297285234c210ac135007203042a98d3f000a34b40468e890a0a20949238d37093e054a0a4c0b7026a34cc002803901824cb47608d35074610ca09ac039018202dc10a829b0af22aec99681350291085601c81fd97f6030204bc651012d06862a98651085206820f9c6eb07da10048c941e588a6117c1bd90c1206a0f7c69241df8aa6025a05bc593017e446c05b41d58032109c09c91b68237055455b91a9018102de05b811a83a700040f9411b8236026c69c40b7816e026c5f08bdd1a7634dc0e5c00714b502de04d8593017e0b7c096811b1a72140c0e58d3d14ea0b349a79021018202c469b803302ce02da0e5c593017e072c08d8d3917ba2f840e986e91a6a0e1c6988f59000e446c69b41d38bde046c69c853f0a061b54001931a8397164c05f811b013634e469f85030a82072c69e85ef0df618dc0ea803300a2019c69b41cb8b2602fc12f41bd8a7e148a08dc593013602fc5f18bdf023634fc32e855309a203fe91c821101fd046e08d8d3d0bde00e406080bf0582446c0588d37031612cc0a481a9811a0c4a08dc11b0b25068625384d0833712cc1894195a7d202520c9c005007203040a2814b0f0a34b20c8cfd3094d0636a399230830f055464c41838a9a326a0bec8551b7d05e6124824d1d0100e60bc803902fa49a42b48005030314140a78ef30a5200a47e7847d256e2aec3ff854b1eba33b43f6851482fb00e4955800482f300e404d800482e712cc0be4039817a48e42aa924f007205cc0c0853702f214d20bec025231105e68a6805c807306042ab803906da493c99f85348073155c05e93ab1dda02f42ab818129460b1401c4173817a527a0b4c68f0ddd058e29f92b6811f0b5c83787d9203101962448d191a2e019478181631b1e47c482494df19da0ab42528f0d05ae3c3c259858710b2023a0b1c1631bf901960b48064810f00c43cf4065891244bc6c78dfd1d5a0144938878d0ffa01949c38f0d091244bc7b38d8e80cb12248978d8f00ca37f475692710f223c3c0b980871da905ce7878489225e363c0328dfd1d5a49c43c88851017e38f4676408790a212246fe80bf19da0a6c79c92cf0ad650a40434065891201448ae887928ee3ab48978d8f023205cc6fe8ced091244bc6c7805100ca10dc76a4173a23612220b4c48900a2489473e82b71bf9058e918809b10060794676415ba86234c20a9c05110f24bdc8ae810b12d50526696880d10a9050e05e82db1c6e0b640a0c45d017a058c816813d0ab2079a04ec2a102b2027209ec45d017a058c816834501e6109c7be80af1da2524a09bc651284d046e16b80bf1e0e16fa084c58708c103fe7c880cf22360b04253825d0649039e86384312545033e0c894008183030469740c783162b0a061c00722510176388819100b90306955809b1ab902769ba8f5f27ad025e3828a2e81231954192408398aa31146208c4903f62f8a03dcdeb1a6a37b47288de680cf12c42084061a4ee1c5c02ec4350161016e4cd8b2d0352298a029c50508fe2af409b87f88047090c01182970c72016c79c404182ae15342e2403f8f4e3d9a015c08d0a0a024200fc08d24c1004e23c8a8a801300ec55e4005803e12e40098563000a13dc00484e30017296c89d94390ff1002601584d30016002415e858a8013002432b84bb0a9600ac269800b04d6007c25c800500ba13da004c02b09a6002c13580130ac6002424d800509ee007c25c831900c100ae00985630012126c00284f7007648c440e88030aea1e1c9a4803e803f001427b80130ac612cc005802b0082154c02984e30d86134c01d8025246220748c487ff100615d426e8f5d0f0e4afc2c5854d003e38ec1c3856680a700ac32e800509ee004c2b184b30bde002c31a85871ca23c4442c861d09a60a44156826314f5010600980c70ac500ae0098563018e12ec370800509ee18dc00985630bde002c01584d301fe099432d802524620d7440087f9052221444028605268215ac2c2918f079100ae002800b0d8603fa009c00509ee17bc005801309c615b452d88010ffe21447ae825b056a3d8425d86dd0dd20a442b3834b2656162c2a685110aea046c0b0941b19963e62009c01309ba127c22a84b500ce134c012802b2462126c401805300821e1c24c84bb0066195c023805f0b16090442d85eb0d8a478a033c00509ee002c673822904d612e406180618b16153402ec1eb2866159a029c01309c2139c2c7859509ba127c00284f708aa12d4918880110a2010425d86570aa6011c2c594e708b212e460a92cf0acd011e012854d0085010691887ff1eba00942a581711042) (q (ReplayFast.packedGroup 6 0x34320a4c4411651008600080210f1648ca09ac997130206ac4c840fd800a062c07e4125800a02fc18b411b800a062c77f853b0aa6017207ec0bf229503e675a82fe81db3a5c6df8c191d29038e5de800481b31bf47ca8a56810b12840004005810a0012060c0e3151902de121818c810b026c900929f05362aec04284ff252606042b4408585360a7c294406980d2068c19781af0362260a033c2c31f960c7a02ac9711f8a51ec3994049853e00843a4927c803f1a3c366400f85ce2a32000c001016e15e40248495000a146c228800f0c72190c2bd8487018614ac02a816e801f00040248495000a02dc2bc829b001e2adc0148194801f00049b38521000200140ac8049092a00a40074003a2ba4a540574001803e019c0428be317be03040a2800301b234c405b8d33289e34f4326800081b307b41539433069600c4134825901e603f49b64003810a02dc69980491a722f745f08067003e34ec321853f14b601ac3fc80071a6e3f4c69e85ef000652c49da8d2c8183021405b8d33009234e403380c11a7a17bc31c84b701b234ec062c0c522bd03660248d390a7e007c930808d1126223c4468d2d0cae057c2ad4003816e34cc6988297009234e425b85031a7603e42b78f391c1e213400680032495030604280d9018202dc6998067286234c414b80ed00a24e1c69d827901f215bca0e8d3f0ca211e456d40ed810a012469c8d37083e20948af40d985ae02140248d390a0602f47e99001016234dc00c816702ea46dc29f82e11a5a0e8c3d18832810b046c06c80850052012404a878f1eba3bcc8af8d6c810b02dc04240d980ce50a42b5811b23ad023e281816280cf023c02480b700ce34e46998d350bde140c25b82710c7220e4805808d018246a46964067811e0224033802901b2046c04a40d9809202dc3c8878910a2520c6bc92cf18f1023e05b808f01b20a44076904105fd036605b80d901820b5c80d83a30092049469c8d331a6a1ba4913843d02ae19fc4164125816e03640fe411d868e437206cc2d7203602f47e982d9016205d46018bcd076e1934433408f809236346c28d3d0a06056401481bc80cf02dc55d4027a1520fac8db401f811e009c024801f1b1a34f4014829b0abe03040ca857b1a7a46a455b401f80ce17bc013944f0092047469c8d310a0612dc09d8d3501b2030400280491a7246a400f8d2c81b3012469c84b70a86057406c411d80ce009c31c944f009200a414d8121264e4d4c6b6946318f1019e02480671a72046c24a4067896e140c0138639289e019c2848471000a1404044802905364c9c0aa8ab71c1e148406080cd0ad615b408e83ab038a121a033c027289e019c05e80c102aa055c0a581351a61019e25b80270bde513c0928d3100ce03040ab814b026b34d406cd2931a59019e5ef8bdd17c62f840a291a91a5a023465f93ef104a1bfc69f855908ca078c0f3817f01b2019c0ff8d36824b05140aa8ab701820cc491281752256013c02680b1024a10b404f837a804f023c02480b71af215e45ff8d3305fa35f425b8135004e04846b3814502aa056401880c1019a01c405e8175075604740928ab0826b012405b8d79096e17bc6998ab7016e34cc044804924c235e2090c503096e17bc04480292292520c25787930ff202543018480811f023c94f80ed852202dc14d829f298615e2047c0b71a66023c3198643000234ea047c0491a7200145df853f011e19440008d3b1f2e15b45d68b7509960642033c00703a611f2000c0491a7214fc2818bdd17c200145d3906f1a6e1be4003847d0002019a047c049000a34fc07685730ada34c469d864d011d03b605b8d33009234e42bf8271016e34cc0248d39000a327c0ad40c989ba16142454049826a001401c80c10a9a03243748d35265a34b428888290ffa012452d8d3a809308540908135000a03243748d35265a34b401c80c10a9a144441487fd0092154c38c81930b42195c52080ed1eb22c540cc8bb3213608a429a4121807203042a68121042a01aa064c135016e34cc01c80c1019210f469a80490a9a088a064c039018201242a9854d026a064c05b8d33000a089c0a48a19148a1d7409b80c91481089e02480390182153409a8223832602dc6998005265a34b42828513105a214410a81371a7a17bc30482230c0908560248135016e34cc00286330c72509c69e4149809200e4060854d016e04d4699800502ca031c0a480c98c7234f2024c0390182153409a8193016e34cc69f84450c8a1b84064804902920592064c1351a7e1b8405b8d330072030422281210a9a085406484cd099e2cb41fc8b6e8193085409a8d3f0dc202dc6998645007203042228121032603242658b3307f22e0210ac1351a7e02dc6998039018204842a68193042a13140644215899a133c5134121807203042a68135032602dc6998005047208fc69f8121088a19143708253044e432445d82150c9a34f2113c0b7026a34cc32280390182111400282271256434c32683ed1a7a431c10a42278dc202dc09a8d330c8a00141f083f9218e25bc696864d044d094e45b892707f2257211fc239026a001491c80390182153405b8d330aa6195c1878959093e18e469e89431fa245b211cc135000a48e401c80c10a9a064c05b8d330a3234ec32182391a7e154c4ac88b7047e257437386e91a6a) (ReplayFast.packedGroup 6 0x1be00280bf0379015e6fd83271bf1004e0028013017e47c416f80ab025a0224268903701fe001405f80ab24720b7c037812d019e004c0449037024a066c02b86e11bd207564a381f909d9015e002805723e200046dd8df7103a380a0cdc005017e08441bd82cd0c9e0944239819a81130014009806f01560b0404441a9800a0b7c09680bf0422015c8f8800106f6386468e881d18a1022600282df025a02fc06792390422015c058808902ce066c8ff8e19245e30b20cdc005136202fc108805706ce09bc128832502ca04cc2134125800a02fc02b849f02a639ca037c005017e446c03741098a16371a037c005015647c403784a7024901be00980ab033601bc2f7805703aa12cc0848dc71b6e06a47004109800a075405f8211002602ac0cd859d021201ba0eac005002602ac0cd806f23e237dc0ea8df281fb03f46d9419b800a02fc10891f1059a06849a79021151e02c40c989670c5901be002805723e200046dc8dc90a0a01bc91f40ab800a02ac02b91f1000236d46e2814b28fd02ae28c80aa81fb48bc6e140ab800a02fc02b82c11e8e02c400c804d28320a3a046d4c9296237d2009c005017e446c0e986550cb6015c0098dc71bfe36dc6f985ef011a066a009c00503a61b8405f8013019e48e432a80730c66015c8f88001015630946d98db90b6e4ef42c385ef1b5a201c89982551fc60ab407e934d1f3d02ae00081d51b923a24055882883ab1b84193800083a7001432a865b0cba015c8f880011b76380c7008e5f1bed004e00291090caa197402b865b03a6075425f801283ab001432a865b0cba18cc05f805723e200046e98dd71b5a36f46ec81c50bde1bec28385430b05074e6fc8dff1c0236dc0fb85ef096e388492b4013800a074c32d91f1000215bc124801283a7001432d80bf0422015c8f8830904f6068c05841c59ba6375c0df8dd903f637420dec0570b7d068e1b291f2832b1c6c0ca8b890e462e120cac71d0e5e2e1a0c2c7c712ea061439c8731168506164ba8b450e7e2f3a0c0c907167505d6324886110ca1efc3be82b906aa111a0b7c00506ca0dc40c28884825719dc82e8ba081fb0c5407e4099868a026207ec005017e0844186813320d626c2048cdf71ca2380a044c00523e225847fb832480cf0224033898d0b6226f2044c9c3131e169c4df40678b4616ac4c54057800a4f54002808900ae197405f81af23e2019c0cf8ff7025611a48874067800a019c02b865d01fa02fc0d7818104220b7c096816f244a05d42ac846d016202ec0c94089800a019c02b80fd017e06bc0c0821123e20004048816f011206f48fc800523e2000416f812d1bf631147288f9106f601043d0826f0d8a0e8463c4089800a019c8f880010112026c0bccd231be9022600291f1000203f402b809102de05e404484b70bde140c8dc927082f3015c048800523e200049b3817882df074c0e2809b1b8502ee3c18c672125024600280bf02ea2d72033c00500ae197405f81af030208448f89021059a02c431781a31f2216943278091258217040ea4057800a03f402b80bf0caa408400c806680af001405f8057030203f40b780bb0cb61c548f882c11e8e02c400b8011003205d476b855b0de625342538005017e3d1c00c82c1129e13c20b7d3d5000902ee00280bf2236001407e806500ae196c05f82110b3a2c340ca816f03fa067c05d41fd800a2c346fb800500ca07f40ba8e0101620ab417b41fd80ca137c2ad8eb10a7e1f0a0b7c00500ae03f40328195017e2c3432d81810e2a47c4000808903fa07fc0b789f31d6107fe00291a91d5107f6032819f0ab60d440aa816703b5065600291f100023c249e188072352435475992711c0502ee6fb8e011b96137c2c38b5f0992388a02bc05701fa06540c087150176001407e80bf035e47c40f1855b02560e7c1cb83d283a7026c6e241bd813637c202bc00501fa06f402b81810e2a06540fe91a9000a47c4000855b03fe04642a881d313761c8c39589b9073226720ffc09b1b9107f600280fd017e18dc0f1855b1ce625644518b0d09ea254a0f1d1a90009074e0cf81190aa2156c4db41bd81fa065405dc0650176127c0de81c5800a47c469180008177001405f80fd00ca13442ad817501763afc49a81bd813637da02bc0050302068c05f81af04220dec02b809b18a9015e00280bf035e084407e81810e2a068c1bd805722421acc2cd8c9d195a18dc5d54057800a02fc02b81af800a01340c280ac80af00140c081a3017e08446c0837b000a1ab40c080fd0e2a47c400081190aa206bc02b809b1889015e00293ff0d661bec687803b0962137c1038056835f27144d989c70e5e3b444e441a385be04b20cac005017e452c00280bf1e8e00140ba80fd017e156c0c9c005281a13420c8ce2b0009063625b826d1eb5062670093cb1d61060600280bf059206240584179804a348c0478de702ae370a0b7d123000904de09b800481230244002416382f22dca048c2cd0121057e264894b09e6250a0aec8a311360bcc44b415b9b7e09346e3414994c22b1c0d389928043001416b8020818f48e42764021800a031c4d680fd031640e41d3803901663ed4058908f002e0064019804f009a3b140a283ad07663efc854847505561bcc26284c709820a441a38eff1fa22b3c088839f004205246e58dc10dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x86483b82910ad64d4c17f40d9868e3fdc1ca80d912f63df47d183b7121d039609e803102860c4c01c82d904aa014418c82fd00b204b4153942928663fdc9f087c106020a9c17e82d904aa0b0c096830b03da0144a14943307b6012c1ca849d01ca14c44aa876b01220c8209ec1ed02860b6412a82c300a20c6417e8059025a088c11382b300620d1c0a0801d07fe3f2424e844b043e16643ad813d0cee417425f84bd24ee41640c28320844f050c02882d905860bf409681a30629088e0a180511925032e00b80cb07dd050e0a1819b0446348c0d44223828600e40ca822300421094a3f825a8447050c0d08039032a088c12d9367008201c2111c143103a066a0a1c223007209f4113803904ca078c149814f025a20747e7826302860f8213ec223004a348c0f1808f029e09f2111c22323f210fc21b4223a402088a21fc013028a0b2c07d44379a4609da219cad5272a02c2217c167058510b624f82d6885302f420442ff832606847988f1100020bfc0cd4425833e0e9c0a5825a85b7000412982da88474d6c84e42b1917a01d4457417d82ca00c4538413d824a0ac2051c0a301a9025e2a980968027004c0be40ed802603b2071c01301c5036600980d8800b04f40024187830e00120a9c15300090186030800481cf039c002405d80ba001220fca4b000905060a080048287050c00241df83be001220ec425000907960f28004804f009c0024419961a001220bd2e50009104621f8004878f0f1c002408b8026022a207c0131f0d0e36009838c807b004c01e440b9a020012204cfd300090ea600983a8880f3474002440399b600121ffd00d00090fd600991cc87e338dc00243ef8baa00121ebc3d700090f860098aba87bb4b9c00243c9802611021d5d43100090e9e0098774874b28a400243a1802627ba03bc01300ed0e2e00989ea870f004c1ee4379a54600121aac01312390d4600983ee83a3004c0e8433f910a001219bc40f0009076600981d886630e9c00241478026051a06bc0d700090cbe9128004864b274400242c5858a0012038c01300e10c8e00990528643004c676431f9dfe0012080c10100090c7689680048633457400243179d82001218ac51d00090c4e91c8004861b2d8c002430ba3fe0012184d2f700090bfe897800485fb4ffc00242fba002001217bd19700090b9e7d5800485c33ed400242dfa066001216dd04900090b66944800485af4cbc00242d5a6da0012169c01307e90b469ac8004859f004c7f541c383860012166c01325f10b2e3c2800485930b6c00242c390f20012160c01320350afe16c8004857b41bc00242b9a192001215bc85d00090ad6823800485673fec00242b180263fca157c0130cbd02ce05980048557004c64742a5802630da14ec01318650a4e0098e68814b0294002404f809e001213ec0131ccd09ee0098e9484f3004c777427780263a4a13ac0131de909ce0098e6a84e3004c61c426f802633aa136c01319c909960098ce084c7004c778425f80263a5a12ec0131cb1096e0098dae84ab0b3c00240a981520012129c2d700090946009846e847f004c23a4239802611da118c013055508a61698004844f004c773422380263a4210ac01319b908460098276840f004c13e41ff802609d205cc0b900090116022800483fb004c13c41fb802637320e9c0131d7107160098ebc837b004c74040b5816a001205ec0bd000902c60588004815b02b400240af815e00120c5c18b000905ee0bd8004831f063c00240a3814600120bfc17f0009029e05380048353004c6ef41a18026378a0cdc0131bb906560098dbe8327004c6f0405180a200120abc98902ae2a5a063c005018e2c320afc15f128101260098e81011201220adc01302b50646860800482db004c23a8a3102d90636002842701de51dc056416b800a531c66c859c82c718e4757415789ea2a5207cc01301f105361cf84568007000c0024125800a013c11780ae822f371c6fc8df30a9a046448a40ff802601c40ab8dbe819f004c1b1836f08ed02fe1bc8373032d025e002809700f1026e854800481231d9404887310e4a1cfc5a6409181221cb439c8bd481232d2438f8b4a8113004c0b140838026102479b840a80f7004c5b0407985960682009c09b002500ae0a5802a80df053452c823114a5015e6f88db31b8605ac07e404d800a34746918c4480270014160800500260244044865b0cba01bc16f812d007202fc10891f1000226c494480170022013403c80ff019e020c02b919704aa071414e811700f503fe00280bf2512196c32e8013012201bc16f812d007208448f884670106465a067c005017e0c741488057800a01e405f8013019e079c0a2800523e200040098091011202fc944806f0072196c05881670c66074c37080570d92063481740cf80260244261808880f3001405f80b1251226c40098039012201bc044865d0e2a196c16f812d042247c400081c9038e020c8cb839f281a01e40e987270a8a1c7c02b408381063142048c005017e3282044c005002601bc16f812d017e0844044919706f206a2044c005002601bc01c80bf08ce06440448559233a1b140c94089800a004c01c80910322119c03780bf0de61c54044910e815731e46918de68113001402891f100de0004137839d281a065404440918d520012044c0911c01) (ReplayFast.packedGroup 6 0x39540158041008a02e4056816701b2282c17d80b9010a079407e810902d6283c2c38dc9245e36e206cc045017200b480380af179a45fc3378679040e12f404280c70a65010601c8e55026e010406c413780720862015c0391caa0594015819b071608fc0f5813b0aa604dc08c854d12fd04de01c81371b9107ae01c8045017200b418c832304a20e5403e419b8056066c05c804503d60bec6dc41eb808a02b40b3803905f648bc6e4419b8072066c01c81eb04333704a5b856483d7007c01c8e550081066e0cd80ed0329066e01c8e55098201040b28e551b8215941df826082770e5c4664041839e48fc2828db0805700e472a85ef027604b40ca825b04e201c4015804101da12cc1038085033504ee01c81eb1b821594282813a83d717bc0f58c3d187636c40158505096648fc6f380b9010a081a0f5c54d03d507be01780b903de079404040af808a02e40574215808a00b420680ae840f011401680ad015e07fe04087f7000107f615381ed07b5016602c820683ef01640ff407f80b207f2000c07f00010206040800080fb01f400041298252000208fc11f0001049e093800083e7099c00041ef84d600020f2c4a50001048e0918000805b00b400040b981720002017c02f000102d605a8000808b0114000414186ce05020b6c19f02d9077e1998410807f00fc01b40cb819a032a0eec11d20fd076e32881de820f041c01b41cd93d201c20e4d0d9006d070e08e9178836f04747c74197823a3d320b7c36d02dd05de3a2895082b302f40ee415784a644920a9c0bd29fd01fe022807e81030114040407d808a01f20a6c2551a4904f6129828a82670bf463d412b8072062c2b2411d849a00da08ac0510939042e17e821481ff033c1aa82d4816f02e40008025016e48c4401878721ce42046e881bf008f127c02340ed8172000406cc143006e064c24f80438a9a010a045c08b016e51fc6d64099832a0a5c6de408b884a052c05b8dac81130654a278dbc80cf06847aa8dd680ab0e5411c40438026050c01280428027007c05e819500aa01c40ac801280ab007c05e8049832a4d9c2b2814f002500de00f80bd0b4200dc02a806701fe0e9c2b692930091019e01b815500ab00dc00f80bd032a10949b380fe806f015408c80670b42022c401878700c6093c9a487ff1eba1eb440088510ada0a74152854d0b8a04548748037036d019e9008055803e02f4009401f82860144012805901b203b409e801f00aa0c3404c849f03fa11e4044848f02162a849c29265213603cc0338145023206f412f81ef0329042e09e814300aa007c028830d0132127c161816704f604240fb81da811304f40a180ed00aa007c028830d0132127c161816705b20bf4096849d04764a5c5df810b270a05340798145011209ec0ed81088113050c17e82d9058604b4028849d0476042c0a6813d003e01541868099093e03b494b8bbf00b212f406c81fd02ce055c1248089245e0972085c12d00b2050c17e82c300a20c6400f805506260c3409e80ed013212f416c849d047621cc24f853310624a5c5df811d02161dc208ecf9302660794472410b8286014424e8319025a0b6402a831310e603b409e801f061a026424f8059097a14cc4188719252e19dc334867d0afa036423c81fd05fa1bd41dc81f3102216cc09e814300aa007c028830d0132127c0fb82b08133054c2684055803e04f407680d90286014418c82d905860bf402c812d00aa042c2759311032e19ac33c817724ee04ac24f84d10322156c1d886c51fee0c1404c86f5023904ae08584eb02ee19f433c866b262213740b381fd252e04ac550938524ca1b341cc809901e601c437a927f04620f02095c27b04ea09e467e85ef096e22448da4055803e04f4076814305b20b0c17e805100b204b4184849d093e08ec94b8669177e12f409583210d8e0152095c67724ee19a40e18783174204ac7c983f928e1070e366814d0732068c04c9058803f04f40a18051065e00e407680d9003e070c13a825704f2086413941c3858605ec01c82d905fa04b424f81dd061213440c883211ee213ac98881c3039207340fc8303072603ca00fc0d90b42087c67e801e843f16840a18051065e00e407680d904920e8452d81c504ba0866a5987f8803f03642d0847900b207f409e8143058605ec028803901da0b640128a8b08fe20043bc801f04321ad42dc8585093a13ac33586790d8e1b3493b855908d61db210ccaa7154616845508aa5252e1cbc25e867717420c8200fc025027a1684076805901b207f423c8aa308fe20043bc8a8b02860144161817b00720c6416c82fd025a113455484bd153a1ca4190801f154242243c1401f8b4204b435a801f0b720d8c3088141071a068209ec14301ca04f40a180d90432087c0df4219828618cc10c821f893e195c19084c325a5086607680d9004a09d4490829f032504f60a182d90b424a6431180d9097e2efc67e8b52807b050c02c803c823b1da4181832081ff03fc0ac807081b3050c16180d9093e0c2418e81ed023a14b409e411d81b2050c028831905b2095409682c3093e0c249ce8269063a13442de811c827b00c424940d98286102406c40ed8812050a072c4bf063903660a182fd05b20954161812d027a0c2c028830d062600e40f68059006203941a380711caa0594076811901b2)) (q (ReplayFast.packedGroup 6 0x94c05d8c4d078d02ee2118142813b02f405c84c70982131401180a7014a014c11782ad0482004c02f809d01aa2dbc56b87410c8618e405d820d1e26401c076805901a230b46e58dc90ee21db438192e106761afc069868281a302e4011822f017a131c26284c1014e02940298241055a027406a8b6f0e82004c02f864315ae18e405d80ed00b208348038f1320761e3443f90eb0b3604343b88307016e0dec18e80d107ba3a9a086ceb3085a3aa2076c39d04d21dc475840bb845e01fc0fb825304520d941af8eb3136a02ea06ac0bd017213041208023098e131405380a500a6004c02f80a38172004c2fe86430c72438c004c0b9017a371c6e48009085a370a04ec01300be009417a8b370f921fec2fe847e80bf0bc43008b3680a70ab41208b6b166629b420a81ab0026009402f8b81013a0f4414d80991b824a4c30181d70a1a15941d18052813b009400982f906b61f2202fc02500260ab412080a3013a2b4c17c8283114e1f243e58b1d1622435443f832d07760df481d805f089230ac883409d8dba004c14d8099185a30a41298dc9064e371c13483148047131426084c7017202f404e8b6b16662bfc01180a301aa0b8c096801302860c840d9831d05c2269405b867b0edd035656980d5036206ac515813514d9035605186dd048203545bf80ed021a40ec67b878c821b372c6e4827f0a7e3712076c02506b9035657f8241016e05dc315831d16f62e0c30c8ea7234a3722051c73f0e5a2dfc0bb8b8280472ccc57f841316d62e040118b7f073a02dc18e8b7b02861aac11582e315a6028c11881f7029a0fa42868a2a81472e040638b3303ea082c1018b1116120cac1be844f0fa61f543bf87f106ae044c4ec81b1134a29b40518a2a80472e045b580c715fe2ccc35a868501ce0b8c56980d50466008c03f820f07aa0432011c22d0466089457f82e315a60e1435a84130b4209642f186a7046215ac436886f10ee05341f283b90f7e1f543be83e916220cf422482bb004628aa06ac6b517022ccc07685a1021a01dc06a410d83ea082c8f68b1081db01641cd80d4813b090426284c1098e02e405e809d165a2bdc0768b350e7604340738771166e0b942fe8639165e046c32181891dee055c48c411b8c560c7403d91a51e11043626284c1013a2cb405c80ed166a1cec57b810d1662046c597816b0bfe2b1a0b5c09d098202e42628b2d01da2cd457b873b021a2cc408d8b2f0b5e229c585816b02de0ee403a416f99ae0b020b5c09d09821a64594411b8b860672086c5850c2608ac2d4831d02860b9456388a71616487c436883f26461624597855d041e5312076caf7016e0c7459881430c2608ac1728ac701da2cdc0bb8b39021a4c8c597820f0bae11e2086c42110861f1415d40ed816e0c740a182e5158e043410780ec821b01fc2eb80ed8bfa2cba04ec4c50982131c05c80bd013a2be4076831d15fa050c1788ab5021a0e7408d823103ee05341f583e916061434501411b85e22ad43a081f50416083c5798afb06fa1a342d1811b067a17f431c87d30faa2c0c41f8fd90fe205dc35e8b0506b24a0c2a1870082370ee41dd83cf15ea2c0c3478cd6821b0c740a182f1156a2bf43158af90e822c042d4810d03ea082c1078af30bc6066421e8162821b2ad418e862b00fe08c41dc811b15e60f9408681f103ed046e03a8b0081db1304262809d15f21d0405c8233016e2c04076832105e22ad408d807f03ee08c42d0838f077201d4579411b86420bc455a81f50416083c5798afb0b5e47b40cc8b0307721bca076c09d098202e405b8b01070a08cc2628af90e82131c3b8876f01da0bc455a88a715e61a2408d891915f616bc82f886f0faa05ac50184011e3a07d41a0416b879a066427c81f500ee266209ac8a90802406478e411b8dae02e4260830905c214c493b842d00fe0834101849281db04b4009814303660b8433d8998813b131426084c701720bac2098013006e050c184831d05c202dc07386dd01d60c843b786d70a6249dc307842d02ea064c04e827881d71d044ef40e7830a1dc419040b78b9602da06ac9a509f22dfa007c61b01aa003c59940d585d20bac54240c7971a1d0439a8b36816f08cc1ce805880cf133426583d280af015c05b8067008102de184849f0081015e0cf80ed017204640e780b7246202ac40187871cf24a4c02b40678a9a02e408c80671c3a4eec06384cb135d031e98580b880cf011c05c4041817203b408c81cf016e48c44018787039241fca3e8dea80570bcc49240218056008402280b90619008601583170056062c81c8331004200e40668041061a100c18980b107660ed400880330322046c26e80c71fa219ac66b80d500ce37240b98dc281ab0e7c1c980f480cf0c34008818b058a0c4c06682cb00ce0de407380d511d6074407a40d58ee212fc49b892303562322033c0390aa6130c11f83c90e6601ec495404180560b2c0c5802100820294141828501aa2a6464984c501d603e4033837911560b3c0b58119026905ae01c8088808300ac1d982cb031640e4198802105c20cfc05983630022006402080df073e0e6c26084c5098e0a2429a89ab059a012c97a41378bd213342f240418056062c81c816f06620ecc19f82e1059600e40208231068e05f42628fd10a690106015818b1b2602ca015c03902ca) (q (ReplayFast.packedGroup 6 0x2b4570806b817a00ac022802d0246013418c807d03ca0214092821102821362032c0bd007200ac0358573052e3d64400885122ce01942ac8089008a02bc0168123009a01f40f280850482049410883f528b210641b3839d156607a4632882281130a5c0cf8078810f067c197804500f34a7c025406b80724aac6e9404d805a048c000404b802600ec006804b009a01ac6fc8d231be501ae009803b001a01ac0258025289e44ec79880791ba24a4c1d440798c1e00942f7913b1ece37c46d9808d0ff101ce114817f0161012e05e82c302f60144197806b009a18e403c81b70ada161408a84eb2622012c0398b9680f317bc6fc8db7297648c2039c1b70b0a0392035c02500d610a46fd82fd017a0b0c0bd802b05b206441928051065e36e418c808f02a205046f6406b809a01e4691923100d21d8c40087ff10a23d74039806b00c901e66fa92310ec61ffc7ae834300d719440a9404d817a0094015804d080e01ac281853f24624c6c3ff86dd1eba01e40438df505920afc32683f106ca0d0c2ac83c2810f10b424f81590dc2380a03cc04d00d648c43ff8f5d0ff2206429f8503017a12dc03c849f05a101e61a186392906156432b889480d701346f88051093e0cbc0ac8db500ca141437080250a964c6a026c04d00d501ce0b883d90a0a0a4415b8ccf1b690136026802b017a0fc432682bf0592078c0a083d680d7120c0348d23289e374c918881d100236d442892cf252631e2006c03b1b8a00346918dc2801b004c006842d04a6371c32181b70b0a0394315400d807637140098dc90c7217bc0358dbd0486505c3dc8849001a520a035cdc900d6371c24f831d061200ec043406b8bde014401d8dc51e623d9c04c87f903da52c4649856480770094009803900e600ec6e480891b8e18f40358099124101ae035802500e600ec044807905b20b0c00980391b92371c31e8021185a0c4c0158191064e06dc36e86e10b0a50a4a198dcb022a3e941ca8553285901e601c8dc71b92070c6e1403b807201cc04e8565246214143fc87ff100a3d7403c842d0c9a370c01d81711b96154c3828629019214ca03cc06b00e6027491887ff1eba00e42b2850500f205c46e5406b811200e40398dc702b6004c7b3803f0c8615b47aa8107100236f46e087790b7613e4a1493e100d5022603980390146370c24f82d7063a372401081fd0111028e01c80a30aca01cc0098f551b7a20746e4864d0756038a051c073013b4d9c01040738142004a015d1d90056051403980bd017202741af836d119a21544cf81191851027603980b9017a00ac0a291d9099621541af836d119a02746148119135d01ce039802b028a476405184bd1285028e42a809da332153401c8c2880e74764499402ba3b20dac1af8333013a02f488f80f3002200c401680ad03ee071c0968073129200ac471409da3b20d7c1b68333067203cc07b88cd005901ee092805880d305e46fd4063805e04a4021405f9d0a348c743405b824e010e0f9807c804701140938002801f1414917814b02ce48fc02280b90159002626284c1098e02e405e80090086004c00780a700b6018c02f8069150a298c1778ac700460a0c50b8b17027e04ba034c2f305e229dc52f80230506277409f812f1501018e54482f31659017e05e84c100b602e4021801300be131c004800f014e018c12582f304862b1c59b80690a1a285a034ca6305062c5ca05841b07720fec585868b0ef5018e26080a31521016e26084c7001202e40218013001e029c26280bd16d62ccc5468a6d07060bb408e824315a6016c5c080c70a1a28ac03489d90fe6018c4388b7f0d0a4eb2034c2831095018e35680a714da1fcc3f787d71fb2113c1028b1117060ccc1c983fb086a09541e3823080b72b4c5368023050628ac09f812f1639010e00484c50982131c05c80bd00862dac5998a8d035606cc0d8811d14da269451580a7001e2bfc0a184130612016c5bf80e70e7e22a406f8b1d16220eec1e5405b8206014e1cf88cc8087131c26084c50012014c26080430171014e00780a7048a016c1798b2d14c6069450b80e11651008e14184012815002626284c1098e02e405e82410046029c0528053013a002405b8177063a14dc31480630176015a031c1430c723aac7538dc9194e32ac0614009817a02e426384c10482008c26280a7014a014c031876f00d201ec2d080130c720344004829b1ec5034600986390ede15ac2ff85e30c4e4a7c6e4407b802601ec3218dc702c617fc31391a5063a3a9203dc0130c8653546e340698046131c26280630ede319c05384c100b608bc03b839b086a02940538031200e0f1a02dc06900b626140d589a280d3044402d81b3034e29a2031c09d017a02e426384c1098a008c05380a500a609040688063016e05dc18e86290286191403d4063848202f405c84c70982131401180a7014a014c068809d0de601a405c811127ce018a068c0b9017a004c32286430c72372c758810d05364692034c06900b61004075814905e20c8204ec0bd0172131c26084c50046029c0528053013a031c068839d0ee2034a068c0d10172008c26384c1098a031c04e80bd014e02940698052818f031c67a40d384a601ee900807a81a302e4011822f03ee027405e84c70982131405380a500a609043b88c67060e02dc18e81430c72) (ReplayFast.packedGroup 6 0xbc07c8005000e0a4438c8051015a0c640b38083016e031c02a8431140d01560328055072e01aa05bc05d005e007c01d80c30113052c039c2971b5901460288045003e00ec0aa818702963d3c6d6406f80ba0a4438c8073003201bc02f407380ba00bc07c829101360014003871900e5017e00280070e32017a039c319010610c402fc8ad0176017a036c05d0522001401780070e3203e499283ad04520584041402f805e01b402e829100560c9403980890d5a035417b839d0435022638c805d052207b403780050112281a017c06d00ba0a440028719005e02dc00a806f140e019402a8a1c816f00bc036805d0522001438c81ed00de087402a8a06805f01b402e82910e3200bc0f691b3044100be38c80bb002a00bc00f800500ba0a4438c806f019202dc1788a3e819301b402e82910e324e9c100406d80ba0a44002871903da01bc04480c9005e084c00f85cf00d90356356839305ed032602e829101924154044871903da01bc8d980d48193022438c805d052207b403780051f72281a044c71900620224003805481131c6402e829103da41541c3828c80df026c218828c800b03240378005011207b4192802b001a30b406c40898e3200ac02e8291064a01bc0f680d70192022400f827101b30114057802f015a016c24840d786e20dcc1b082d50de5022638c80d70de606bc192805d0522026c037800500561c641d7841f01a605a4377837b0d2e1a6c1a4821b055e022206bc71902da01bc1d787191f8d032602e80c90536007a047c02b008a02b401780af011e016c0c840c980520114056805d000a1b74064829b0a96152446b812b04ed032636e854f02aa413c0aa92c68187055415192a080df0174148809b00de030c0d081fb01e23d62061c06f00ba0a4404d80050dba00ac38c80f901a602642a880c31bae032428b8329105237543fe923101a103260a593671b59030e14b805c80df01bc36e8c6080df1c640fc8755000a1b7402e806f18fa0232037c1450e320e9c15c854b0ab6250a002c7190de60c94039802b01a6001417b406d80da01ba05dc39900c90176003805c816f01b4497406f947e23c4179892e80db28fc39b871d1261017602e80bb0e3201b4037855b0a961bcc061801f016e249a061c7190ab6030c048c0c7012102de38c83c900f101be01587190626105c0b28e55019202bc01680c701b202dc11886f303de016c15781910d5e01ba064c719003e05b401d406d80ba02ec03693670192035c06f801f088a0b7206fc00d004a159437080fb0c0d035e322801e81ab07042618a04819300ac38c8045015e02b418c80c701921abc2978207097e06141298fa8819302bc1298719018e032404884c30605031e016802b0d5a031c068c1e5040d0326016871908020ff406480d10056034c25e820681a7199433786ee81a300ac38c83d3055e079481b820681931a3c7f088f280db032438c855b038201b43478fe123663d2c20083eb06ca03cc21383ef09ae136a064c7190191030e02280af0632030a064c4330fb202da036c06d126224bc38f892680db01b44bb873912bd01b6390872d12b9017e46088b10e4222fa02ec0bb0e320b4c19b823f06aa019402a835107ee0e641cb805d0192034438c855b01e601ac8ca801f063601b44b8919f0486154406b805e81a3032c5c940c98e3202ec1698055047e0fdc0328399072e017445682b9066e0d4421380f300d6007c18d824301a223cc077869d069e0322068c71901760b4c15c8055047e0fdc0328399072e0174456806b003e0c6c121833706a2109c01880c9819201b407d854f1b79032617d890d0c7e130c5cc405d80ca0e5c11f83df066e0d4416980c901e63df405b805c819301941cb839906aa156c10b86791efa2b12063c6cf073e0e7403e40c38e32156c21990510e26189433384d1030a079436340bb818602ec48240c3818623fc25f88f68187030c47a873d0e6e24040bb89028187001c0a3890111ee1cec25e88fa817702ec2a588fa817702ec47f84c911ed02ee38e87230e56240c480939f11e9026e04d801905f502de20e82fa816302c40c087390e5a2f4a058c181168e1c7c5a240a78e3e2cb2052c1190019028e14f81bc811f00bc082408d85360262044c0550de1021e6c4821100d700b403e4065866e08e2031c02b06324e740564055866e0152026c0bd005a048c03e4007817a00ac003801f008a02bc056816702f6018c032806b009a2e8c7ac80710ff21ffc40c8f5d15be1bfc8af810b064205142ac846503ce04a40c8406b807206a2032c063017a001c00f8045065e00e40328293021e074a032c063017a001c00f8045015a059c197804d1fca01ac7794063817a001c00f8045015a05ec0b380af007200ac03180650322042c7f2826480cb02f4003801f00c60114056817b015e00ac1388190800f02f40cf802b00ca01e402280af00c607bc056817b000e0bec0c88c511892002c2034007817a067c0328079005e018c14d8029008a0cbc05e8319007200ac091807d024a11f47e782f7029e1a9463f813317b2001a032c19f00ca021c026807980960a6c03c404d817a0114056832f02ce022402681bf14b61fe440c8adf00d5013605e804c811302f406281bf009b0794026408780ca3d643ff8f5d22be1fe440c8297010e02f40cf8079008a)))) (q (q (ReplayFast.packedGroup 6 0xa042d083b9033e237c031815d0202077c02988dd00cb01d402a4063801200bc02f805b002a007c21d8439035a147c1fd840111ba01861bf88f080bf007c17682f111d9016e348801e80b301bc2c0402f802e0024028802f0cae013c0f286b11db500be0048045015a00b4057801700a200ac21c832508f2016433286ed069a524c02d801b01b61244360802e80b700b4022801d042a0a142024059801201140168015033e01641b28367024e0d14479816107de01442a9814500560024103806b2536005c23c88551baa078202cc01700120c94022802d002a067c10886cd00fa047c02c936707dd016600483250056011405680af005a005c108807d08ae027c040806300a210e42a9815f18cd005e004802b006250a400b8045015e07bc02d83150cca17d200bd43328523e941d781ed054e4a4c1d581fd00120c9421c8051069600c41dc80170cae017c2bb85d911e60c3c030828d074a0d4c3b440178012014400a819f087201649f0839b0622005c06580ad0aa601943b181150a6203949464065802a002446a889c80bf001402886570b42002400f801503ea067c0808053119a09a402a819900bb2374179891680ab007c47782f312d9002621c800880a300541e48051007b4d9c01e4051a4020052027c02b01a10126002920118a900f6002800f1b7500de08c815c805f1bb43514015800e00bc00a800c805f00bc00ad2ab002900be05c802b185a081c057801503ca02146e38dc30033002c1298dc8802b012400a8071032a0a841558013005d005600a80a10019005600a8045053202e400c82fb005e32b40148639264d00be01680b9008a02b4057802b03fe0794013823108f2515447e4027805a011402d8314803302e40158c2d184e30ac10381e5010a00846e38dc30396371200ac07905b63a846e0829b289e0e0474181ef1d3d00160178719000a1bca008c02100ad0016008942900090046002802f0e321a5c1d786ee800b006400880050c9a0af2002c719005e432c0088015004e001405e806d00fe467c01b803d0802278c4ed844528a900f60178011006e006400a8011005e001438c813d057a1b641f684cf02d2177a00cc01104a6006201bc3f707c604f200cc0150022001401384c70031009e036802f0dba050c01b805d007a10b40df8193053e450a00cc02f0e3207e4015809b14ba1b5c377869b00a205dc00a8011004e00640178005143603cc06e8077009e02ca028c02f000a1c641fc842b03b203ca013c9d7003310041f6813c802b0144017801907fa051401580110e3207e404d8027057a006c00a808880330014263802b002200bc38c81f9013604f415e83e714ba05149c680268023001405c800509821c6400c809b005e07e4032801100aa0c241ba84ea80ab1c6415780908033026c38c802f219601940028011098e13042f3948502d21b6400c814d0b3d00660178719290a07e4184802f0e322c4c7a54011805e0044032805f0032015424f800500ce131ca424067800a0e64004405586ca00bc0028719098a0752008c09b0e3200bc86581f900ca004401c805f00320d8c00282af0b32019c0a18055233e2a8ca2a854f0181019e01780050e320c749cd875500ce0fe41f9861480bf00bc38c80d2803300bc03983eb0056004400c805f03220a3a00cc073005600640f8830b050202ca039c02b0022019401780050e32022c00c90cb00be026404d80a3026e020c01c80050e3201ca051c015003608f411b840b06f5026e01787190fe902664fd802e80bf017c0c785368123050c02a8bc0811700ac01c871901fe00bc38c808b21f205a2045c02f00220194002806701060144a424083800a1c64157808280e7103c10480b2802300bc38c86d708624f74831802f0e323f147d4836905be004400b807307fa10040fc808994ba03da039c719005e3ea41b78fc505be1abc1b8836906c2006416a4065805e1c640328fc51f520b7c1b7836103ee0112037c36706ee07da032c065000a01bc1ce839b06ca01b403f80730b8e020e26283d280e71c6401790cb03f20014033831d0bc6133c6a8406f80da07dc116822f005e0a241f5828e80cb1c641ca8065019e07dc0364065805e0f8c1fb8395000a02d40fb822d045e0a1a01ac36f06c20162017c051005e001401a84c500ca2df45b54065805e0192036c0b9000901964f387350e622dfa028c4c7000900d62608004805f001438c80b9017a46cc028802f06aa0e64104813b11c2532c059402f8e3200bc028806500be00d2032c7d9056a1c3a028c005017a1c640048399081d00d601a8004805f1c6400280bd00be00bc004403580a2133401a402f86aa0e640a3802f081e1b2c29c840b148500d602f803480a30144058405f898a001202ec0050172153c0094055800a02e40a186470c7e06fc6ff91a71e0901463198b41030100d601a8b37014e2ce201ac03516de1cb45c440358e420cd2017c39904710016036805d0522026c0178007000a0514028805500be028c014803480bf01740178007013207ec0d085730651015602280ad02ce01740178007011a030c007807280a301b402e801f053600bc02e801f000e022c046400580da0174148809b005e001c38c80510866001400f808d00be05540444005800a001c38c80550ab60242028c05d00da0a4404d806f00ba) (ReplayFast.packedGroup 5 0x195c01580130286011c003804b00d2003402b854d023218e401f81af0276091a015c0390aa600ac18f800d008f004c9558142801b0034020c013004a48c40078803279e36ca015c03b09ba060a009c0410056004a020c079005704c40288155008e153408c8041085e00c2013c02b004d016e01581fe80b300ac103400980120aa2002c005064101560028d1e80a700ac0c84051801243a2021c009037100fe004892a806f00240da4031801206ea017c00905e900860028e8c803f00146ec401b800a32c200bc0051c0500560028c54801300540cf8009002e007c017843d005600b405780450062006c00e80cb00422fec01380f8806309c415094f48037006c00f802d002e0024011806b006e00c407740378012007c00d802300d602bc11a8015033e005c0178045015a0c64016802b02ca04e40d782e70b82010c07a82311efa3e8c1de403580360634018c6a111b1008e016811f004500be00f802d008a00540cf8009002e02b40388051087200bc0188035006e032c00e80af00560c940f684bf03fe02041b38210806f067c010818b02aa0a6c8704035815e00ac0cf82150462033401381651caa027c45a4031803e02bc1298017087201442e68009003e00bc0e68035046200c201ac009003e023a018c0f911fd00be32b85cd009d007e00b8009002a067c00f843d006e0904017803108460162018c12500fe01ec01a803103da0d9c1c7839b04424f84567402f802a002400b801f087a00dc0cf802f0522090402c935b207500be148929f005d00de00a819f00a2002400b801f087a00dc21c88b9007e23b402982530399014e01f8009002a067c0288017003e10f401b805f00b610e445c85a100a605740d981ad034e239c28f83c50aa602a4065805500ba03a42064055800a002400a819f00a2005c00f843d006e00fc21c88b900be016c2d0805302ba0a0c46f81b311ce10ec03a80550eb20182029c005002a067c0288009002e007c21e803702022334029839100aa01d402e403f802a005c004801f087a00fc90080598042011c055403f8012007c08e8015002e10f49008dea806f007c32b80a1005f029401f8dea802f002400a8017005e007c01b807f233e11e44748dd502aa21546ea403780b200da02ec05d003d016600285a1002a00bc00b83b90012014409281f70d8a0d141cd805900ea226202cc02f002e002409281f707360e2400a4037802e00bc028865700b20054004801f087200dc0028009005e007c03182f300a2195c21c80151172017c02d82810b420ee40cf810103be014c032891680c700140288657087200540178009003e22e402f805b0506)) (q (ReplayFast.packedGroup 4 0x654007825a803300040098009004a00442a9903700b5002e008800d001200cc0098015061a00e404281e501fa042400c800b001e36e200bc011001200042a9865109a2079404b4015802a0044006801705f637ea00bc011001200546228059001200540d4808503ca37c40058df8802b00340098009006600440158007005a032c00e8235002a02140f28017004601ac00d80fd1be606bc06285c12599006e0198adf106620d43fd88091c5211f200bc6a5080e2f5c0e58c48802b00440098009004a016c3598407013e2d3a002cfc10085000600880130012001c00080270092006a000c0050002001c9008020800b004400980090002007c00a80268003002400b802d002600940048011006200cc003800500b60204000801b002a0904088829502aa00bc3e68036802f004c129800903ca07d40028055002e0a548714017800a513c00b403b8a9a010a019c167004900c61568012805700340088318804b003400880ac802700240574011801202e2006c0450013004c0a180a1009600ac004804b007a0042004c0090076011c04e80408013002491888030f0e011c0128007002600340cb81dd1b85003602380070026045a004c013028601e400680090056076c02b402b8a9a046491887ff10061eb43c380312692059c01980ac801b) (q (ReplayFast.packedGroup 3 0x3c0058253053e074c09081c4802f002c0078029012a1e3c7ae915f26a615cc0e94015800200440d7400f8002062c0124001800200940048011001e07940ac830f017e013a007c007001d001600580330a9a0014049400f804a00ac0088009001e00540d18c89010d005600980010012004400a800f0626154c029812700d60e74008847919fa078200ac0250002003c359836706ee1abc1088015017e154c299401580120132007c00b002a001c00b800f2402329200bd0870015005600580130536094c007826d04de042c01882c6801f004c0088009004d002e004802d002a006400b800b0022003400a830d0072) (ReplayFast.packedGroup 2 0x1a00042da800b0066001c0078005028a0554001859b1fca3272001c001002a0034004800700560044007802d15320334011800300d64ab401a40058026002c007800725421e3c7ae800522be4d4c2b98e868027001c005803300264a843c787ad00760232009c0170026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32177 : (runProg 6 (evenMask 217) (s32177,get4 s32177 0) p32177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4153 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h46 h54 h74 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u98 := (R u34 Z1712 34)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u40 := (R u104 Z2011 104)
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s32177 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z909,Z5104,Z909,Z909⟩,⟨Z1546,Z5985,Z1546,Z1546⟩,⟨(R u54 Z2768 54),(R Z7033 u70 70),(R u54 Z2768 54),(R u54 Z2768 54)⟩⟩,⟨⟨Z190,Z3881,Z190,Z190⟩,⟨(R u85 Z1069 85),(R Z5353 u36 36),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),Z6278,(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,⟨(R u121 Z2944 121),Z7399,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4810 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1229,(R Z5548 u36 36),Z1229,Z1229⟩,⟨(R u44 (R (R Z2249 u36 36) u42 42) 44),Z6532,(R u44 (R (R Z2249 u36 36) u42 42) 44),(R u44 (R (R Z2249 u36 36) u42 42) 44)⟩,⟨Z3236,Z7787,Z3236,Z3236⟩⟩,⟨⟨Z759,Z4922,Z759,Z759⟩,⟨(R u27 Z1398 27),(R Z5784 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2592 u98 98) u118 118),Z6830,(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3726,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z934,Z5147,Z934,Z934⟩,⟨(R u27 Z1571 27),(R Z6032 u70 70),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2831,Z7084,Z2831,Z2831⟩⟩,⟨⟨Z326,(R Z4745 u8 8),Z326,Z326⟩,⟨(R u54 Z1115 54),Z5403,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u104 Z1851 104),Z6334,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2982 121),Z7442,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z596,(R Z4847 u8 8),Z596,Z596⟩,⟨Z1250,(R Z5676 u42 42),Z1250,Z1250⟩,⟨Z2392,Z6698,Z2392,Z2392⟩,Z3268⟩,⟨⟨Z778,(R Z5013 u36 36),Z778,Z778⟩,⟨Z1446,(R Z5812 u42 42),Z1446,Z1446⟩,⟨Z2647,(R Z6892 u70 70),Z2647,Z2647⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3789,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z989,Z5174,Z989,Z989⟩,⟨Z1622,(R Z6068 u70 70),Z1622,Z1622⟩,⟨(R u54 Z2870 54),Z7143,(R u54 Z2870 54),(R u54 Z2870 54)⟩⟩,⟨⟨Z396,(R Z4767 u8 8),Z396,Z396⟩,⟨(R u85 Z1177 85),(R Z5445 u42 42),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u104 (R u102 Z2050 102) 104),Z6365,(R u104 (R u102 Z2050 102) 104),(R u104 (R u102 Z2050 102) 104)⟩,⟨Z3091,Z7513,Z3091,Z3091⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4868 u8 8) u42 42),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R Z1331 u10 10),Z5737,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u46 Z2438 46),Z6734,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3284⟩,⟨⟨Z806,Z5045,Z806,Z806⟩,⟨Z1505,Z5854,Z1505,Z1505⟩,⟨Z2676,(R Z6935 u70 70),Z2676,Z2676⟩,Z3539⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3826,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1026,(R Z5212 u36 36),Z1026,Z1026⟩,⟨Z1646,Z6126,Z1646,Z1646⟩,⟨(R u57 Z2915 57),Z7318,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4788 u8 8),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1202,(R Z5478 u42 42),Z1202,Z1202⟩,⟨Z2207,Z6476,Z2207,Z2207⟩,⟨(R u54 (R u46 Z3172 46) 54),Z7639,(R u54 (R u46 Z3172 46) 54),(R u54 (R u46 Z3172 46) 54)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4889 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1379 91),(R Z5764 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 Z2499 57),Z6784,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3308⟩,⟨⟨Z826,Z5081,Z826,Z826⟩,⟨Z1529,(R Z5955 u70 70),Z1529,Z1529⟩,⟨Z2693,(R Z6978 u70 70),Z2693,Z2693⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3645,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z918,Z5127,Z918,Z918⟩,⟨Z1550,Z6009,Z1550,Z1550⟩,⟨(R u54 (R Z2777 u38 38) 54),Z7057,(R u54 (R Z2777 u38 38) 54),(R u54 (R Z2777 u38 38) 54)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3887,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z5375 u36 36),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6294,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u57 Z2950 57),Z7407,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4816 u8 8) u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1234,Z5596,Z1234,Z1234⟩,⟨(R u46 Z2332 46),Z6588,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨Z3247,Z7796,Z3247,Z3247⟩⟩,⟨⟨Z764,(R Z4943 u42 42),Z764,Z764⟩,⟨(R u27 Z1403 27),(R Z5788 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2616,Z6852,Z2616,Z2616⟩,Z3372⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3745,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u27 Z945 27),(R Z5151 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1585 91),(R Z6042 u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2853 u103 103) u117 117),Z7093,(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨Z343,(R Z4752 u8 8),Z343,Z343⟩,⟨Z1132,Z5407,Z1132,Z1132⟩,⟨(R u37 Z1879 37),Z6342,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7460,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z608,(R Z4853 u8 8),Z608,Z608⟩,⟨Z1254,(R (R Z5708 u36 36) u42 42),Z1254,Z1254⟩,⟨Z2406,Z6712,Z2406,Z2406⟩,Z3272⟩,⟨⟨Z784,(R Z5019 u36 36),Z784,Z784⟩,⟨(R u85 Z1475 85),Z5818,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2652,(R Z6900 u70 70),Z2652,Z2652⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1005,Z5178,Z1005,Z1005⟩,⟨Z1629,(R Z6088 u70 70),Z1629,Z1629⟩,⟨(R Z2884 u40 40),Z7166,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R Z400 u70 70),(R (R Z4774 u8 8) u36 36),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1182,Z5458,Z1182,Z1182⟩,⟨(R u104 Z2054 104),Z6383,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨Z3100,Z7521,Z3100,Z3100⟩⟩,⟨⟨Z674,(R (R Z4872 u8 8) u42 42),Z674,Z674⟩,⟨Z1348,Z5750,Z1348,Z1348⟩,⟨Z2445,Z6743,Z2445,Z2445⟩,Z3293⟩,⟨⟨Z810,Z5056,Z810,Z810⟩,⟨Z1510,Z5858,Z1510,Z1510⟩,⟨Z2681,(R Z6944 u70 70),Z2681,Z2681⟩,Z3546⟩⟩,⟨⟨⟨Z173,Z3841,Z173,Z173⟩,⟨Z1030,(R Z5270 u36 36),Z1030,Z1030⟩,⟨Z1650,Z6164,Z1650,Z1650⟩,⟨(R u121 Z2932 121),Z7338,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z502 74),(R Z4793 u8 8),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1208,Z5494,Z1208,Z1208⟩,⟨(R Z2217 u108 108),Z6486,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u54 (R u46 Z3178 46) 54),Z7656,(R u54 (R u46 Z3178 46) 54),(R u54 (R u46 Z3178 46) 54)⟩⟩,⟨⟨Z726,(R Z4894 u8 8),Z726,Z726⟩,⟨(R u91 Z1383 91),(R Z5769 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2537 u97 97) u117 117),Z6795,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3312⟩,⟨⟨Z830,Z5085,Z830,Z830⟩,⟨Z1534,Z5959,Z1534,Z1534⟩,⟨Z2697,(R Z6987 u70 70),Z2697,Z2697⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,Z5134,Z924,Z924⟩,⟨(R u27 Z1554 27),Z6016,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2811,Z7066,Z2811,Z2811⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4597 u42 42),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1095,(R Z5380 u36 36),Z1095,Z1095⟩,⟨Z1801,Z6305,Z1801,Z1801⟩,⟨(R u121 Z2974 121),Z7425,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z565,(R (R Z4828 u8 8) u36 36),Z565,Z565⟩,⟨Z1239,(R Z5613 u36 36),Z1239,Z1239⟩,⟨(R u46 (R (R Z2351 u38 38) u42 42) 46),Z6598,(R u46 (R (R Z2351 u38 38) u42 42) 46),(R u46 (R (R Z2351 u38 38) u42 42) 46)⟩,⟨Z3259,Z7851,Z3259,Z3259⟩⟩,⟨⟨Z770,Z4955,Z770,Z770⟩,⟨(R u91 Z1423 91),(R Z5798 u42 42),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2626,Z6879,Z2626,Z2626⟩,Z3378⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3750,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z970 91),(R Z5156 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1592 91),(R Z6048 u70 70),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2858 u103 103) u117 117),Z7114,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z4757 u8 8),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1167,Z5411,Z1167,Z1167⟩,⟨(R u37 Z1969 37),Z6348,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7485,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z622,(R Z4858 u8 8),Z622,Z622⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5712 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2427,(R Z6717 u70 70),Z2427,Z2427⟩,Z3276⟩,⟨⟨Z793,(R Z5026 u42 42),Z793,Z793⟩,⟨Z1483,Z5841,Z1483,Z1483⟩,⟨Z2660,(R Z6921 u70 70),Z2660,Z2660⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1011,Z5184,Z1011,Z1011⟩,⟨Z1635,(R Z6096 u70 70),Z1635,Z1635⟩,⟨(R u104 Z2893 104),Z7293,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4780 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1187 85),(R Z5467 u36 36),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u104 (R Z2062 u103 103) 104),Z6393,(R u104 (R Z2062 u103 103) 104),(R u104 (R Z2062 u103 103) 104)⟩,⟨(R u57 Z3106 57),Z7557,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u46 Z681 46),(R Z4876 u8 8),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1355,(R (R Z5754 u36 36) u42 42),Z1355,Z1355⟩,⟨(R u44 Z2454 44),Z6765,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3297⟩,⟨⟨Z815,Z5070,Z815,Z815⟩,⟨Z1515,Z5870,Z1515,Z1515⟩,⟨Z2685,(R Z6950 u70 70),Z2685,Z2685⟩,Z3551⟩⟩,⟨⟨⟨Z177,Z3860,Z177,Z177⟩,⟨Z1034,(R Z5283 u42 42),Z1034,Z1034⟩,⟨Z1654,Z6247,Z1654,Z1654⟩,⟨(R u121 Z2936 121),Z7344,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4797 u8 8),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1216,Z5506,Z1216,Z1216⟩,⟨Z2222,Z6498,Z2222,Z2222⟩,⟨(R Z3207 u110 110),Z7680,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z747,(R Z4900 u8 8),Z747,Z747⟩,⟨(R u91 Z1388 91),(R Z5773 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u34 Z2557 34),Z6804,(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3316⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5091,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1538,Z5970,Z1538,Z1538⟩,⟨(R u54 (R u37 Z2706 37) 54),(R Z7004 u70 70),(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3668,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z930,Z5141,Z930,Z930⟩,⟨(R u27 Z1564 27),Z6026,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2824,Z7071,Z2824,Z2824⟩⟩,⟨⟨(R Z321 u8 8),(R Z4738 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u54 Z1110 54),(R Z5386 u42 42),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6314,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u121 Z2978 121),Z7433,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4838 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1245,Z5661,Z1245,Z1245⟩,⟨Z2382,Z6688,Z2382,Z2382⟩,Z3264⟩,⟨⟨Z774,(R Z4969 u36 36),Z774,Z774⟩,⟨(R u91 Z1427 91),(R Z5805 u42 42),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2642,(R Z6886 u70 70),Z2642,Z2642⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z979 91),(R Z5163 u42 42),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1606,(R Z6056 u70 70),Z1606,Z1606⟩,⟨(R u54 Z2863 54),Z7124,(R u54 Z2863 54),(R u54 Z2863 54)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4762 u8 8),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1173,Z5431,Z1173,Z1173⟩,⟨(R u37 Z1973 37),Z6357,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u44 Z3069 44),Z7507,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z647,(R (R Z4862 u8 8) u36 36),Z647,Z647⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5716 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2433 u103 103),(R Z6726 u70 70),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3280⟩,⟨⟨(R Z801 u8 8),Z5039,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1500,Z5850,Z1500,Z1500⟩,⟨(R Z2671 u36 36),(R Z6930 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3496⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,⟨Z1019,Z5190,Z1019,Z1019⟩,⟨Z1642,Z6112,Z1642,Z1642⟩,⟨Z2903,Z7308,Z2903,Z2903⟩⟩,⟨⟨(R u74 Z489 74),(R Z4784 u8 8),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1193,(R Z5472 u36 36),Z1193,Z1193⟩,⟨(R u121 Z2106 121),Z6452,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3138 121),Z7563,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u46 Z691 46),(R Z4885 u8 8),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u27 Z1371 27),(R (R Z5759 u36 36) u42 42),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u104 Z2481 104),Z6777,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3302⟩,⟨⟨Z820,Z5076,Z820,Z820⟩,⟨Z1524,Z5890,Z1524,Z1524⟩,⟨Z2689,(R Z6958 u70 70),Z2689,Z2689⟩,Z3572⟩⟩,⟨⟨⟨Z185,Z3866,Z185,Z185⟩,⟨Z1038,(R Z5318 u42 42),Z1038,Z1038⟩,⟨Z1658,Z6258,Z1658,Z1658⟩,⟨(R u121 Z2940 121),Z7352,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4804 u8 8) u42 42),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1224 u8 8),(R Z5544 u36 36),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2242 44),Z6525,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3211,Z7726,Z3211,Z3211⟩⟩,⟨⟨Z754,Z4904,Z754,Z754⟩,⟨(R u91 Z1392 91),(R Z5777 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2588 u98 98) u118 118),Z6824,(R (R Z2588 u98 98) u118 118),(R (R Z2588 u98 98) u118 118)⟩,Z3326⟩,⟨⟨Z901,Z5097,Z901,Z901⟩,⟨Z1542,Z5975,Z1542,Z1542⟩,⟨(R u54 Z2760 54),(R Z7027 u70 70),(R u54 Z2760 54),(R u54 Z2760 54)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z910,(R Z5105 u36 36),Z910,Z910⟩,⟨Z1547,Z5986,Z1547,Z1547⟩,⟨(R u54 Z2771 54),(R Z7036 u70 70),(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨Z191,Z3883,Z191,Z191⟩,⟨(R u85 Z1070 85),Z5361,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1765,Z6280,Z1765,Z1765⟩,⟨(R u121 Z2945 121),Z7400,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4811 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1231,(R Z5549 u36 36),Z1231,Z1231⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6585,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z3239,Z7790,Z3239,Z3239⟩⟩,⟨⟨Z760,Z4926,Z760,Z760⟩,⟨(R u27 Z1399 27),(R Z5785 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2593 u98 98) u118 118),Z6835,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,(R (R Z5148 u36 36) u42 42),Z935,Z935⟩,⟨(R u27 Z1572 27),(R Z6038 u70 70),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2839,Z7086,Z2839,Z2839⟩⟩,⟨⟨Z331,(R Z4747 u8 8),Z331,Z331⟩,⟨(R u85 Z1122 85),Z5404,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1854,Z6335,Z1854,Z1854⟩,⟨Z2998,Z7443,Z2998,Z2998⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4849 u8 8) u36 36),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1251,(R Z5678 u42 42),Z1251,Z1251⟩,⟨Z2401,Z6699,Z2401,Z2401⟩,Z3269⟩,⟨⟨Z780,(R Z5014 u36 36),Z780,Z780⟩,⟨Z1447,(R Z5813 u42 42),Z1447,Z1447⟩,⟨Z2648,(R Z6896 u70 70),Z2648,Z2648⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3792,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1001,Z5175,Z1001,Z1001⟩,⟨Z1623,(R Z6082 u70 70),Z1623,Z1623⟩,⟨(R u54 Z2872 54),Z7144,(R u54 Z2872 54),(R u54 Z2872 54)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4768 u8 8),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u85 Z1178 85),Z5451,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u104 (R u102 Z2051 102) 104),Z6367,(R u104 (R u102 Z2051 102) 104),(R u104 (R u102 Z2051 102) 104)⟩,⟨Z3093,Z7517,Z3093,Z3093⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4869 u8 8) u42 42),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1344,Z5747,Z1344,Z1344⟩,⟨(R u46 Z2439 46),Z6736,(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3288⟩,⟨⟨Z807,Z5047,Z807,Z807⟩,⟨Z1507,Z5855,Z1507,Z1507⟩,⟨Z2677,(R Z6937 u70 70),Z2677,Z2677⟩,Z3540⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3830,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1027,(R Z5258 u36 36),Z1027,Z1027⟩,⟨Z1647,Z6154,Z1647,Z1647⟩,⟨(R u57 Z2929 57),Z7319,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4790 u8 8) u42 42),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1203,(R Z5479 u42 42),Z1203,Z1203⟩,⟨Z2209,Z6478,Z2209,Z2209⟩,⟨(R u54 Z3173 54),Z7641,(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4890 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1380 91),(R Z5765 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2516 121),Z6789,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3309⟩,⟨⟨Z827,Z5082,Z827,Z827⟩,⟨Z1530,(R Z5956 u70 70),Z1530,Z1530⟩,⟨Z2694,(R Z6980 u70 70),Z2694,Z2694⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3647,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z920,(R Z5128 u36 36),Z920,Z920⟩,⟨Z1551,Z6010,Z1551,Z1551⟩,⟨(R u54 (R Z2778 u38 38) 54),Z7059,(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3888,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z5376 u36 36),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6295,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u57 Z2953 57),Z7409,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4819 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1235,(R Z5598 u36 36),Z1235,Z1235⟩,⟨(R u46 Z2339 46),Z6593,(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨Z3251,Z7844,Z3251,Z3251⟩⟩,⟨⟨Z765,Z4946,Z765,Z765⟩,⟨(R u27 Z1404 27),(R Z5789 u42 42),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2618,Z6874,Z2618,Z2618⟩,Z3373⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3746,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u27 Z954 27),(R Z5153 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1586 91),(R Z6043 u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2855 u103 103) u117 117),Z7094,(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨(R Z347 u69 69),(R Z4753 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R Z1147 u70 70) u118 118),Z5408,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u37 Z1880 37),Z6343,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7481,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4855 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5709 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2414,(R Z6713 u70 70),Z2414,Z2414⟩,Z3273⟩,⟨⟨Z787,(R Z5020 u36 36),Z787,Z787⟩,⟨Z1476,Z5834,Z1476,Z1476⟩,⟨Z2654,(R Z6917 u70 70),Z2654,Z2654⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1006,Z5180,Z1006,Z1006⟩,⟨Z1630,(R Z6093 u70 70),Z1630,Z1630⟩,⟨Z2890,Z7168,Z2890,Z2890⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4775 u8 8) u42 42),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1183,Z5462,Z1183,Z1183⟩,⟨(R u104 Z2055 104),Z6384,(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R Z3101 u108 108),Z7535,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u46 Z675 46),(R (R Z4873 u8 8) u42 42),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u74 Z1350 74),Z5751,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u46 (R u44 Z2447 44) 46),Z6744,(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,Z3294⟩,⟨⟨Z811,Z5062,Z811,Z811⟩,⟨Z1511,Z5860,Z1511,Z1511⟩,⟨Z2682,(R Z6945 u70 70),Z2682,Z2682⟩,Z3547⟩⟩,⟨⟨⟨Z174,Z3854,Z174,Z174⟩,⟨Z1031,(R Z5272 u36 36),Z1031,Z1031⟩,⟨Z1651,Z6166,Z1651,Z1651⟩,⟨(R u121 Z2933 121),Z7339,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z503 74),(R Z4794 u8 8),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1210,Z5496,Z1210,Z1210⟩,⟨(R Z2219 u108 108),Z6488,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3188,Z7658,Z3188,Z3188⟩⟩,⟨⟨Z728,(R Z4895 u8 8),Z728,Z728⟩,⟨(R u91 Z1384 91),(R Z5770 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2541,Z6797,Z2541,Z2541⟩,Z3313⟩,⟨⟨(R u65 Z859 65),Z5086,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1535,Z5960,Z1535,Z1535⟩,⟨Z2698,(R Z6988 u70 70),Z2698,Z2698⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z5135,Z925,Z925⟩,⟨(R u27 Z1558 27),Z6021,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2813,Z7067,Z2813,Z2813⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4605 u42 42),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1106,(R Z5381 u36 36),Z1106,Z1106⟩,⟨Z1811,Z6306,Z1811,Z1811⟩,⟨(R u121 Z2975 121),Z7429,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z570,(R Z4831 u8 8),Z570,Z570⟩,⟨Z1241,(R Z5616 u36 36),Z1241,Z1241⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6674,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3260⟩,⟨⟨Z771,(R Z4956 u36 36),Z771,Z771⟩,⟨(R u91 Z1424 91),(R Z5799 u42 42),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2627,Z6880,Z2627,Z2627⟩,Z3380⟩⟩,⟨⟨⟨Z88,Z3752,Z88,Z88⟩,⟨(R u91 Z971 91),(R Z5159 u42 42),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1596 91),(R Z6053 u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2859,Z7116,Z2859,Z2859⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z4758 u8 8) u36 36),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1168,Z5412,Z1168,Z1168⟩,⟨(R u37 Z1970 37),Z6353,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7488,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z640,(R (R (R Z4859 u8 8) u36 36) u42 42),Z640,Z640⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5713 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2429 u103 103) u109 109),(R Z6719 u70 70),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3277⟩,⟨⟨Z796,(R Z5028 u42 42),Z796,Z796⟩,⟨(R u85 Z1487 85),Z5847,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2662,(R Z6923 u70 70),Z2662,Z2662⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1014,Z5187,Z1014,Z1014⟩,⟨Z1636,(R Z6098 u70 70),Z1636,Z1636⟩,⟨Z2894,Z7295,Z2894,Z2894⟩⟩,⟨⟨(R u65 Z447 65),(R Z4781 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1188 85),(R Z5469 u36 36),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2086 u33 33) u42 42),Z6394,(R (R Z2086 u33 33) u42 42),(R (R Z2086 u33 33) u42 42)⟩,⟨(R u57 Z3112 57),Z7559,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z685,(R Z4879 u8 8),Z685,Z685⟩,⟨(R u27 Z1363 27),(R (R Z5755 u36 36) u42 42),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u104 Z2469 104),Z6767,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3299⟩,⟨⟨Z817,Z5072,Z817,Z817⟩,⟨Z1518,Z5871,Z1518,Z1518⟩,⟨Z2686,(R Z6954 u70 70),Z2686,Z2686⟩,Z3563⟩⟩,⟨⟨⟨Z181,Z3861,Z181,Z181⟩,⟨Z1035,Z5294,Z1035,Z1035⟩,⟨Z1655,Z6249,Z1655,Z1655⟩,⟨(R u121 Z2937 121),Z7348,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4798 u8 8),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1219,(R Z5511 u36 36),Z1219,Z1219⟩,⟨(R u44 Z2229 44),Z6517,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R (R Z3208 u110 110) u118 118),Z7681,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z751,(R Z4901 u8 8),Z751,Z751⟩,⟨(R u91 Z1389 91),(R Z5774 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u54 (R u34 Z2560 34) 54),Z6805,(R u54 (R u34 Z2560 34) 54),(R u54 (R u34 Z2560 34) 54)⟩,Z3317⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5092 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1539,Z5972,Z1539,Z1539⟩,⟨(R u54 Z2755 54),(R Z7005 u70 70),(R u54 Z2755 54),(R u54 Z2755 54)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,Z5144,Z931,Z931⟩,⟨(R u27 Z1565 27),(R Z6029 u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2827,Z7078,Z2827,Z2827⟩⟩,⟨⟨(R Z322 u8 8),(R Z4740 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u54 Z1111 54),(R Z5388 u42 42),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R Z1815 u97 97),Z6316,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u121 Z2979 121),Z7435,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4842 u8 8),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1247,(R (R Z5663 u36 36) u42 42),Z1247,Z1247⟩,⟨Z2386,Z6694,Z2386,Z2386⟩,Z3265⟩,⟨⟨Z775,(R Z5002 u36 36),Z775,Z775⟩,⟨(R u91 Z1428 91),(R Z5807 u42 42),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2644,(R Z6887 u70 70),Z2644,Z2644⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3757,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z980 91),Z5165,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1614,(R Z6058 u70 70),Z1614,Z1614⟩,⟨Z2864,Z7126,Z2864,Z2864⟩⟩,⟨⟨Z387,(R Z4764 u8 8),Z387,Z387⟩,⟨(R Z1174 u21 21),Z5432,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1974 37),Z6358,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u44 Z3072 44),Z7508,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4863 u8 8) u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1307,Z5734,Z1307,Z1307⟩,⟨(R (R Z2434 u103 103) u109 109),(R Z6727 u70 70),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3281⟩,⟨⟨(R Z802 u8 8),Z5041,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1501,Z5851,Z1501,Z1501⟩,⟨(R Z2673 u36 36),(R Z6931 u70 70),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3508⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3822,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1021,Z5191,Z1021,Z1021⟩,⟨Z1643,Z6114,Z1643,Z1643⟩,⟨(R u104 Z2904 104),Z7309,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4785 u8 8),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1194,(R Z5474 u42 42),Z1194,Z1194⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z6458,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z3144 121),Z7566,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z692 u10 10),(R Z4886 u8 8),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u27 Z1372 27),(R (R Z5760 u36 36) u42 42),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R Z2484 u108 108) u110 110),Z6779,(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,Z3303⟩,⟨⟨Z822,Z5077,Z822,Z822⟩,⟨Z1525,Z5946,Z1525,Z1525⟩,⟨Z2690,(R Z6971 u70 70),Z2690,Z2690⟩,Z3575⟩⟩,⟨⟨⟨Z187,Z3868,Z187,Z187⟩,⟨Z1039,Z5321,Z1039,Z1039⟩,⟨(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),Z6260,(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R u121 Z2941 121),Z7365,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4806 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1225 u8 8),(R Z5545 u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R (R Z2244 u36 36) u42 42) 44),Z6526,(R u44 (R (R Z2244 u36 36) u42 42) 44),(R u44 (R (R Z2244 u36 36) u42 42) 44)⟩,⟨Z3219,Z7728,Z3219,Z3219⟩⟩,⟨⟨Z755,Z4908,Z755,Z755⟩,⟨(R u91 Z1393 91),(R Z5779 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2589 u118 118),Z6825,(R Z2589 u118 118),(R Z2589 u118 118)⟩,Z3333⟩,⟨⟨Z904,Z5099,Z904,Z904⟩,⟨Z1543,Z5976,Z1543,Z1543⟩,⟨(R u54 Z2762 54),(R Z7029 u70 70),(R u54 Z2762 54),(R u54 Z2762 54)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z911,Z5111,Z911,Z911⟩,⟨Z1548,Z5987,Z1548,Z1548⟩,⟨(R u54 (R Z2774 u38 38) 54),Z7054,(R u54 (R Z2774 u38 38) 54),(R u54 (R Z2774 u38 38) 54)⟩⟩,⟨⟨Z192,Z3884,Z192,Z192⟩,⟨(R u85 Z1079 85),(R Z5363 u36 36),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6285,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u57 Z2947 57),Z7402,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4812 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1232,(R Z5550 u36 36),Z1232,Z1232⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6586,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z3245,Z7792,Z3245,Z3245⟩⟩,⟨⟨Z761,(R Z4927 u36 36),Z761,Z761⟩,⟨(R u27 Z1401 27),(R Z5786 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2594,Z6837,Z2594,Z2594⟩,Z3353⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3742,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z936,(R Z5149 u36 36),Z936,Z936⟩,⟨(R u91 Z1580 91),(R Z6040 u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2841,Z7090,Z2841,Z2841⟩⟩,⟨⟨Z332,(R Z4748 u8 8),Z332,Z332⟩,⟨(R u85 Z1123 85),Z5405,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u104 Z1863 104),Z6336,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2999,Z7457,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4850 u8 8) u42 42),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1252,Z5693,Z1252,Z1252⟩,⟨Z2403,Z6700,Z2403,Z2403⟩,Z3270⟩,⟨⟨Z781,(R Z5017 u36 36),Z781,Z781⟩,⟨(R Z1469 u21 21),(R Z5814 u42 42),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2649,(R Z6897 u70 70),Z2649,Z2649⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1002,Z5176,Z1002,Z1002⟩,⟨Z1626,(R Z6084 u70 70),Z1626,Z1626⟩,⟨(R u54 Z2874 54),Z7163,(R u54 Z2874 54),(R u54 Z2874 54)⟩⟩,⟨⟨(R u104 Z398 104),(R Z4769 u8 8),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1180,Z5452,Z1180,Z1180⟩,⟨(R u104 (R u102 Z2052 102) 104),Z6381,(R u104 (R u102 Z2052 102) 104),(R u104 (R u102 Z2052 102) 104)⟩,⟨Z3096,Z7518,Z3096,Z3096⟩⟩,⟨⟨Z671,(R (R Z4870 u8 8) u42 42),Z671,Z671⟩,⟨(R u74 Z1345 74),Z5748,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2441 44),Z6737,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3291⟩,⟨⟨Z808,Z5053,Z808,Z808⟩,⟨Z1508,Z5856,Z1508,Z1508⟩,⟨Z2679,(R Z6941 u70 70),Z2679,Z2679⟩,Z3543⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3832,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1028,Z5261,Z1028,Z1028⟩,⟨Z1648,Z6156,Z1648,Z1648⟩,⟨(R u121 Z2930 121),Z7332,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z500 74),(R Z4791 u8 8),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1205,(R Z5480 u42 42),Z1205,Z1205⟩,⟨Z2211,Z6480,Z2211,Z2211⟩,⟨(R u46 Z3174 46),Z7642,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z4891 u8 8),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u91 Z1381 91),(R Z5767 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2523 121),Z6791,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3310⟩,⟨⟨Z828,Z5083,Z828,Z828⟩,⟨Z1531,Z5957,Z1531,Z1531⟩,⟨Z2695,(R Z6981 u70 70),Z2695,Z2695⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z921,(R Z5129 u42 42),Z921,Z921⟩,⟨Z1552,Z6011,Z1552,Z1552⟩,⟨(R u54 (R Z2779 u38 38) 54),Z7063,(R u54 (R Z2779 u38 38) 54),(R u54 (R Z2779 u38 38) 54)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4153 u42 42),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z5378 u36 36),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R Z1791 u33 33),Z6296,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u57 Z2955 57),Z7410,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4822 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1236,Z5606,Z1236,Z1236⟩,⟨(R u46 Z2345 46),Z6594,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3257,Z7845,Z3257,Z3257⟩⟩,⟨⟨Z766,Z4947,Z766,Z766⟩,⟨(R u91 Z1421 91),(R Z5793 u42 42),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2621,Z6876,Z2621,Z2621⟩,Z3375⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3747,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z964 91),(R Z5154 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1590 91),(R Z6044 u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2856 u103 103) u117 117),Z7107,(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R Z4754 u8 8),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1148,Z5409,Z1148,Z1148⟩,⟨(R u37 Z1885 37),Z6344,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7482,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z618,(R Z4856 u8 8),Z618,Z618⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5710 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2415,(R Z6715 u70 70),Z2415,Z2415⟩,Z3274⟩,⟨⟨Z789,(R Z5021 u42 42),Z789,Z789⟩,⟨(R u85 Z1481 85),Z5839,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2656,(R Z6918 u70 70),Z2656,Z2656⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1008,Z5181,Z1008,Z1008⟩,⟨Z1632,(R Z6094 u70 70),Z1632,Z1632⟩,⟨(R u104 Z2891 104),Z7169,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4776 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1184,(R (R Z5464 u36 36) u42 42),Z1184,Z1184⟩,⟨(R u104 Z2056 104),Z6386,(R u104 Z2056 104),(R u104 Z2056 104)⟩,⟨(R Z3102 u108 108),Z7537,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z679,(R (R Z4874 u8 8) u42 42),Z679,Z679⟩,⟨(R u74 Z1352 74),Z5752,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u46 (R u44 Z2448 44) 46),Z6746,(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,Z3295⟩,⟨⟨Z813,Z5065,Z813,Z813⟩,⟨Z1512,Z5863,Z1512,Z1512⟩,⟨Z2683,(R Z6947 u70 70),Z2683,Z2683⟩,Z3548⟩⟩,⟨⟨⟨Z175,Z3858,Z175,Z175⟩,⟨Z1032,(R Z5273 u36 36),Z1032,Z1032⟩,⟨Z1652,Z6237,Z1652,Z1652⟩,⟨(R u121 Z2934 121),Z7341,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4795 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1212,Z5497,Z1212,Z1212⟩,⟨(R Z2220 u108 108),Z6490,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3197,Z7659,Z3197,Z3197⟩⟩,⟨⟨Z733,(R Z4898 u8 8),Z733,Z733⟩,⟨(R u91 Z1385 91),(R Z5771 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u54 (R u34 Z2553 34) 54),Z6801,(R u54 (R u34 Z2553 34) 54),(R u54 (R u34 Z2553 34) 54)⟩,Z3314⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5088,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1536,Z5965,Z1536,Z1536⟩,⟨Z2699,(R Z6990 u70 70),Z2699,Z2699⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z927,Z5136,Z927,Z927⟩,⟨(R u27 Z1559 27),Z6022,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2815,Z7068,Z2815,Z2815⟩⟩,⟨⟨(R Z272 u38 38),Z4657,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1107,(R Z5382 u42 42),Z1107,Z1107⟩,⟨(R (R Z1812 u97 97) u103 103),Z6307,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u121 Z2976 121),Z7430,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4832 u8 8),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1242,Z5634,Z1242,Z1242⟩,⟨(R u46 (R (R Z2354 u38 38) u42 42) 46),Z6681,(R u46 (R (R Z2354 u38 38) u42 42) 46),(R u46 (R (R Z2354 u38 38) u42 42) 46)⟩,Z3262⟩,⟨⟨Z772,(R Z4957 u42 42),Z772,Z772⟩,⟨(R u91 Z1425 91),(R Z5800 u42 42),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2630,Z6883,Z2630,Z2630⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3753,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z973 91),(R Z5161 u42 42),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1597 91),(R Z6054 u70 70),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u54 Z2860 54),Z7117,(R u54 Z2860 54),(R u54 Z2860 54)⟩⟩,⟨⟨Z384,(R (R Z4759 u8 8) u42 42),Z384,Z384⟩,⟨(R Z1169 u21 21),(R Z5421 u36 36),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1971 37),Z6354,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z3052,Z7501,Z3052,Z3052⟩⟩,⟨⟨Z642,(R (R Z4860 u8 8) u36 36),Z642,Z642⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5714 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2430 u103 103) u109 109),(R Z6720 u70 70),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3278⟩,⟨⟨(R Z798 u8 8),Z5032,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u85 Z1493 85),Z5848,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2665,(R Z6927 u70 70),Z2665,Z2665⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1016,Z5188,Z1016,Z1016⟩,⟨Z1640,(R Z6100 u70 70),Z1640,Z1640⟩,⟨(R u104 Z2895 104),Z7296,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4782 u8 8),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u85 Z1189 85),(R Z5470 u36 36),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2093 121),Z6396,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z3118 57),Z7560,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u46 Z686 46),(R Z4882 u8 8),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u27 Z1364 27),(R (R Z5757 u36 36) u42 42),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u104 Z2470 104),Z6768,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3300⟩,⟨⟨Z818,Z5073,Z818,Z818⟩,⟨Z1520,Z5872,Z1520,Z1520⟩,⟨Z2687,(R Z6955 u70 70),Z2687,Z2687⟩,Z3564⟩⟩,⟨⟨⟨Z182,Z3862,Z182,Z182⟩,⟨Z1036,Z5297,Z1036,Z1036⟩,⟨Z1656,Z6251,Z1656,Z1656⟩,⟨(R u121 Z2938 121),Z7349,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4802 u8 8),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1222 u8 8),(R Z5522 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2230 44),Z6519,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R (R Z3209 u110 110) u118 118),Z7683,(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨Z752,(R Z4902 u8 8),Z752,Z752⟩,⟨(R u91 Z1390 91),(R Z5775 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2571,Z6818,Z2571,Z2571⟩,Z3321⟩,⟨⟨Z883,(R Z5093 u42 42),Z883,Z883⟩,⟨Z1540,Z5973,Z1540,Z1540⟩,⟨(R u54 Z2757 54),(R Z7007 u70 70),(R u54 Z2757 54),(R u54 Z2757 54)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3697,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z932,Z5145,Z932,Z932⟩,⟨(R u27 Z1566 27),(R Z6030 u70 70),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2829,Z7080,Z2829,Z2829⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4741 u8 8) u36 36),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u54 Z1113 54),Z5397,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6332,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u121 Z2980 121),Z7439,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4843 u8 8),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1248,(R Z5668 u36 36),Z1248,Z1248⟩,⟨Z2388,Z6696,Z2388,Z2388⟩,Z3266⟩,⟨⟨Z776,Z5005,Z776,Z776⟩,⟨(R u91 Z1429 91),(R Z5809 u42 42),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2645,(R Z6889 u70 70),Z2645,Z2645⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z982 91),Z5171,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1620,(R Z6060 u70 70),Z1620,Z1620⟩,⟨Z2866,Z7127,Z2866,Z2866⟩⟩,⟨⟨(R u104 Z388 104),(R Z4765 u8 8),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u85 Z1175 85),Z5441,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u104 (R u102 Z2048 102) 104),Z6359,(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,⟨Z3074,Z7510,Z3074,Z3074⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z4864 u8 8) u36 36),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1329,Z5735,Z1329,Z1329⟩,⟨Z2435,(R Z6729 u70 70),Z2435,Z2435⟩,Z3282⟩,⟨⟨(R Z803 u8 8),Z5042,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1502,Z5852,Z1502,Z1502⟩,⟨Z2674,(R Z6932 u70 70),Z2674,Z2674⟩,Z3512⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3823,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1022,Z5192,Z1022,Z1022⟩,⟨Z1644,Z6116,Z1644,Z1644⟩,⟨(R u104 Z2905 104),Z7311,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u74 Z496 74),(R Z4786 u8 8),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1199,(R Z5475 u42 42),Z1199,Z1199⟩,⟨Z2170,Z6460,Z2170,Z2170⟩,⟨Z3158,Z7634,Z3158,Z3158⟩⟩,⟨⟨(R u74 Z698 74),(R Z4887 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1377 27),(R Z5761 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2488,Z6781,Z2488,Z2488⟩,Z3305⟩,⟨⟨Z824,(R Z5078 u36 36),Z824,Z824⟩,⟨Z1527,(R Z5953 u70 70),Z1527,Z1527⟩,⟨Z2691,(R Z6973 u70 70),Z2691,Z2691⟩,Z3577⟩⟩,⟨⟨⟨Z188,Z3875,Z188,Z188⟩,⟨Z1040,Z5322,Z1040,Z1040⟩,⟨(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),Z6274,(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R u121 Z2942 121),Z7391,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4807 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1227 u8 8),(R Z5546 u36 36),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R (R Z2245 u36 36) u42 42) 44),Z6528,(R u44 (R (R Z2245 u36 36) u42 42) 44),(R u44 (R (R Z2245 u36 36) u42 42) 44)⟩,⟨Z3233,Z7729,Z3233,Z3233⟩⟩,⟨⟨Z757,Z4910,Z757,Z757⟩,⟨(R u27 Z1395 27),(R Z5780 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2590 u98 98) u118 118),Z6827,(R (R Z2590 u98 98) u118 118),(R (R Z2590 u98 98) u118 118)⟩,Z3339⟩,⟨⟨Z906,Z5100,Z906,Z906⟩,⟨Z1544,Z5982,Z1544,Z1544⟩,⟨(R u54 Z2764 54),(R Z7030 u70 70),(R u54 Z2764 54),(R u54 Z2764 54)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3644,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z914,Z5112,Z914,Z914⟩,⟨Z1549,Z5994,Z1549,Z1549⟩,⟨(R u54 (R Z2776 u38 38) 54),Z7056,(R u54 (R Z2776 u38 38) 54),(R u54 (R Z2776 u38 38) 54)⟩⟩,⟨⟨Z193,Z3886,Z193,Z193⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5367,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6293,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u57 Z2948 57),Z7406,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4815 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1233,Z5587,Z1233,Z1233⟩,⟨(R u37 Z2291 37),Z6587,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3246,Z7793,Z3246,Z3246⟩⟩,⟨⟨Z763,Z4930,Z763,Z763⟩,⟨(R u27 Z1402 27),(R Z5787 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2600,Z6838,Z2600,Z2600⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3743,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z941 27),(R Z5150 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1584 91),(R Z6041 u70 70),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2850,Z7091,Z2850,Z2850⟩⟩,⟨⟨Z334,(R Z4751 u8 8),Z334,Z334⟩,⟨(R u85 Z1126 85),Z5406,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6341,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7459,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4852 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1253,Z5700,Z1253,Z1253⟩,⟨Z2404,Z6710,Z2404,Z2404⟩,Z3271⟩,⟨⟨Z783,(R Z5018 u36 36),Z783,Z783⟩,⟨Z1470,(R Z5816 u42 42),Z1470,Z1470⟩,⟨Z2651,(R Z6899 u70 70),Z2651,Z2651⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1004,Z5177,Z1004,Z1004⟩,⟨Z1628,(R Z6086 u70 70),Z1628,Z1628⟩,⟨Z2877,Z7165,Z2877,Z2877⟩⟩,⟨⟨(R u104 Z399 104),(R Z4773 u8 8),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1181,(R Z5454 u36 36),Z1181,Z1181⟩,⟨(R u104 (R u102 Z2053 102) 104),Z6382,(R u104 (R u102 Z2053 102) 104),(R u104 (R u102 Z2053 102) 104)⟩,⟨(R Z3099 u108 108),Z7520,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z673,(R (R Z4871 u8 8) u42 42),Z673,Z673⟩,⟨(R u74 Z1347 74),Z5749,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 Z2442 44),Z6739,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3292⟩,⟨⟨Z809,Z5055,Z809,Z809⟩,⟨Z1509,Z5857,Z1509,Z1509⟩,⟨Z2680,(R Z6942 u70 70),Z2680,Z2680⟩,Z3545⟩⟩,⟨⟨⟨Z172,Z3840,Z172,Z172⟩,⟨Z1029,(R (R Z5268 u36 36) u42 42),Z1029,Z1029⟩,⟨Z1649,Z6162,Z1649,Z1649⟩,⟨(R u121 Z2931 121),Z7334,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4792 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1206,Z5490,Z1206,Z1206⟩,⟨Z2214,Z6485,Z2214,Z2214⟩,⟨(R u54 (R u46 Z3175 46) 54),Z7655,(R u54 (R u46 Z3175 46) 54),(R u54 (R u46 Z3175 46) 54)⟩⟩,⟨⟨Z724,(R Z4892 u8 8),Z724,Z724⟩,⟨(R u91 Z1382 91),(R Z5768 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u121 Z2529 121),Z6794,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3311⟩,⟨⟨Z829,Z5084,Z829,Z829⟩,⟨Z1533,Z5958,Z1533,Z1533⟩,⟨Z2696,(R Z6983 u70 70),Z2696,Z2696⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3651,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z922,Z5133,Z922,Z922⟩,⟨Z1553,Z6014,Z1553,Z1553⟩,⟨Z2806,Z7064,Z2806,Z2806⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4593 u42 42),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z5379 u36 36),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z1799,Z6304,Z1799,Z1799⟩,⟨(R u121 Z2973 121),Z7423,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z560,(R Z4827 u8 8),Z560,Z560⟩,⟨Z1238,(R Z5609 u36 36),Z1238,Z1238⟩,⟨(R u46 (R (R Z2350 u38 38) u42 42) 46),Z6596,(R u46 (R (R Z2350 u38 38) u42 42) 46),(R u46 (R (R Z2350 u38 38) u42 42) 46)⟩,⟨Z3258,Z7848,Z3258,Z3258⟩⟩,⟨⟨Z768,Z4948,Z768,Z768⟩,⟨(R u91 Z1422 91),(R Z5796 u42 42),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2623,Z6877,Z2623,Z2623⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3749,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z967 91),(R Z5155 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1591 91),(R Z6046 u70 70),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2857 u103 103),Z7113,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R Z4755 u8 8),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1158,Z5410,Z1158,Z1158⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6346,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7484,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z621,(R Z4857 u8 8),Z621,Z621⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5711 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2418,(R Z6716 u70 70),Z2418,Z2418⟩,Z3275⟩,⟨⟨Z790,(R Z5022 u42 42),Z790,Z790⟩,⟨(R u85 Z1482 85),Z5840,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2658,(R Z6920 u70 70),Z2658,Z2658⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3814,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1009,Z5183,Z1009,Z1009⟩,⟨Z1634,(R Z6095 u70 70),Z1634,Z1634⟩,⟨Z2892,Z7172,Z2892,Z2892⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4777 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 Z1186 85),(R Z5465 u36 36),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u104 Z2057 104),Z6388,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R Z3103 u108 108),Z7538,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u46 Z680 46),(R (R Z4875 u8 8) u42 42),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u74 Z1353 74),(R (R Z5753 u36 36) u42 42),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u46 Z2451 46),Z6764,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3296⟩,⟨⟨Z814,Z5066,Z814,Z814⟩,⟨Z1513,Z5869,Z1513,Z1513⟩,⟨Z2684,(R Z6948 u70 70),Z2684,Z2684⟩,Z3550⟩⟩,⟨⟨⟨Z176,Z3859,Z176,Z176⟩,⟨Z1033,(R Z5281 u42 42),Z1033,Z1033⟩,⟨Z1653,Z6239,Z1653,Z1653⟩,⟨(R u121 Z2935 121),Z7342,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z506 74),(R Z4796 u8 8),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1214,Z5498,Z1214,Z1214⟩,⟨(R Z2221 u108 108),Z6492,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R (R Z3205 u110 110) u118 118),Z7678,(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z739,(R Z4899 u8 8),Z739,Z739⟩,⟨(R u91 Z1387 91),(R Z5772 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u54 Z2554 54),Z6802,(R u54 Z2554 54),(R u54 Z2554 54)⟩,Z3315⟩,⟨⟨(R u65 Z866 65),Z5090,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1537,Z5967,Z1537,Z1537⟩,⟨(R u54 (R u37 Z2703 37) 54),(R Z6991 u70 70),(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,(R Z5138 u36 36),Z929,Z929⟩,⟨(R u27 Z1560 27),Z6024,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2819,Z7070,Z2819,Z2819⟩⟩,⟨⟨Z300,(R Z4735 u8 8),Z300,Z300⟩,⟨(R u54 Z1108 54),(R Z5383 u42 42),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6308,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u121 Z2977 121),Z7432,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z582,(R Z4834 u8 8),Z582,Z582⟩,⟨Z1244,(R Z5653 u36 36),Z1244,Z1244⟩,⟨(R u46 (R (R Z2355 u38 38) u42 42) 46),Z6686,(R u46 (R (R Z2355 u38 38) u42 42) 46),(R u46 (R (R Z2355 u38 38) u42 42) 46)⟩,Z3263⟩,⟨⟨Z773,Z4959,Z773,Z773⟩,⟨(R u91 Z1426 91),(R Z5803 u42 42),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2639,(R Z6885 u70 70),Z2639,Z2639⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3754,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z977 91),(R Z5162 u42 42),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1598 91),(R Z6055 u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u54 Z2861 54),Z7123,(R u54 Z2861 54),(R u54 Z2861 54)⟩⟩,⟨⟨Z385,(R Z4761 u8 8),Z385,Z385⟩,⟨(R Z1170 u21 21),Z5425,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1972 37),Z6355,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u44 Z3066 44),Z7503,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z643,(R (R Z4861 u8 8) u36 36),Z643,Z643⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5715 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z6722 u70 70),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3279⟩,⟨⟨(R Z799 u8 8),Z5038,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1496,Z5849,Z1496,Z1496⟩,⟨(R Z2670 u36 36),(R Z6928 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3495⟩⟩,⟨⟨⟨Z139,Z3820,Z139,Z139⟩,⟨Z1018,Z5189,Z1018,Z1018⟩,⟨Z1641,Z6106,Z1641,Z1641⟩,⟨(R u104 Z2902 104),Z7303,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4783 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u85 Z1190 85),(R Z5471 u36 36),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2100 121),Z6450,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z3132 121),Z7562,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u46 Z687 46),(R Z4883 u8 8),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u27 Z1365 27),(R (R Z5758 u36 36) u42 42),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2471,Z6775,Z2471,Z2471⟩,Z3301⟩,⟨⟨Z819,Z5074,Z819,Z819⟩,⟨Z1521,(R Z5878 u70 70),Z1521,Z1521⟩,⟨Z2688,(R Z6957 u70 70),Z2688,Z2688⟩,Z3566⟩⟩,⟨⟨⟨Z184,Z3864,Z184,Z184⟩,⟨Z1037,(R Z5317 u36 36),Z1037,Z1037⟩,⟨Z1657,Z6252,Z1657,Z1657⟩,⟨(R u121 Z2939 121),Z7351,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4803 u8 8) u36 36),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1223,(R Z5532 u36 36),Z1223,Z1223⟩,⟨(R u44 Z2233 44),Z6520,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R (R Z3210 u110 110) u118 118),Z7704,(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z753,(R Z4903 u8 8),Z753,Z753⟩,⟨(R u91 Z1391 91),(R Z5776 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2582,Z6820,Z2582,Z2582⟩,Z3322⟩,⟨⟨Z896,Z5095,Z896,Z896⟩,⟨Z1541,Z5974,Z1541,Z1541⟩,⟨(R u54 Z2758 54),(R Z7008 u70 70),(R u54 Z2758 54),(R u54 Z2758 54)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨Z35,Z3699,Z35,Z35⟩,⟨Z933,Z5146,Z933,Z933⟩,⟨(R u27 Z1570 27),(R Z6031 u70 70),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2830,Z7083,Z2830,Z2830⟩⟩,⟨⟨(R Z324 u8 8),(R Z4744 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u54 Z1114 54),Z5399,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u104 Z1850 104),Z6333,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u121 Z2981 121),Z7440,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4846 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1249,(R Z5671 u36 36),Z1249,Z1249⟩,⟨Z2389,Z6697,Z2389,Z2389⟩,Z3267⟩,⟨⟨Z777,(R (R Z5012 u36 36) u42 42),Z777,Z777⟩,⟨(R u91 Z1430 91),(R Z5811 u42 42),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2646,(R Z6890 u70 70),Z2646,Z2646⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3784,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z985,Z5172,Z985,Z985⟩,⟨Z1621,(R Z6066 u70 70),Z1621,Z1621⟩,⟨Z2868,Z7140,Z2868,Z2868⟩⟩,⟨⟨(R u104 Z389 104),(R Z4766 u8 8),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u85 Z1176 85),Z5443,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u104 (R u102 Z2049 102) 104),Z6360,(R u104 (R u102 Z2049 102) 104),(R u104 (R u102 Z2049 102) 104)⟩,⟨Z3089,Z7511,Z3089,Z3089⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4866 u8 8) u36 36),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R Z1330 u10 10),Z5736,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u46 (R u44 Z2436 44) 46),(R Z6730 u70 70),(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,Z3283⟩,⟨⟨Z804,Z5043,Z804,Z804⟩,⟨Z1504,Z5853,Z1504,Z1504⟩,⟨Z2675,(R Z6934 u70 70),Z2675,Z2675⟩,Z3536⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3824,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1025,(R Z5198 u36 36),Z1025,Z1025⟩,⟨Z1645,Z6122,Z1645,Z1645⟩,⟨(R Z2907 u118 118),Z7316,(R Z2907 u118 118),(R Z2907 u118 118)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4787 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1201,(R Z5476 u42 42),Z1201,Z1201⟩,⟨(R u44 Z2175 44),Z6474,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u54 (R u46 Z3166 46) 54),Z7638,(R u54 (R u46 Z3166 46) 54),(R u54 (R u46 Z3166 46) 54)⟩⟩,⟨⟨Z700,(R Z4888 u8 8),Z700,Z700⟩,⟨(R u91 Z1378 91),(R Z5763 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u57 Z2490 57),Z6782,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3306⟩,⟨⟨Z825,(R Z5079 u42 42),Z825,Z825⟩,⟨Z1528,(R Z5954 u70 70),Z1528,Z1528⟩,⟨Z2692,(R Z6977 u70 70),Z2692,Z2692⟩,Z3579⟩⟩,⟨⟨⟨Z189,Z3880,Z189,Z189⟩,⟨Z1041,(R Z5330 u36 36),Z1041,Z1041⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6276,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u121 Z2943 121),Z7393,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4809 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1228,(R Z5547 u36 36),Z1228,Z1228⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6530,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z3234,Z7732,Z3234,Z3234⟩⟩,⟨⟨Z758,Z4914,Z758,Z758⟩,⟨(R u27 Z1397 27),(R Z5783 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2591 u98 98),Z6828,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3341⟩,⟨⟨Z908,Z5101,Z908,Z908⟩,⟨Z1545,Z5984,Z1545,Z1545⟩,⟨(R u54 Z2766 54),(R Z7032 u70 70),(R u54 Z2766 54),(R u54 Z2766 54)⟩,Z3637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32177 ok32177)
