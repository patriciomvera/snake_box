import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s34824 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482761497348356702400) (lf 57349) (lf 57349)) (node (lf 125906229502117) (lf 1008908580441292858) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559265) (lf 1062947929356861476) (lf 17248559265) (lf 17248559265)) (node (lf 1117024664420122792) (lf 120955809267726) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1155211) (lf 3309885) (lf 1155211) (lf 1155211)) (node (lf 130304812884109) (lf 1135039056821846128) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449747535) (lf 7231754255613330292744) (lf 7449747535) (lf 7449747535)) (node (lf 70926084202577) (lf 90170288537626) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10671546503) (lf 3252619) (lf 10671546503) (lf 10671546503)) (node (lf 417815) (lf 9298167925027583557696) (lf 417815) (lf 417815)) (node (lf 6376087579) (lf 8781587002582412951560) (lf 6376087579) (lf 6376087579)) (node (lf 16443416757) (lf 7674728330355460833316) (lf 16443416757) (lf 16443416757))) (node (node (lf 52229017165839) (lf 1144001176099864606) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977645) (lf 990890333708189708) (lf 35738221977645) (lf 35738221977645)) (node (lf 12987084341976450695200) (lf 8117414146134136815628) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513899808129212) (lf 8707800060372300988486) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1204363) (lf 3260685) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 1035935129564659776) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878448541828) (lf 1071964470836232243) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129722712165) (lf 8191048004439824875540) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1171597) (lf 3457353) (lf 1171597) (lf 1171597)) (node (lf 11745468585) (lf 9371720692151699734552) (lf 11745468585) (lf 11745468585)) (node (lf 16040714383) (lf 7231790284410349322248) (lf 16040714383) (lf 16040714383)) (node (lf 1974509) (lf 8781587012478017601562) (lf 1974509) (lf 1974509))) (node (node (lf 720660063086346376) (lf 3383707) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1368215) (lf 9298276037806919712880) (lf 1368215) (lf 1368215)) (node (lf 6510321749) (lf 78074720927756) (lf 6510321749) (lf 6510321749)) (node (lf 1153058410315284664) (lf 8707800041680603316260) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7010483411371519295630) (lf 837764098019508268) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100906021037) (lf 1112496870032703508) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214430625952) (lf 8117504218126684389388) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 9445881521099734106302) (lf 8707854109065387671632) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 9463472261) (lf 9463472261)) (node (lf 11342749833) (lf 1135023663659057236) (lf 11342749833) (lf 11342749833)) (node (lf 180325276221448) (lf 13959299123) (lf 180325276221448) (lf 180325276221448)) (node (lf 130307497500845) (lf 7305793440084505690132) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10403094675) (lf 3490135) (lf 10403094675) (lf 10403094675)) (node (lf 1974465) (lf 9371954888128416448552) (lf 1974465) (lf 1974465)) (node (lf 51132995510293) (lf 8707583853505326350344) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007251) (lf 8707709967489032486944) (lf 2007251) (lf 2007251))) (node (node (lf 981871590588432522) (lf 864774695835664408) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 16711622837) (lf 806234502379896840) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 6051225687487578062860) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889607277) (lf 108864268189756) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10805829785) (lf 1135001673426501676) (lf 10805829785) (lf 10805829785)) (node (lf 4228341807) (lf 891797393312735258) (lf 4228341807) (lf 4228341807)) (node (lf 16443613413) (lf 81373390077966) (lf 16443613413) (lf 16443613413)) (node (lf 70926889590881) (lf 8781713149551467921500) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4764852231) (lf 3391797) (lf 4764852231) (lf 4764852231)) (node (lf 4094009357) (lf 1117015865977405536) (lf 4094009357) (lf 4094009357)) (node (lf 1925339) (lf 14899634270) (lf 1925339) (lf 1925339)) (node (lf 110620845065368920025317422) (lf 129752305074196) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 810731505810817156) (lf 3457383) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447589) (lf 9372026947921477763116) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269653250196) (lf 7305793433487435923464) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121131061) (lf 129753110380576) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241394709) (lf 783713205909569566) (lf 6241394709) (lf 6241394709)) (node (lf 855787295844221082) (lf 806222408020246540) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8265145767599913156766) (lf 8117288045344570212364) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139105067180253) (lf 8117504248913009967172) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1017911383462019235) (lf 1135014320159031342) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1581121) (lf 12013797408) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 7231970431693979353102) (lf 16040911047) (lf 16040911047)) (lf 141304358969537)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 8412490009117514285188) (lf 1080971125435793466) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 12617932860) (lf 581699) (lf 581699)) (node (lf 136355549839528) (lf 140747018862606) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 147337511018500) (lf 3440961) (lf 147337511018500) (lf 147337511018500)) (node (lf 7449468967) (lf 1144046259834699888) (lf 7449468967) (lf 7449468967)) (node (lf 5302181903) (lf 8117197971152999383048) (lf 5302181903) (lf 5302181903)) (node (lf 1657395039200706640) (lf 103364428267546) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 84626873552489231146975240) (lf 3449251) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 93696104730989123072213014) (lf 9372026958916594040896) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853147) (lf 130851011411976) (lf 14832853147) (lf 14832853147)) (node (lf 974935) (lf 8707745998485074772004) (lf 974935) (lf 974935))) (node (node (lf 88521357615255) (lf 878300894658461736) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311917) (lf 1071955127001006092) (lf 68723839311917) (lf 68723839311917)) (node (lf 141302345490641) (lf 107761535320076) (lf 141302345490641) (lf 141302345490641)) (node (lf 70927023726687) (lf 130855172161606) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 10920724715757726105608) (lf 1116999922857476160) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6912925767) (lf 936857579513495603) (lf 6912925767) (lf 6912925767)) (node (lf 68726792429613) (lf 7674566191972782178324) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1155209) (lf 3260747) (lf 1155209) (lf 1155209)) (node (lf 1433769) (lf 7822284261949826400280) (lf 1433769) (lf 1433769)) (node (lf 15101206735) (lf 8117233999950018412552) (lf 15101206735) (lf 15101206735)) (node (lf 2105585) (lf 130852219371546) (lf 2105585) (lf 2105585))) (node (node (lf 828750302635262088) (lf 3506559) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3825639465) (lf 135800692301860) (lf 3825639465) (lf 3825639465)) (node (lf 123709890978005) (lf 9445372553860781031436) (lf 123709890978005) (lf 123709890978005)) (node (lf 8523833403) (lf 129753378816036) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843072142) (lf 878307491996762156) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100905971885) (lf 9932529684) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504007331) (lf 122055186694156) (lf 15504007331) (lf 15504007331)) (node (lf 2105473) (lf 122060555403356) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000375941) (lf 3375401) (lf 10000375941) (lf 10000375941)) (node (lf 3959808045) (lf 1008923977362178134) (lf 3959808045) (lf 3959808045)) (node (lf 1486246157188972610) (lf 990906279244038224) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9298240007368015970476) (lf 8191237155624174780436) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1220629) (lf 3162463) (lf 1220629) (lf 1220629)) (node (lf 483379) (lf 9297969755648862617644) (lf 483379) (lf 483379)) (node (lf 121510330785989) (lf 7231862342004387381256) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023635) (lf 8191237162221244547104) (lf 2023635) (lf 2023635))) (node (node (lf 2214813717) (lf 1008889888743620632) (lf 2214813717) (lf 2214813717)) (node (lf 12416524441) (lf 891787497708085256) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664186958) (lf 7674539165976971395084) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889492541) (lf 122058407919676) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15100813471) (lf 1144021519279570988) (lf 15100813471) (lf 15100813471)) (node (lf 8523341871) (lf 10335739930) (lf 8523341871) (lf 8523341871)) (node (lf 16443547813) (lf 84671925010446) (lf 16443547813) (lf 16443547813)) (lf 70926889394241))) (node (node (node (lf 13355786375) (lf 3522869) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723173) (lf 1144037463741677664) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027432133) (lf 15972810803) (lf 14027432133) (lf 14027432133)) (node (lf 132507192058031) (lf 8707854076080038838292) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954862087049461892) (lf 3244397) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103915996881045) (lf 7084387492795500675124) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856248573974) (lf 8707745983091911983112) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7852564565) (lf 8707854082677108604960) (lf 7852564565) (lf 7852564565))) (node (node (lf 4093812749) (lf 878307491057238046) (lf 4093812749) (lf 4093812749)) (node (lf 1126004372998078618) (lf 806234502648332300) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371950412022486253726) (lf 9445453618654073847820) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224719069) (lf 120959433146436) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 55528894308389) (lf 963877534721294388) (lf 55528894308389) (lf 55528894308389)) (node (lf 11806492703664705601592) (lf 1112510064977739808) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870067985174806694) (lf 7674728318260832927758) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 141304224751841)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1135014320964337722) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 1071960072789655603) (lf 1630403) (lf 1630403)) (node (lf 909419) (lf 8781650056275731136526) (lf 909419) (lf 909419))) (node (node (lf 43433863667727) (lf 3547567) (lf 43433863667727) (lf 43433863667727)) (node (lf 11142328850567594819598) (lf 1144050657881211000) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027448519) (lf 6051171642093026263048) (lf 14027448519) (lf 14027448519)) (node (lf 16175194349) (lf 107762474844186) (lf 16175194349) (lf 16175194349))) (node (node (lf 10330428900450345598984) (lf 3187075) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515671) (lf 8855446079352376918102) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 9445723832432693313544) (lf 14698569883) (lf 14698569883)) (node (lf 2023639) (lf 8117459195324550135844) (lf 2023639) (lf 2023639))) (node (node (lf 122608365609119) (lf 954870334661230632) (lf 122608365609119) (lf 122608365609119)) (node (lf 8389107765) (lf 936847138313863182) (lf 8389107765) (lf 8389107765)) (node (lf 123709890896033) (lf 8781532961585907662860) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304358985951) (lf 8707863110767084290118) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 872488965) (lf 3326223) (lf 872488965) (lf 872488965)) (node (lf 11342766245) (lf 1144021520621748288) (lf 11342766245) (lf 11342766245)) (node (lf 963883583311200390) (lf 13289021510) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788191944845590572) (lf 7231862348601457147924) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1712269) (lf 3244369) (lf 1712269) (lf 1712269)) (node (lf 1974447) (lf 9371954879332323426328) (lf 1974447) (lf 1974447)) (node (lf 5839167571) (lf 7305604282303086018568) (lf 5839167571) (lf 5839167571)) (node (lf 1007715) (lf 7674584212968361459744) (lf 1007715) (lf 1007715))) (node (node (lf 3959644179) (lf 131950724382787) (lf 3959644179) (lf 3959644179)) (node (lf 4362543129) (lf 806222407751811080) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218701) (lf 7231790286609372577804) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980598971) (lf 8707854084876131860516) (lf 16980598971) (lf 16980598971))) (node (node (lf 4362346527) (lf 1008900883859898412) (lf 4362346527) (lf 4362346527)) (node (lf 1135012671898730668) (lf 990890334245060628) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 13134604257418382426148) (lf 8191345237617185357836) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70927023841345) (lf 129757271130206) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13221666949) (lf 3522857) (lf 13221666949) (lf 13221666949)) (node (lf 1342130966160048162) (lf 1117010368419266646) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925325) (lf 1112518864292118608) (lf 1925325) (lf 1925325)) (node (lf 69826572574827) (lf 8117459186528457113620) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46732801155093) (lf 3342687) (lf 46732801155093) (lf 46732801155093)) (node (lf 1532083) (lf 8855301941074556616748) (lf 1532083) (lf 1532083)) (node (lf 121510330671253) (lf 8117306057544056471560) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859795) (lf 7674737335355692335136) (lf 1859795) (lf 1859795))) (node (node (lf 1812111373) (lf 1080971123154092056) (lf 1812111373) (lf 1812111373)) (node (lf 1531963) (lf 9127223304) (lf 1531963) (lf 1531963)) (node (lf 140202833862871) (lf 8707556834106585333772) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792889672658419772) (lf 8707854098070271393852) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 123708011454617) (lf 878307492130979886) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575583) (lf 738678303241830432) (lf 12953575583) (lf 12953575583)) (node (lf 130307497435301) (lf 87970459942926) (lf 130307497435301) (lf 130307497435301)) (lf 70926084087873))) (node (node (node (lf 13355901063) (lf 3473719) (lf 13355901063) (lf 13355901063)) (node (lf 11611185293) (lf 1135032463510175844) (lf 11611185293) (lf 11611185293)) (node (lf 14832738501) (lf 17181335680) (lf 14832738501) (lf 14832738501)) (node (lf 9372026984762366017710) (lf 7231844337501482516506) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2080579607) (lf 3285391) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424759972) (lf 8855301945472603127860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 8117459179931387346952) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114405) (lf 9445732852826087604256) (lf 16712114405) (lf 16712114405))) (node (node (lf 10478164998020239933460) (lf 1008913529518686238) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 4362575931) (lf 882782500765073420) (lf 4362575931) (lf 4362575931)) (node (lf 53332690051105) (lf 7674584201973245181964) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224522429) (lf 140750642741316) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88255274414894044026257412) (lf 1080971125033140276) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575613) (lf 882803944261713956) (lf 12953575613) (lf 12953575613)) (node (lf 16712081639) (lf 8781532962685419290638) (lf 16712081639) (lf 16712081639)) (lf 141303956250817)))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 1138823) (lf 1138823)) (node (lf 15503532199) (lf 1008911878976176192) (lf 15503532199) (lf 15503532199)) (node (lf 6778691653) (lf 13154803780) (lf 6778691653) (lf 6778691653)) (node (lf 16040943843) (lf 7305604288900155785236) (lf 16040943843) (lf 16040943843))) (node (node (lf 9961593105864873598982) (lf 3260741) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16040452239) (lf 7084324427007554584600) (lf 16040452239) (lf 16040452239)) (node (lf 16040714439) (lf 7674485120582419595272) (lf 16040714439) (lf 16040714439)) (node (lf 17248952559) (lf 8781532969282489057306) (lf 17248952559) (lf 17248952559))) (node (node (lf 88520954912905) (lf 3416479) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466519) (lf 9372026976508780085344) (lf 1466519) (lf 1466519)) (node (lf 68725987057755) (lf 5903597691702104670220) (lf 68725987057755) (lf 68725987057755)) (node (lf 1693423836756623416) (lf 9445624768634053771300) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 122606218076303) (lf 1116999921246863400) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187757) (lf 806229005626982420) (lf 106115557187757) (lf 106115557187757)) (node (lf 1013431976714698912) (lf 8191246158425383026700) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304358756543) (lf 129756331606096) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4630618117) (lf 3490073) (lf 4630618117) (lf 4630618117)) (node (lf 11342749833) (lf 1026937276360065108) (lf 11342749833) (lf 11342749833)) (node (lf 5436399685) (lf 1062958375723958342) (lf 5436399685) (lf 5436399685)) (node (lf 139104396091621) (lf 7231970434992514236436) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 936836692953890952) (lf 3473749) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 1581229) (lf 9371954882630858309662) (lf 1581229) (lf 1581229)) (node (lf 14698602707) (lf 7305631303900850290696) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 8781388857392947822624) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738707987) (lf 878300893584719896) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120639513) (lf 806229004821676040) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520908) (lf 8191020978444014092300) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16846250171) (lf 8117450201319434911804) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362346521) (lf 1080958477897957420) (lf 4362346521) (lf 4362346521)) (node (lf 4362592315) (lf 738675004706947098) (lf 4362592315) (lf 4362592315)) (node (lf 15369789605) (lf 9445795892225754628108) (lf 15369789605) (lf 15369789605)) (node (lf 70927023743073) (lf 140753461313646) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1006706695) (lf 3309867) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 1080987065200279648) (lf 1417261) (lf 1417261)) (node (lf 1925327) (lf 14764703795) (lf 1925327) (lf 1925327)) (node (lf 69826572574767) (lf 8707800032884510294036) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136283283) (lf 3514795) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661720085) (lf 9150593961442522431532) (lf 33538661720085) (lf 33538661720085)) (node (lf 990909030104334484) (lf 7305757404690416893960) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007157) (lf 8191291205416773091360) (lf 2007157) (lf 2007157))) (node (node (lf 6241345549) (lf 1135014318682636312) (lf 6241345549) (lf 6241345549)) (node (lf 105016045559963) (lf 990890333439754248) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612375) (lf 7231844329804901122060) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792886373586534460) (lf 8707755023276515573828) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 303139) (lf 1026927929101942830) (lf 303139) (lf 303139)) (node (lf 17114325179) (lf 891800691847618592) (lf 17114325179) (lf 17114325179)) (node (lf 13208400242012121219110) (lf 7231862345302922264590) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 141304359002337))) (node (node (node (lf 9740061028098481635332) (lf 3391803) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15906218125) (lf 1135033563021803622) (lf 15906218125) (lf 15906218125)) (node (lf 14832738445) (lf 1071977665580089436) (lf 14832738445) (lf 14832738445)) (node (lf 9372022478413690945710) (lf 8707583863400931000346) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671562903) (lf 3482023) (lf 10671562903) (lf 10671562903)) (node (lf 516153) (lf 9298023806540972556346) (lf 516153) (lf 516153)) (node (lf 9076798001593970114710) (lf 9445624753240890982408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549845) (lf 103365099356196) (lf 16980549845) (lf 16980549845))) (node (node (lf 52229017165851) (lf 1116979578335592478) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860085) (lf 9395658764) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010313297) (lf 9445471633052583362572) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104127525053) (lf 8781650085962545086532) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 99517413531813) (lf 864793392365174842) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559201) (lf 936838887815667748) (lf 12953559201) (lf 12953559201)) (node (lf 16175112361) (lf 114358739402766) (lf 16175112361) (lf 16175112361)) (lf 9482770506747171700928))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 286725) (lf 286725)) (node (lf 125906229436549) (lf 1008913531397734458) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595545760) (lf 1071946878650048548) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131956832239784) (lf 122055320911886) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1171595) (lf 3350935) (lf 1171595) (lf 1171595)) (node (lf 1062952877763625100) (lf 1135039055815114819) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465167) (lf 7305541231908302716936) (lf 5436465167) (lf 5436465167)) (node (lf 70926084186193) (lf 8117306067439661121562) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14429708439) (lf 3375481) (lf 14429708439) (lf 14429708439)) (node (lf 516135) (lf 9371954901322555981888) (lf 516135) (lf 516135)) (node (lf 14967087323) (lf 120955406614536) (lf 14967087323) (lf 14967087323)) (node (lf 991351) (lf 107763145932836) (lf 991351) (lf 991351))) (node (node (lf 52228882915343) (lf 1144021518340046878) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362575925) (lf 1112510063635562508) (lf 4362575925) (lf 4362575925)) (node (lf 123710025212113) (lf 8781496932788888633356) (lf 123710025212113) (lf 123710025212113)) (node (lf 9335178535360133824700) (lf 120959567364166) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335435) (lf 3293453) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 1080969473014235200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026937276495052932) (lf 1071964471440556100) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68727060930661) (lf 6051252713483388846100) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1171593) (lf 3162443) (lf 1171593) (lf 1171593)) (node (lf 12953444525) (lf 7084360455804573614104) (lf 12953444525) (lf 12953444525)) (node (lf 1712209) (lf 7305577260705321746440) (lf 1712209) (lf 1712209)) (node (lf 17248952557) (lf 120956614574106) (lf 17248952557) (lf 17248952557))) (node (node (lf 828750302635278484) (lf 3408255) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2023575) (lf 9372063014101892137072) (lf 2023575) (lf 2023575)) (node (lf 8389402717) (lf 8117206980551277395980) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 8781587017975575740452) (lf 2056315) (lf 2056315))) (node (node (lf 8191075032088930599054) (lf 878304193461829676) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557138605) (lf 891794094777851924) (lf 106115557138605) (lf 106115557138605)) (node (lf 6913040483) (lf 8191291194421656813580) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099733975230) (lf 8781641085360360095824) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 10000343173) (lf 10000343173)) (node (lf 1515689) (lf 1135023667417153620) (lf 1515689) (lf 1515689)) (node (lf 876623) (lf 13960110160) (lf 876623) (lf 876623)) (node (lf 9298240007368016167116) (lf 7674728321559367811092) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161191059) (lf 3539287) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475363537064) (lf 6862999537914772619308) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 12544308438262509879364) (lf 8781370829800298774536) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007219) (lf 7674728328156437577760) (lf 2007219) (lf 2007219))) (node (node (lf 981886983952621706) (lf 878307490654584856) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12953526441) (lf 846775145363636232) (lf 12953526441) (lf 12953526441)) (node (lf 53332690001951) (lf 6936669403027247153164) (lf 53332690001951) (lf 53332690001951)) (node (lf 68727732019293) (lf 8117459208518689669180) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 106113677910169) (lf 1135014320024813612) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341791) (lf 936833390257528858) (lf 4228341791) (lf 4228341791)) (node (lf 15906676933) (lf 8117234003248553295886) (lf 15906676933) (lf 15906676933)) (lf 70926889590849))) (node (node (node (lf 79187223900077411688054791) (lf 3424565) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 7315365933) (lf 1135030260728823904) (lf 7315365933) (lf 7315365933)) (node (lf 1794187) (lf 16577708126) (lf 1794187) (lf 1794187)) (node (lf 110621361578709332567638062) (lf 130851816718356) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 954846693886673028) (lf 3539303) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916265447573) (lf 9372062976718496792620) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 7674728314962298044424) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 130852622024736) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093911053) (lf 878300893987373086) (lf 4093911053) (lf 4093911053)) (node (lf 1126004373065261234) (lf 806229005090111500) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918371161194654) (lf 8191075021639542636556) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139105067180221) (lf 8191291225207982391364) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1351717) (lf 878304193998700596) (lf 1351717) (lf 1351717)) (node (lf 70922862567457) (lf 16577200160) (lf 70922862567457) (lf 70922862567457)) (node (lf 16040911015) (lf 103363622961166) (lf 16040911015) (lf 16040911015)) (lf 141304358904033)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 8412526037914533249156) (lf 1116994971498381370) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 680003) (lf 16577429564) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 8191345238716696985614) (lf 1925227) (lf 1925227))) (node (node (lf 918828891447050372) (lf 3473729) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228243471) (lf 1135043454868357240) (lf 4228243471) (lf 4228243471)) (node (lf 7449862223) (lf 8190984947447971807240) (lf 7449862223) (lf 7449862223)) (node (lf 16175194349) (lf 8117414153830718210074) (lf 16175194349) (lf 16175194349))) (node (node (lf 10330320810210796666888) (lf 3473785) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1515699) (lf 9298276011418640646208) (lf 1515699) (lf 1515699)) (node (lf 14967070931) (lf 140746616209416) (lf 14967070931) (lf 14967070931)) (node (lf 2040055) (lf 8781532974780047196196) (lf 2040055) (lf 2040055))) (node (node (lf 105014166282395) (lf 837761898996252712) (lf 105014166282395) (lf 105014166282395)) (node (lf 8389140541) (lf 1153057303689166860) (lf 8389140541) (lf 8389140541)) (node (lf 123710025113761) (lf 8117450174931155845132) (lf 123710025113761) (lf 123710025113761)) (node (lf 115457138711704186634747966) (lf 140750776959046) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (node (lf 1333096278779019272) (lf 1135012668542779456) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 6912794631) (lf 936857586157355078) (lf 6912794631) (lf 6912794631)) (node (lf 13429788193594314408036) (lf 87970862596116) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14026907785) (lf 3342667) (lf 14026907785) (lf 14026907785)) (node (lf 16174669993) (lf 8855301930079440338968) (lf 16174669993) (lf 16174669993)) (node (lf 15101206733) (lf 8191020976244990836744) (lf 15101206733) (lf 15101206733)) (node (lf 1974481) (lf 140747824168986) (lf 1974481) (lf 1974481))) (node (node (lf 2080595987) (lf 3309953) (lf 2080595987) (lf 2080595987)) (node (lf 3825639449) (lf 2023475) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218715) (lf 5682263784414951669772) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114833147) (lf 130852890460196) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140077751713934) (lf 954857688331354156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864795044787683500) (lf 12013699092) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 8634112179769926238370) (lf 129751768203276) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841401) (lf 129757136912476) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11074117765) (lf 3408169) (lf 11074117765) (lf 11074117765)) (node (lf 7181033517) (lf 1026938375871692886) (lf 7181033517) (lf 7181033517)) (node (lf 1695949) (lf 999913478498795600) (lf 1695949) (lf 1695949)) (node (lf 9298226494919463764140) (lf 8707745989688981749780) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 29138736029715) (lf 3211615) (lf 29138736029715) (lf 29138736029715)) (node (lf 417827) (lf 7084387488397454164012) (lf 417827) (lf 417827)) (node (lf 121510330785941) (lf 7305649318299359805448) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056419) (lf 8707745996286051516448) (lf 2056419) (lf 2056419))) (node (node (lf 2214813709) (lf 1008913529116033048) (lf 2214813709) (lf 2214813709)) (node (lf 16711622825) (lf 1112497968739041288) (lf 16711622825) (lf 16711622825)) (node (lf 105784551419033653416149022) (lf 84671790792716) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889361469) (lf 129754989428796) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 123708011454623) (lf 878300895061114926) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341855) (lf 16577151002) (lf 8523341855) (lf 8523341855)) (node (lf 15369543845) (lf 6051252710184853962766) (lf 15369543845) (lf 15369543845)) (lf 70926621089889))) (node (node (node (lf 10134610055) (lf 3359031) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 1035953271707844708) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832771277) (lf 15973376110) (lf 14832771277) (lf 14832771277)) (node (lf 140203907735727) (lf 8781641052375011262484) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954862087250813060) (lf 3260781) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702859460773) (lf 8855274923874838855732) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976631495) (lf 8781532959386884407304) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564533) (lf 8781641058972081029152) (lf 7852564533) (lf 7852564533))) (node (node (lf 6241296397) (lf 954870333990141982) (lf 6241296397) (lf 6241296397)) (node (lf 1548349) (lf 1112492471449255948) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 6936714439023520940044) (lf 1843297) (lf 1843297)) (node (lf 141304224719037) (lf 122058944790596) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 55528894341157) (lf 1008913530995081268) (lf 55528894341157) (lf 55528894341157)) (node (lf 96718788228421268288241696) (lf 1071944679626792992) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175128805) (lf 107761669537806) (lf 16175128805) (lf 16175128805)) (lf 141304224751809)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 3154452519) (lf 1144021520219095098) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 1112497972765573188) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 5903651739295679725588) (lf 16040960235) (lf 16040960235))) (node (node (lf 1216014782356905990) (lf 3178821) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 16040452263) (lf 1144052853146370172) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 6936615357632695353352) (lf 14966989007) (lf 14966989007)) (node (lf 17248952559) (lf 8117450182627737239578) (lf 17248952559) (lf 17248952559))) (node (node (lf 10330428900450345582600) (lf 3219847) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 2023609) (lf 8855473106447699329120) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 8781650052977196253192) (lf 16846119067) (lf 16846119067)) (node (lf 1693423836756623476) (lf 8191246171619522560036) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 87421577519247) (lf 1008913530189774888) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389107757) (lf 9529876494) (lf 8389107757) (lf 8389107757)) (node (lf 141302345474209) (lf 7674737324360576057356) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358985919) (lf 8781650087062056714310) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 2483101701) (lf 3375385) (lf 2483101701) (lf 2483101701)) (node (lf 11342766217) (lf 963886881576763476) (lf 11342766217) (lf 11342766217)) (node (lf 1035941177349128326) (lf 16577511494) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104396091627) (lf 7305649324896429572116) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1319049) (lf 3293521) (lf 1319049) (lf 1319049)) (node (lf 12953428137) (lf 9372026936926361485336) (lf 12953428137) (lf 12953428137)) (node (lf 14430150867) (lf 7674539163777948139528) (lf 14430150867) (lf 14430150867)) (node (lf 1007699) (lf 90170691190816) (lf 1007699) (lf 1007699))) (node (node (lf 6107389979) (lf 711652313336627224) (lf 6107389979) (lf 6107389979)) (node (lf 8120705081) (lf 666607515064238088) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976811344076) (lf 7674512144379207122956) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114816747) (lf 8781641061171104284708) (lf 17114816747) (lf 17114816747))) (node (node (lf 6509830175) (lf 1008913530458210348) (lf 6509830175) (lf 6509830175)) (node (lf 1135011022429913260) (lf 1071955127537877012) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 13134604253569890156580) (lf 8707854071681992327180) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 70927023808625) (lf 130856782774366) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 13221798021) (lf 3162411) (lf 13221798021) (lf 13221798021)) (node (lf 1342130966965370924) (lf 1135024766928781398) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1679499) (lf 1071971072536854608) (lf 1679499) (lf 1679499)) (node (lf 62129856929839) (lf 114359142055956) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5704687637) (lf 3375457) (lf 5704687637) (lf 5704687637)) (node (lf 1466531) (lf 9298023798844391161900) (lf 1466531) (lf 1466531)) (node (lf 134705007206549) (lf 8191093033839028895752) (lf 134705007206549) (lf 134705007206549)) (node (lf 1859763) (lf 108862389141536) (lf 1859763) (lf 1859763))) (node (node (lf 4093861909) (lf 1116976279800709144) (lf 4093861909) (lf 4093861909)) (node (lf 4094124059) (lf 12013600776) (lf 4094124059) (lf 4094124059)) (node (lf 123710025162911) (lf 8781343810401557757964) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852675792889672658288700) (lf 8781641074365243818044) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15101075617) (lf 954870335063883822) (lf 15101075617) (lf 15101075617)) (node (lf 17114341567) (lf 846764694902824992) (lf 17114341567) (lf 17114341567)) (node (lf 134705543946405) (lf 8117288046444081840142) (lf 134705543946405) (lf 134705543946405)) (lf 116061638510497148659695712))) (node (node (node (lf 13356032135) (lf 3506487) (lf 13356032135) (lf 13356032135)) (node (lf 15906218149) (lf 1144039662764933220) (lf 15906218149) (lf 15906218149)) (node (lf 15906480325) (lf 999920069864292403) (lf 15906480325) (lf 15906480325)) (node (lf 8855513644349823500462) (lf 7674566195271317061658) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5838675991) (lf 3309935) (lf 5838675991) (lf 5838675991)) (node (lf 9002857885867424759956) (lf 9298023803242437673012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951382) (lf 8191246156226359771144) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114389) (lf 8781713116566119088160) (lf 16712114389) (lf 16712114389))) (node (node (lf 10478164998020239933452) (lf 1026927928028200990) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 68723839311931) (lf 1112496869495832588) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329681) (lf 90169349013516) (lf 70925010329681) (lf 70925010329681)) (node (lf 139104664527069) (lf 8191345268403510935620) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99517413499043) (lf 1116999922052169780) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575585) (lf 1112496871106445348) (lf 12953575585) (lf 12953575585)) (node (lf 16175128745) (lf 9445615749340171108366) (lf 16175128745) (lf 16175128745)) (lf 141303956119745)))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 1008911876090257472) (lf 11745419427) (lf 11745419427)) (node (lf 11953940565910645915652) (lf 16577495108) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846282987) (lf 7674539170375017906196) (lf 16846282987) (lf 16846282987))) (node (node (lf 11745353871) (lf 3293509) (lf 11745353871) (lf 11745353871)) (node (lf 131403384938639) (lf 8264916047727113371672) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893165199) (lf 78074452492296) (lf 13893165199) (lf 13893165199)) (node (lf 16175194321) (lf 108861986488346) (lf 16175194321) (lf 16175194321))) (node (node (lf 101715631349909) (lf 3441021) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564839) (lf 9298276029010826690656) (lf 1564839) (lf 1564839)) (node (lf 68725718605909) (lf 6936615359831718608908) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249018101) (lf 114360215797796) (lf 17249018101) (lf 17249018101))) (node (node (lf 122608365592731) (lf 1135014319756378152) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472891) (lf 806232304161914900) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214564941984) (lf 8707754992490189996044) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 140204578824415) (lf 130855843250256) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 2483200005) (lf 2483200005)) (node (lf 1384613) (lf 1035944475614822484) (lf 1384613) (lf 1384613)) (node (lf 4765294601) (lf 1071965574978715718) (lf 4765294601) (lf 4765294601)) (node (lf 139104396091565) (lf 7305757411287486660628) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1204243) (lf 3490133) (lf 1204243) (lf 1204243)) (node (lf 1974445) (lf 9372026940224896368670) (lf 1974445) (lf 1974445)) (node (lf 14430134419) (lf 87970057289736) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 7231970441589584003104) (lf 2023669) (lf 2023669))) (node (node (lf 102815008776339) (lf 837753102903230488) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526453) (lf 720650710592782344) (lf 12953526453) (lf 12953526453)) (node (lf 1135028616763703500) (lf 8707529812508821061644) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 16846119099) (lf 8707746011679214305340) (lf 16846119099) (lf 16846119099))) (node (node (lf 6510092321) (lf 1080971124496269356) (lf 6510092321) (lf 6510092321)) (node (lf 4362592303) (lf 846761396367941658) (lf 4362592303) (lf 4362592303)) (node (lf 130307497681093) (lf 7231790287708884205582) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023743041) (lf 8707863122861712195676) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4764803079) (lf 3326251) (lf 4764803079) (lf 4764803079)) (node (lf 4094009381) (lf 1080987063388209219) (lf 4094009381) (lf 4094009381)) (node (lf 1695883) (lf 14765416540) (lf 1695883) (lf 1695883)) (node (lf 69826438324271) (lf 8781587009179482718228) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 99516071190661) (lf 3539297) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337380) (lf 9298167914032467279916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364884) (lf 103363220307976) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389599349) (lf 9445669802431304302624) (lf 8389599349) (lf 8389599349))) (node (node (lf 6241624091) (lf 1143997877564981272) (lf 6241624091) (lf 6241624091)) (node (lf 138001528627387) (lf 999897532694511624) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202699612319) (lf 7305631306099873546252) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224768237) (lf 8781541999571487998020) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11208532131) (lf 1035935128356700206) (lf 11208532131) (lf 11208532131)) (node (lf 12819226783) (lf 936836688792412192) (lf 12819226783) (lf 12819226783)) (node (lf 13208400238163494748198) (lf 7674584203072756809742) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 141304359002305))) (node (node (node (lf 10268778631) (lf 3440955) (lf 10268778631) (lf 10268778631)) (node (lf 103915460010125) (lf 1144040762276560998) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480269) (lf 1153042459476590643) (lf 15906480269) (lf 15906480269)) (node (lf 1974385) (lf 7231862351899992031258) (lf 1974385) (lf 1974385))) (node (node (lf 14429659287) (lf 3424627) (lf 14429659287) (lf 14429659287)) (node (lf 466967) (lf 8855446063959214129210) (lf 466967) (lf 466967)) (node (lf 1794139) (lf 114358336749576) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 8707709969688055742500) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022421519) (lf 1116999920575774750) (lf 18144022421519) (lf 18144022421519)) (node (lf 4094124077) (lf 12013633548) (lf 4094124077) (lf 4094124077)) (node (lf 53332555735073) (lf 7231970430594467725324) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513900345131228) (lf 8781713136357328388164) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125905692598437) (lf 878307492936286266) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248559293) (lf 936847139790258212) (lf 17248559293) (lf 17248559293)) (node (lf 16711983273) (lf 8117504219226196017166) (lf 16711983273) (lf 16711983273)) (lf 9482770506747171569856))))) (node (node (node (node (node (lf 548869) (lf 3195139) (lf 548869) (lf 548869)) (node (lf 6641602578041397330052) (lf 1026927929907249210) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1597507) (lf 882808893070671932) (lf 1597507) (lf 1597507)) (node (lf 136354878750888) (lf 129751902421006) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 1269899) (lf 3375425) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 1135039060579942512) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 7674476113383164837896) (lf 6375989319) (lf 6375989319)) (node (lf 13577380161132323242064) (lf 7231970438291049119770) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1253401) (lf 3408249) (lf 1253401) (lf 1253401)) (node (lf 516119) (lf 9150666030031676768320) (lf 516119) (lf 516119)) (node (lf 14832853203) (lf 122054918258696) (lf 14832853203) (lf 14832853203)) (node (lf 1040503) (lf 8117450188125295378468) (lf 1040503) (lf 1040503))) (node (node (lf 52228882882575) (lf 878296496611885096) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723839311925) (lf 999897532962947084) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345490653) (lf 7305793435686459179020) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872510601273245884) (lf 122059079008326) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1597579) (lf 3326221) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 1080971125838446656) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 1112519962998456388) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129722662957) (lf 6936696429023057936404) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1319055) (lf 3195211) (lf 1319055) (lf 1319055)) (node (lf 1433773) (lf 8264952076524132401176) (lf 1433773) (lf 1433773)) (node (lf 7584096337) (lf 7674512142180183867400) (lf 7584096337) (lf 7584096337)) (node (lf 16175177937) (lf 122056126218266) (lf 16175177937) (lf 16175177937))) (node (node (lf 828746454143238280) (lf 3441023) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361316282518) (lf 9372081028500401651824) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8389369941) (lf 8707502790911056789516) (lf 8389369941) (lf 8389369941)) (node (lf 8523849851) (lf 120957285662756) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843104918) (lf 864785695783780396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472885) (lf 891811142442729492) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504023779) (lf 8781587004781436207116) (lf 15504023779) (lf 15504023779)) (node (lf 9445881518900173848766) (lf 9445723872015111913552) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 11074084997) (lf 11074084997)) (node (lf 1384585) (lf 1144030866671910996) (lf 1384585) (lf 1384585)) (node (lf 876611) (lf 16577593424) (lf 876611) (lf 876611)) (node (lf 9298240007368016167084) (lf 107762072190996) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10403111059) (lf 3195229) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 7084360466799689891884) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879316) (lf 9445453616455050592264) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056439) (lf 107762877497376) (lf 2056439) (lf 2056439))) (node (node (lf 981886983751221386) (lf 954870333587488792) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953526425) (lf 882803942382665736) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701855) (lf 7231817308207136849932) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889558109) (lf 114361826410556) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 123705863954585) (lf 1144008872681259052) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341883) (lf 10335182874) (lf 8523341883) (lf 8523341883)) (node (lf 15906676901) (lf 8781316789903305113614) (lf 15906676901) (lf 15906676901)) (lf 70926889525345))) (node (node (node (lf 10134560903) (lf 3473717) (lf 10134560903) (lf 10134560903)) (node (lf 7315234829) (lf 1135030264486920288) (lf 7315234829) (lf 7315234829)) (node (lf 1925259) (lf 15839158380) (lf 1925259) (lf 1925259)) (node (lf 110621361578709332299202606) (lf 140747421515796) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 954862087250813074) (lf 3178861) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101716973625493) (lf 8855446057362144362542) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 107761266884616) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566549) (lf 140748226822176) (lf 8389566549) (lf 8389566549))) (node (node (lf 6241394701) (lf 837756401438113822) (lf 6241394701) (lf 6241394701)) (node (lf 9224227824150620029082) (lf 806232303625043980) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161129118) (lf 8707583855704349605900) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139105067049149) (lf 8707800059272789360708) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 29140078370853) (lf 878307492533633076) (lf 29140078370853) (lf 29140078370853)) (node (lf 70922862534689) (lf 990879885126164512) (lf 70922862534689) (lf 70922862534689)) (node (lf 15503777959) (lf 8781496933888400261134) (lf 15503777959) (lf 15503777959)) (lf 141304358772929)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 1116999922454822970) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 811075) (lf 990895278289027123) (lf 811075) (lf 811075)) (node (lf 7449976939) (lf 8707854072781503954958) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3506497) (lf 1171471) (lf 1171471)) (node (lf 7449468943) (lf 1135043458626453624) (lf 7449468943) (lf 7449468943)) (node (lf 6375989263) (lf 8781280757807751200776) (lf 6375989263) (lf 6375989263)) (node (lf 141303419363565) (lf 7305793443383040573466) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330428900450345598996) (lf 3506553) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564857) (lf 9372062987713613070400) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 8191345235418162102280) (lf 16846151899) (lf 16846151899)) (node (lf 2089207) (lf 9445615761434799013924) (lf 2089207) (lf 2089207))) (node (node (lf 122606352326811) (lf 878304193193394216) (lf 122606352326811) (lf 122606352326811)) (node (lf 4094074925) (lf 1112496869630050318) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490593) (lf 8191237151226128269324) (lf 141302345490593) (lf 141302345490593)) (node (lf 115457138711704186634616894) (lf 8707854103567829532742) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 7158066364012550996100) (lf 3260687) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333096278779002888) (lf 1135014321366990912) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 98531217821735768159698950) (lf 1112503470458011718) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429734148749317144620) (lf 8117288049742616723476) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1319053) (lf 3178833) (lf 1319053) (lf 1319053)) (node (lf 1581231) (lf 8265096191712208519192) (lf 1581231) (lf 1581231)) (node (lf 16175079633) (lf 8781316786604770230280) (lf 16175079633) (lf 16175079633)) (node (lf 17248952529) (lf 8707854079378573721626) (lf 17248952529) (lf 17248952529))) (node (node (lf 3959676955) (lf 94567328669740) (lf 3959676955) (lf 3959676955)) (node (lf 8120639541) (lf 135804450734131) (lf 8120639541) (lf 8120639541)) (node (lf 123709890928845) (lf 5903624713299868942348) (lf 123709890928845) (lf 123709890928845)) (node (lf 16980599019) (lf 140748495257636) (lf 16980599019) (lf 16980599019))) (node (node (lf 1318945) (lf 954870334929666092) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697964) (lf 16577101844) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1876069) (lf 130851279847436) (lf 1876069) (lf 1876069)) (node (lf 70927023841393) (lf 130856648556636) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13221601413) (lf 3424553) (lf 13221601413) (lf 13221601413)) (node (lf 7181033507) (lf 1035945575126450262) (lf 7181033507) (lf 7181033507)) (node (lf 1679555) (lf 999913474472263760) (lf 1679555) (lf 1679555)) (node (lf 9298240007367613317292) (lf 8781532965983954173972) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3556974613) (lf 3277151) (lf 3556974613) (lf 3556974613)) (node (lf 417811) (lf 8855274919476792344620) (lf 417811) (lf 417811)) (node (lf 117112149942421) (lf 7674584199774221926408) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056403) (lf 8781532972581023940640) (lf 2056403) (lf 2056403))) (node (node (lf 4093911067) (lf 1026927927625547800) (lf 4093911067) (lf 4093911067)) (node (lf 16711622809) (lf 936847137911209992) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664121374) (lf 8117261023746805940236) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 68727329366109) (lf 130854501072956) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12953329817) (lf 837765197531136046) (lf 12953329817) (lf 12953329817)) (node (lf 12953575611) (lf 990876586591281178) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079493) (lf 6936696425724523053070) (lf 134706081079493) (lf 134706081079493)) (lf 70926621089857))) (node (node (node (lf 11208351879) (lf 3408183) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 1080989267981631588) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906513101) (lf 15972884590) (lf 15906513101) (lf 15906513101)) (node (lf 140203773452463) (lf 6051252716781923729434) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 3309933) (lf 1237015) (lf 1237015)) (node (lf 134702859460757) (lf 9297996781644673400884) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 7674737322161552801800) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852433461) (lf 9445723845626832846880) (lf 7852433461) (lf 7852433461))) (node (node (lf 6241624085) (lf 963877533244899358) (lf 6241624085) (lf 6241624085)) (node (lf 35738222026805) (lf 882782497342382092) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051153) (lf 7231862344203410636812) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224653533) (lf 129755526299716) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88253503491431971867082756) (lf 1026927929504596020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806492703664705601568) (lf 1071944680231256096) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16711999717) (lf 8191237152325639897102) (lf 16711999717) (lf 16711999717)) (lf 141304224555201)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 6912548903) (lf 954870336271843392) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 936856486645727300) (lf 1859779) (lf 1859779)) (node (lf 15906726115) (lf 6936669407425293664276) (lf 15906726115) (lf 15906726115))) (node (node (lf 1216014783430647814) (lf 3195205) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12819226767) (lf 1144052856904466556) (lf 12819226767) (lf 12819226767)) (node (lf 16040730831) (lf 7231763262812585050120) (lf 16040730831) (lf 16040730831)) (node (lf 16175194321) (lf 8191237158922709663770) (lf 16175194321) (lf 16175194321))) (node (node (lf 88520954929301) (lf 3375485) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564851) (lf 9150666047623862812768) (lf 1564851) (lf 1564851)) (node (lf 9224371956933029675162) (lf 9445732839631948070920) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710259515448) (lf 8707755005684329529380) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 122606218076311) (lf 1026927928699289640) (lf 122606218076311) (lf 122606218076311)) (node (lf 95509714830349899919687724) (lf 12013649934) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 141302345375905) (lf 108861046964236) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358887647) (lf 120960238452816) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1409392645) (lf 3408153) (lf 1409392645) (lf 1409392645)) (node (lf 1384615) (lf 1008922874092453972) (lf 1384615) (lf 1384615)) (node (lf 1035945575395639430) (lf 990900775847247923) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127639781) (lf 7674584206371291693076) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1712265) (lf 3342673) (lf 1712265) (lf 1712265)) (node (lf 1417385) (lf 8855301933377975222302) (lf 1417385) (lf 1417385)) (node (lf 14698586323) (lf 84671522357256) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 8117306070738196004896) (lf 811091) (lf 811091))) (node (node (lf 32437673615379) (lf 774702708119928856) (lf 32437673615379) (lf 32437673615379)) (node (lf 3825541145) (lf 806225706286743560) (lf 3825541145) (lf 3825541145)) (node (lf 1008927827197329612) (lf 81373255860236) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 17114816731) (lf 7305793462074738245692) (lf 17114816731) (lf 17114816731))) (node (node (lf 35736342749209) (lf 1026927928967725100) (lf 35736342749209) (lf 35736342749209)) (node (lf 1135012671898681516) (lf 720660606197432346) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15906676963) (lf 8781641047976964751372) (lf 15906676963) (lf 15906676963)) (node (lf 70927023808609) (lf 130857722298476) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 7231862348606289805445) (lf 3195179) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1342130966965354530) (lf 1144031966183538774) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1695939) (lf 1071971068510322768) (lf 1695939) (lf 1695939)) (node (lf 69826572574823) (lf 8117504222524730900500) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516071190675) (lf 3440993) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466515) (lf 9371810775139363586092) (lf 1466515) (lf 1466515)) (node (lf 134704470204565) (lf 8707601867903835865096) (lf 134704470204565) (lf 134704470204565)) (node (lf 1728691) (lf 114359947362336) (lf 1728691) (lf 1728691))) (node (node (lf 6241345557) (lf 1116999920173121560) (lf 6241345557) (lf 6241345557)) (node (lf 4228341787) (lf 16577003528) (lf 4228341787) (lf 4228341787)) (node (lf 123710025097375) (lf 6051252709085342334988) (lf 123710025097375) (lf 123710025097375)) (node (lf 114852675792889672121417788) (lf 108864805060676) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1008911880453079192) (lf 1008901983371526190) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325103) (lf 846775146974248992) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 8707583856803861233678) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 116061638510497148122693696))) (node (node (node (lf 1122313) (lf 3522871) (lf 1122313) (lf 1122313)) (node (lf 12684992653) (lf 1080990367493259366) (lf 12684992653) (lf 12684992653)) (node (lf 13758931085) (lf 1112518865097424988) (lf 13758931085) (lf 13758931085)) (node (lf 9372026984762365821102) (lf 87971265249306) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5838725143) (lf 3441009) (lf 5838725143) (lf 5838725143)) (node (lf 9002839869819446395028) (lf 9371810779537410097204) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108003719927611542) (lf 8707754990291166740488) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114357) (lf 7231970443788607258660) (lf 16712114357) (lf 16712114357))) (node (node (lf 1302559) (lf 1035935127282958366) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 891811141905858572) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332689952801) (lf 8117306059743079727116) (lf 53332689952801) (lf 53332689952801)) (node (lf 139104664527037) (lf 8707854102468317904964) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125905692565667) (lf 1135014320561684532) (lf 125905692565667) (lf 125905692565667)) (node (lf 17248559295) (lf 891802890870874148) (lf 17248559295) (lf 17248559295)) (node (lf 16711999657) (lf 108861181181966) (lf 16711999657) (lf 16711999657)) (lf 141303419248833)))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 1008913531800387648) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276964839618) (lf 1112510067393658948) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1126030764565946594) (lf 84672327663636) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 13892837519) (lf 3342661) (lf 13892837519) (lf 13892837519)) (node (lf 131404458745999) (lf 8855211858086892765208) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040845519) (lf 8190993954647226564616) (lf 16040845519) (lf 16040845519)) (node (lf 17248952557) (lf 114359544709146) (lf 17248952557) (lf 17248952557))) (node (node (lf 101715094446217) (lf 3539325) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564823) (lf 9372063005305799114848) (lf 1564823) (lf 1564823)) (node (lf 8389369947) (lf 7231763265011608305676) (lf 8389369947) (lf 8389369947)) (node (lf 16712114361) (lf 8117504231320823922724) (lf 16712114361) (lf 16712114361))) (node (node (lf 122606218043535) (lf 1144021519011135528) (lf 122606218043535) (lf 122606218043535)) (node (lf 103916399665325) (lf 846775146168942612) (lf 103916399665325) (lf 103916399665325)) (node (lf 9445746397716005126304) (lf 8781541968785162420236) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 140203773386943) (lf 140751448047696) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4630683653) (lf 3277089) (lf 4630683653) (lf 4630683653)) (node (lf 101716168319113) (lf 1080980471888609364) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436399625) (lf 1112519963132674118) (lf 5436399625) (lf 5436399625)) (node (lf 139104127590605) (lf 103364025614356) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1812111379) (lf 3359063) (lf 1812111379) (lf 1812111379)) (node (lf 1581225) (lf 8265006128515753967656) (lf 1581225) (lf 1581225)) (node (lf 8043744303020015894674) (lf 8117288043145546956808) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056437) (lf 103364830920736) (lf 2056437) (lf 2056437))) (node (node (lf 120409073901723) (lf 878304192119652376) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622761) (lf 806232303356608520) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266232471756) (lf 8781316788803793485836) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 9372081034554964132026) (lf 8781532987974186729532) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53330676293657) (lf 1116987274916986924) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592287) (lf 882803943590625306) (lf 4362592287) (lf 4362592287)) (node (lf 130307497681061) (lf 7305577264003856629774) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023611969) (lf 8781650099156684619868) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1543626759) (lf 3440943) (lf 1543626759) (lf 1543626759)) (node (lf 3020201997) (lf 1080987068958376032) (lf 3020201997) (lf 3020201997)) (node (lf 1794243) (lf 14764925020) (lf 1794243) (lf 1794243)) (node (lf 69826438291503) (lf 120956211920916) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108257235077) (lf 3457381) (lf 117108257235077) (lf 117108257235077)) (node (lf 93091568025198314593337364) (lf 9371954890327439704108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 8117414143935113560072) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121131109) (lf 120957017227296) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214764557) (lf 1144021517937393688) (lf 2214764557) (lf 2214764557)) (node (lf 138001394393243) (lf 1062947927477813256) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 7674566187574735667212) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768221) (lf 9445624786226239815748) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 15235063971) (lf 1080971124630487086) (lf 15235063971) (lf 15235063971)) (node (lf 17114325167) (lf 936847139521822752) (lf 17114325167) (lf 17114325167)) (node (lf 16040911075) (lf 90169483231246) (lf 16040911075) (lf 16040911075)) (lf 141304358969585))) (node (node (node (lf 11342651529) (lf 3506491) (lf 11342651529) (lf 11342651529)) (node (lf 130304812884133) (lf 1117024658312331376) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465223) (lf 1071986465699643500) (lf 5436465223) (lf 5436465223)) (node (lf 70926084202605) (lf 7305649328194964455450) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10671546515) (lf 3473779) (lf 10671546515) (lf 10671546515)) (node (lf 516147) (lf 8855446067257749012544) (lf 516147) (lf 516147)) (node (lf 6376104027) (lf 8117504215927661133832) (lf 6376104027) (lf 6376104027)) (node (lf 16443547861) (lf 8781496945983028166692) (lf 16443547861) (lf 16443547861))) (node (node (lf 52229017165847) (lf 1134993976845107230) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570860077) (lf 9396215820) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010313249) (lf 7305757406889440149516) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445872513900345131196) (lf 114362497499206) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125906229469349) (lf 954870335869190202) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197728417) (lf 12013830180) (lf 141300197728417) (lf 141300197728417)) (node (lf 16712081577) (lf 8191291195521168441358) (lf 16712081577) (lf 16712081577)) (lf 9482770506746634698944))))) (node (node (node (node (node (lf 286727) (lf 3227907) (lf 286727) (lf 286727)) (node (lf 8412526040113757855906) (lf 1080966174479351866) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 565315) (lf 12616958003) (lf 565315) (lf 565315)) (node (lf 136355549855912) (lf 130851414065166) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 1155085) (lf 3408193) (lf 1155085) (lf 1155085)) (node (lf 3154436111) (lf 1144046256076603504) (lf 3154436111) (lf 3154436111)) (node (lf 7449731143) (lf 76974940848136) (lf 7449731143) (lf 7449731143)) (node (lf 1657395039200723024) (lf 7305757414586021543962) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 18143619751945) (lf 3424633) (lf 18143619751945) (lf 18143619751945)) (node (lf 319511) (lf 9298239982621621616704) (lf 319511) (lf 319511)) (node (lf 16846135515) (lf 129751499767816) (lf 16846135515) (lf 16846135515)) (node (lf 974951) (lf 8191237164420267802660) (lf 974951) (lf 974951))) (node (node (lf 52231030431759) (lf 878297596123529256) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362575917) (lf 1112511163147206668) (lf 4362575917) (lf 4362575917)) (node (lf 123710025212065) (lf 7674728317161321299980) (lf 123710025212065) (lf 123710025212065)) (node (lf 2089087) (lf 129755660517446) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 1333096278779019300) (lf 1116998270033264704) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1630279) (lf 1153029268759904324) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 7231844334202947633172) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1712271) (lf 3244363) (lf 1712271) (lf 1712271)) (node (lf 16174669997) (lf 8264979098121896673304) (lf 16174669997) (lf 16174669997)) (node (lf 1513271053890756686) (lf 81372987424776) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 17248952529) (lf 129752707727386) (lf 17248952529) (lf 17248952529))) (node (node (lf 828750302635278472) (lf 3473791) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543157) (lf 9372081032898448162936) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861204) (lf 8781289767206029213708) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615675) (lf 122056797306916) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140627843104910) (lf 864785690951942188) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472877) (lf 891794098066341908) (lf 139101174472877) (lf 139101174472877)) (node (lf 15369789603) (lf 120955675049996) (lf 15369789603) (lf 15369789603)) (node (lf 9408965512754617893054) (lf 9445732879214366670928) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 13221568645) (lf 13221568645)) (node (lf 12416524425) (lf 1008923973604081750) (lf 12416524425) (lf 12416524425)) (node (lf 876635) (lf 990906273405468723) (lf 876635) (lf 876635)) (node (lf 8855504637150434525356) (lf 8117450179329202356244) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161240211) (lf 3277149) (lf 14161240211) (lf 14161240211)) (node (lf 434227) (lf 8855247897879028072492) (lf 434227) (lf 434227)) (node (lf 12544308434414017740820) (lf 6936714436824497684488) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023651) (lf 8117450185926272122912) (lf 2023651) (lf 2023651))) (node (node (lf 8043618172539877081226) (lf 963877532842246168) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 1112496869227397128) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418591) (lf 7305604284502109274124) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889492573) (lf 120958896275516) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12953329823) (lf 1144008871808360492) (lf 12953329823) (lf 12953329823)) (node (lf 4228243487) (lf 12013748250) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 7231817309306648477710) (lf 16443547845) (lf 16443547845)) (lf 70926889525313))) (node (node (node (lf 11208302727) (lf 3506485) (lf 11208302727) (lf 11208302727)) (node (lf 33538124849165) (lf 1144037459983581280) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634058124478226382986) (lf 16577822828) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 140203907735783) (lf 8191345242015231868948) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822230218758660702340) (lf 3195245) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025317) (lf 9371954891426951331886) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419007622332438) (lf 8191237149027105013768) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566517) (lf 8191345248612301635616) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241624097) (lf 864777999202385950) (lf 6241624097) (lf 6241624097)) (node (lf 1126003273486450842) (lf 1112477078286237708) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918370892693662) (lf 8781370831999322030092) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224719085) (lf 8781587035567761784900) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 55528357437477) (lf 954870335466537012) (lf 55528357437477) (lf 55528357437477)) (node (lf 11806208975238779568160) (lf 990890335050367008) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 131407143526599) (lf 7305793436785970806798) (lf 131407143526599) (lf 131407143526599)) (lf 141304224751857)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855876) (lf 1135009370007896122) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1614019) (lf 1112510066856788028) (lf 1614019) (lf 1614019)) (node (lf 893035) (lf 8781641049076476379150) (lf 893035) (lf 893035))) (node (node (lf 25840603750407) (lf 3522881) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026049777679) (lf 1144050654123114616) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731087) (lf 5903597689503081414664) (lf 7449731087) (lf 7449731087)) (node (lf 132507192107217) (lf 7674728324857902694426) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330428896601853558792) (lf 3539321) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515687) (lf 9372081002112122585152) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 8781641045777941495816) (lf 14967070875) (lf 14967070875)) (node (lf 2023655) (lf 108862657576996) (lf 2023655) (lf 2023655))) (node (node (lf 122606352326807) (lf 878307491728326696) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570810925) (lf 891811142040076302) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345474257) (lf 8707745985290935238668) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358985967) (lf 8781641079862801956934) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1089541) (lf 3293455) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 1144019867797536832) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575865442498) (lf 13288128563) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314407980) (lf 8191075026037589147668) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14027071629) (lf 3211601) (lf 14027071629) (lf 14027071629)) (node (lf 16174817455) (lf 8855446045267516456984) (lf 16174817455) (lf 16174817455)) (node (lf 1080987069898670284) (lf 7231817306008113594376) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1007733) (lf 7231862355198526914592) (lf 1007733) (lf 1007733))) (node (node (lf 6107160603) (lf 105562444947520) (lf 6107160603) (lf 6107160603)) (node (lf 4362543145) (lf 806221308240166920) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218709) (lf 6936642381429482881036) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599003) (lf 8191345250811324891172) (lf 16980599003) (lf 16980599003))) (node (node (lf 2214846489) (lf 963864887586111532) (lf 2214846489) (lf 2214846489)) (node (lf 1135012671898730676) (lf 990873288056397844) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 59930162274341) (lf 140746884644876) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023841377) (lf 140752253354076) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11074183301) (lf 3457321) (lf 11074183301) (lf 11074183301)) (node (lf 1342104577880981538) (lf 1080981571400237142) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1794253) (lf 1062963873282097232) (lf 1794253) (lf 1794253)) (node (lf 1957999) (lf 108861583835156) (lf 1957999) (lf 1957999))) (node (node (lf 5704458261) (lf 3318163) (lf 5704458261) (lf 5704458261)) (node (lf 1482931) (lf 9297996777246626889772) (lf 1482931) (lf 1482931)) (node (lf 134705007206597) (lf 90169080578056) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056371) (lf 9445615759235775758368) (lf 2056371) (lf 2056371))) (node (node (lf 6241394715) (lf 1035935126880305176) (lf 6241394715) (lf 6241394715)) (node (lf 9150449853405299277976) (lf 1112503466297262088) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424395685918) (lf 8191048000041778364428) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 68726792364093) (lf 140750105870396) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15100813465) (lf 878304193596047406) (lf 15100813465) (lf 15100813465)) (node (lf 12953575599) (lf 990890334647713818) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079461) (lf 7231844330904412749838) (lf 134706081079461) (lf 134706081079461)) (lf 70926620958785))) (node (node (node (lf 13355835527) (lf 3424567) (lf 13355835527) (lf 13355835527)) (node (lf 12684992677) (lf 1117018065000661092) (lf 12684992677) (lf 12684992677)) (node (lf 14027432077) (lf 16577839214) (lf 14027432077) (lf 14027432077)) (node (lf 9372026984762366017742) (lf 6936696432321592819738) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1677910035) (lf 3342701) (lf 1677910035) (lf 1677910035)) (node (lf 6936804533563976614036) (lf 7822284277342989189172) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 108860778528776) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980582645) (lf 8781650066171335786528) (lf 16980582645) (lf 16980582645))) (node (node (lf 6241624077) (lf 1008893187278503966) (lf 6241624077) (lf 6241624077)) (node (lf 35738222026797) (lf 882803942651101196) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329693) (lf 7305649320498383061004) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224653501) (lf 130855037943876) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88255274378863047984037892) (lf 1035935128759353396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806492703664705568800) (lf 846766893926080548) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15504023721) (lf 8707745986390446866446) (lf 15504023721) (lf 15504023721)) (lf 141303956250849)))) (node (node (node (node (lf 1597573) (lf 3424519) (lf 1597573) (lf 1597573)) (node (lf 6912598055) (lf 963877535526600768) (lf 6912598055) (lf 6912598055)) (node (lf 1613893) (lf 1112503470323793988) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 7231817312605183361044) (lf 16846266603) (lf 16846266603))) (node (node (lf 1216014783430770703) (lf 3227973) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16040583343) (lf 8855148807692109463576) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 7305550239107557474312) (lf 14966972615) (lf 14966972615)) (node (lf 1974511) (lf 8707745992987516633114) (lf 1974511) (lf 1974511))) (node (node (lf 84122774184073) (lf 3391869) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466535) (lf 9298240000213807661152) (lf 1466535) (lf 1466535)) (node (lf 1810525) (lf 5682236762817187397644) (lf 1810525) (lf 1810525)) (node (lf 1693419988264583224) (lf 8781541981979301953572) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 105014032031887) (lf 1080971124227833896) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187765) (lf 16577052686) (lf 106115557187765) (lf 106115557187765)) (node (lf 1153045214564942032) (lf 8117459182130410602508) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358887615) (lf 122059750096976) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2483134469) (lf 3424537) (lf 2483134469) (lf 2483134469)) (node (lf 12416524453) (lf 1008922877850550356) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489704943750) (lf 999907975236206643) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127639725) (lf 90169885884436) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1712289) (lf 3391829) (lf 1712289) (lf 1712289)) (node (lf 16174653609) (lf 8855446048566051340318) (lf 16174653609) (lf 16174653609)) (node (lf 14295916691) (lf 7231844327605877866504) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 8707601881097975398432) (lf 679987) (lf 679987))) (node (node (lf 50031738740763) (lf 878296495538143256) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120639529) (lf 693629112828510216) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232520916) (lf 8117234002149041668108) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17114816699) (lf 107764756545596) (lf 17114816699) (lf 17114816699))) (node (node (lf 53328528793625) (lf 1035935128222482476) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564735) (lf 806232304564568090) (lf 1564735) (lf 1564735)) (node (lf 15369789637) (lf 8707863078881247084556) (lf 15369789637) (lf 15369789637)) (node (lf 70927023808577) (lf 140753327095916) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1105927) (lf 3244331) (lf 1105927) (lf 1105927)) (node (lf 1342130966965370914) (lf 1026943873429831776) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1794255) (lf 1112519963803762768) (lf 1794255) (lf 1794255)) (node (lf 62129856897071) (lf 8191291198819703324692) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117108257235091) (lf 3490145) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 8855446056262632734764) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 7231970428395444469768) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056518695862450) (lf 8117504229121800667168) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4093861901) (lf 1134990678310223896) (lf 4093861901) (lf 4093861901)) (node (lf 94905178124558541550665754) (lf 990866690986631176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862815) (lf 6936696424625011425292) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852565098911132447113276) (lf 8117459212916736180292) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1335331) (lf 1008913530592428078) (lf 1335331) (lf 1335331)) (node (lf 12819325087) (lf 1112492472791433248) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 8781370833098833657870) (lf 1892455) (lf 1892455)) (lf 141304359002361))) (node (node (node (lf 2751668233) (lf 3359035) (lf 2751668233) (lf 2751668233)) (node (lf 15906349229) (lf 1117019164512288870) (lf 15906349229) (lf 15906349229)) (node (lf 15906611405) (lf 1071977664975962163) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762097385646) (lf 8117288053041151606810) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10268893331) (lf 3457393) (lf 10268893331) (lf 10268893331)) (node (lf 9002857884217955877012) (lf 8855446060660679245876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553853078) (lf 8781541966586139164680) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549861) (lf 7305757420083579682852) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022454287) (lf 1080971123556745246) (lf 18144022454287) (lf 18144022454287)) (node (lf 4094124085) (lf 936847138179645452) (lf 4094124085) (lf 4094124085)) (node (lf 70925010329633) (lf 8781388846397831544844) (lf 70925010329633) (lf 70925010329633)) (node (lf 139104664395965) (lf 8781641078763290329156) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125906229436579) (lf 1144021519816441908) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953559225) (lf 891811143516471332) (lf 12953559225) (lf 12953559225)) (node (lf 16712081637) (lf 8117459183229922230286) (lf 16712081637) (lf 16712081637)) (lf 9482770506747171700960)))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 1597575) (lf 1597575)) (node (lf 11745419399) (lf 1026927930309902400) (lf 11745419399) (lf 11745419399)) (node (lf 954875284410613892) (lf 1112511166905303108) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1941613) (lf 8117261028144852451348) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574514024582) (lf 3162439) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071961176664227982) (lf 9297933715856727310360) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966972559) (lf 8707502788712033533960) (lf 14966972559) (lf 14966972559)) (node (lf 16175177937) (lf 8117504225823265783834) (lf 16175177937) (lf 16175177937))) (node (node (lf 6789122479188201341064) (lf 3359103) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2023615) (lf 9372081019704308629600) (lf 2023615) (lf 2023615)) (node (lf 68725987057749) (lf 7674485122781442850828) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018041) (lf 8191291207615796346916) (lf 17249018041) (lf 17249018041))) (node (node (lf 122608365592719) (lf 878300894926897196) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100906021045) (lf 882803943187972116) (lf 139100906021045) (lf 139100906021045)) (node (lf 1153045214564843680) (lf 114358605185036) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9445881521099734106334) (lf 8191345275000580702288) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630814725) (lf 3326241) (lf 4630814725) (lf 4630814725)) (node (lf 12416524453) (lf 1117009268907638868) (lf 12416524453) (lf 12416524453)) (node (lf 5436383241) (lf 1153030364848504883) (lf 5436383241) (lf 5436383241)) (node (lf 139104127590573) (lf 8117414150532183326740) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10134659219) (lf 3424599) (lf 10134659219) (lf 10134659219)) (node (lf 1974441) (lf 8855446054063609479208) (lf 1974441) (lf 1974441)) (node (lf 1744981) (lf 8191075019440519381000) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 8117414157129253093408) (lf 2007267) (lf 2007267))) (node (node (lf 837756402512576650) (lf 864774700667502616) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12416622745) (lf 738665109102297096) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 5903651734897633214476) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 9445615774628938547260) (lf 2072701) (lf 2072701))) (node (node (lf 10625756967207516225560) (lf 1116999921515298860) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523358271) (lf 1112496870435356698) (lf 8523358271) (lf 8523358271)) (node (lf 125909316706469) (lf 7674512145478718750734) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926889590897) (lf 9445732885811436437596) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 2617368583) (lf 3375413) (lf 2617368583) (lf 2617368583)) (node (lf 7315234853) (lf 1117015862219309152) (lf 7315234853) (lf 7315234853)) (node (lf 1925315) (lf 16577691740) (lf 1925315) (lf 1925315)) (node (lf 110621361578709332567834702) (lf 122055723565076) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 117110136316053) (lf 3359079) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568007182266614972436) (lf 9150666019036560490540) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9003002017000365523092) (lf 8781496930589865377800) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131093) (lf 122056528871456) (lf 8121131093) (lf 8121131093))) (node (node (lf 4093911061) (lf 774706006654812190) (lf 4093911061) (lf 4093911061)) (node (lf 138001528610971) (lf 1152996279987888136) (lf 138001528610971) (lf 138001528610971)) (node (lf 9371954918371161194702) (lf 87970325725196) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224768189) (lf 114362363281476) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 15235080355) (lf 1116999921649516590) (lf 15235080355) (lf 15235080355)) (node (lf 17114325151) (lf 10737836064) (lf 17114325151) (lf 17114325151)) (node (lf 15504007367) (lf 8117306060842591354894) (lf 15504007367) (lf 15504007367)) (lf 141304358969569))) (node (node (node (lf 756688309476966532) (lf 3522875) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130303739076749) (lf 1117024662070427760) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 6936606350433440595976) (lf 6376005711) (lf 6376005711)) (node (lf 62129856946257) (lf 7674584209669826576410) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14429642899) (lf 3539315) (lf 14429642899) (lf 14429642899)) (node (lf 417831) (lf 9150593972437638709312) (lf 417831) (lf 417831)) (node (lf 6241869851) (lf 8707800026287440527368) (lf 6241869851) (lf 6241869851)) (node (lf 16443547829) (lf 7305793448880598712356) (lf 16443547829) (lf 16443547829))) (node (node (lf 34636831121423) (lf 1135014319085289502) (lf 34636831121423) (lf 34636831121423)) (node (lf 8389107771) (lf 16577036300) (lf 8389107771) (lf 8389107771)) (node (lf 70925010214945) (lf 103363488743436) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445872513900345000124) (lf 8117504250012521594950) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99517413499013) (lf 963877535123947578) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559289) (lf 990882084149420068) (lf 17248559289) (lf 17248559289)) (node (lf 136355549855972) (lf 8781587005880947834894) (lf 136355549855972) (lf 136355549855972)) (lf 9482770504547611443392))))))
set_option maxRecDepth 524288 in
private def p34824 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20f2462c913118913d638884f4a1e3140c2b250ed8a061e5487650ef8a0643b62c28564a1d7103c23a804d0b961082874c085018240aa871c03121c5439e060850f028143960188088a1c7110c86750e18e221c342b450df8e221c342af50dd88a2112c2f086970ce5436e0528edca1b31c7436b50d7808e01fa3b5c75f0ed61b5a86ac0690865434e34c8674a19f433c04450d185aa0b4c01650cf9fbe18ba866cfa90af63b7a865c5e10865432621c8f8aa18f0084009847b01154316123811d00fd42ae028847109a2107a476c8cf11d9414623a808aa077014c21145678692049a2b1c56708ae158a549c0ff09e52a2e38683d920a11e8e38687a295030e841b0c7310ef90bc6168839d05e60bc41b0804f03e603040164a2f941e1f0c5054a2ba0762a0451587ab145d2a063db87c31525289e5408a2715161f1c53e506783b2235a81cd0c514bf42ac833903914bd43160e490c392ce25f43e18978a183161c29c48ab9156112285fc895115d42f6412888311691c863858720a1772684096895e9033240440c508b81d2048a4b0c96112be09244b2491fa116247a85cc91311cd42de3d484e11ff31c2c7fc5055a0aa0b7285ac34d1ff103de01280230022006422d80fb01ed0d5e164812d06ad42ce1648356a1630c4418681a093030ee41df896510d22602857c8851243248448f50ad895a167a855d067144d42a639084e0912b244c44a50a7896613d2852c82511062272851c8c9122222b2447c88f11222472431c90910c521de4908876a1430ee41dd89cca137426c4e2509f82b2385a84ec085073e40a284dc9a50f6e26f284cc1fd0c8d218644383e6823f0c7408f480f901e218416e50978b6a1b5a841c0f50962139a83ed06905b9415e82b82dc951f29f454787b914bd41e637b86390ef54116366877e94b30f743394a23a08a296453e87cf1445411682290790f96286283cc7cd0f9e2962837c6f720dd138683c84e0950f41f43e587b5150d22f638186df1fba1c5c84588bca0f341e4841509582da353283fd07f0649421e3df89b890d30f648434813902621a216ec2c705b9424e386872b0f3d424648c88b6a11f0554738490d921a043a846c2cf074a0cec37d82f290d70c2438b886b211724844814a8195021f0c3df8a2295032a043e68a2aa0eb0cdc3819074909f23e44275089810a020c2ab81a2a10f0214168873706d142160698521025a387a841ca2f0f9e299a840c889120f24244834a4781e603c4523904112dd41fe01180190cce19ac111507d94b21ecc533507b82222436408890c85ef0b3c17b50798f6a1edc50c5077810a416e168905aa0eb08ac38b9073909e23e44855071859e0cec1795065a0ca1f2c3da87cf145e2694511872b0c761df2837c6390ef941b61d283a9134a1f3c4d8506b866e1c0c16386e103ca1c5c16d9069a0a62412833d06514c61f0c50c50658f821f3c51541a793621f044e041a383460c740d3506382aa34fa820c3df2081385670a81591c7d418637d877ea0bf1bec395877ea0bb204c4474837921220da82dc3cd06c14106042808302064102470c8f911c1415e82b810c906b246441a5059a06a20ca82bd05310694086184902107cd4156443905392322182828c7370f45205640a886b0611413e444884d9212213246fc92111bd3fce08683091fe620ca47bc8f911ed384e0b28e12a09b1b3c192504b8bc60c92824c6ff05e9411e44283e690b31cac42c877aa08b289c3e88a5ea08708142ea483982b2052c7164811902220e2820c55d03553f561688fd4a07f0b4438687370dad40f616782f085eb0b3c17a503b95162a3c3d88a269fab1cdc7ea50398f922a2a81bc2650c1e18ba81ac921117940ce39587a0a06332146408439190540be07d8124a05b076c111502b8a1205023c2c2d106c61b1419242ef859e0bba3c0c7850d7a1e02814c2d10e620d9a813c71101f612cc279502585a20d82811c3bb07de0c24810cff3110904a635e86cd09b5048609483110241407e5818b190f9a2c72590cb0516421ec4591501d89a214d280dc7e507a61e8a80cc12703220c9280bc3450386049a80ac3ff07ea0c9244bc901112d13a638484e89f9f01347e7501385220c2442e890910dd10ce208843289c32a3c52f87bd144d136626c86c109c1404635e86cd09ad403e07d812681ef03e407b856108c600b2806c0df09b9402e4888852a0130cec201500791e2231a42cc2770efd202e4058858a00b184c23348099012225a422c8cf1089400e28586d6a0033f841284855922621527ffc0951fc33f8442a4ffd8a1e119a46bc03711ae02227fdc69f0c8d3fe637787209fef146c31848099012207c044489f9222227a7fac60f0c593fce490886a9fe310ec7c54fef805600742f084329fdb02247f5c8531222206a7f4c06101293f6e1ef872b1fb53f9e22182509fcb02547f1c81b104f24444134fe1922620a27efc8ed119e208a46bc1ef1087207c4808842860b0bec18283ea911b223446c88d69fbb12c42724fdb8e1a155c3ec87a29fb3127433b4fd78e1e08641924fd587b20da27e9c3d90e6e0d927e8c4a1013d3f3e23a84209f9b0d140e681269f971c343368221844217a27e4c327058e07ac1c082da9f8f03ec2794fc5848608d41924fc3864e0db41f445d98b461762389c7030e25) (ReplayFast.packedGroup 6 0x5148e2c3d711b145a62e89168a387174486551c1867e049a8adc53b0b5a456a8dfc5c311e146f62f08602a37711ec13f804b011546e63099140a36f1db47fc51b58dea46428d9c145039214e40c588d8a36311cc2e19142a35f12340c18096a35b038438080e2a357164c29c51a99052469e40e8088a34b185c8d1c6150dad468607080e30e0240f28cfc73f0a4d467612e914d8c2207648a6519ba2261b5c30b8466a33321c44655197881e11cc233513788e644da854c61309321a2c8545185891a46128c9d1930dad46560ee91938bbe16aa8c8c3410e41463e0138208a26f174489140eba26e0bca072c0eb002603928c6c2590111462e28886d6a31311dc32191258ee61d8488991250dad461e1ea88d8a2d3184c1399168a30b060c04951838ece1b5a8c0c47722ff1db4321492b9046206c4058827125545f60038094a2f711cc2e89142a2f312e42ac84f2a1fb104423985c308ce10cc218841d0c86177c259872f21f945de02985d1084945d61ec87370f4d425e2e090969fcf3f9c80c5173891e0a3480c517188961164323516f9fd609428b6c4b309e545ae30991698d16191a8b3c6a10b8a191a8b2c6f90efd458e23986a10b86191a8b0c5af03b218c487a8250a2bf1e542af43658e760d928aec0fd020200b28adc73f0c6140068008098a2b3076412851578bc210ba7fec49d1ff94556034802ca2a7409c218480d8c1e076440688aa90b7094442d88aaa0cb07748325151a27a10828a7c5ed100145361468250885b138c216514b89fa22aa8a4c1db0059174e26686d68b7f16fc2e986d6a1f7130420d50f38bae1e1c32f50ed81820502865c47100a2134421250c5893242a62f08672a10701640494115822a046c19250658b7217742d5501980b20252806c49b00de027a7f2c0c101c53f7639b83d906c5091e03788a4846708cc1234fc380b23f92495c095000e094248cc4712285245e3d490a8922703e480c49118f524192484c7a90e41240630d90f291ff010c862479d893a1e7247ec709210520e60a8883891f71c0480645d98e0e17622edc7070bb5106e203841a89cb1c2427248f98e123f7238cc7030e311c5638187148e2f1c0c38b44e78e12139a3c6c7050f191e2e382878a885b102421642db858e0b6a16fc2c705bd23761dc8fc291b30b4487d48a58932432a448c49d21d921fe448887e90a3224442848839212229240bc909102d018e4848062901b220c406485b9106216a423c883108d20c6441883090e3244c438400d92260032460c8d9118122ee46c88ba9077236441d48cf91f22372450c8f91141232648c891690f3246443c48a9919e24aa440c8cf1101201e480880690df244443748039222200a453c91111911ae647f86b8914b23ec35c48a391fa1ae2224c8a9089121ce453844890e32294224486f91461122184c873061121b64388308902f21bc184480590da0c22031c81700c50036402800c901b20340064807900e0032401c8030019451e042808303453fa62448fe8a287011c21050b58e1642d2828c08120a12a4e25d8a92a0671c34819503b881e40ea80dc70d203540ae042902a828702140a1413f810a04fa0a2c0850289051e0428146886f104421b442f882210ba7e8c0831fa1027e041809e8f3f1c343cf436985a20da21b3c2d106cd1e9e38687a68f431c343d04141810a050225ec4130979022e040808a883f103c20f47a58e1a1e92179c2cf05e5088638782208bd31c3c2f44fc98dd63f2221ac411086910c620884308b5710542d5441d881e1072212c40f0849108e207842283c30b4c0f04fef89323fba7e3c7111f8d13c638884f089f31c4427c44f38e2213ca27bc71109ed3f3e207914293030ef44c048f1881e3f3a466c8f1119945162ef86d6a287014c23884cf0ba610928a0c49908cd444e2839112a27f112c22b853491e7233c479513d8b6e171c36b513b88e210862078420a2731e243315137809e0822033c06500ce0c9289ac49d0a06161c2b051338dee1df2107c23f0649081e1078015040d44c60c98324a227141436b4e73a20619ba123c247064935766ae8163222535766ae81571ce521d6184889110e944be897815b02ce39ca897ced7029a3a7a896c6090c0e16942f4512b8e362002894c40f08d2107a893ce6f1aae350c0a78d809cdf39bc0a581651d1539be75f81591cdd2076489881ca24b104c2335123881e014c2104f3f9e721d1c79f50e7810a439a7e9c2d11fa5231e50e8a310f6a28a244cc8c711e22262890c5030a69447e39a87a2a2131d3c3174853a212214a1b2c2d107ae0d9269fcd3f02c605340b38d4c9a7f447c0b7815b1a7d447e6b081571ced447636b9103082a119a88dc4b30dad446638f8324a22f012406080e8a22b00741045113829a352270dc14d02be386a473c8e7122622ba888c4bf0a754436238840f221a14ca887c4cf0992440a80bc0f9202d443626784c92209442e34a84aea213244444948bf921222fa1b1c2d106c5441e35384aea183140c860483f910620fa882d10308cd429e38890a6a207186c30c86d6916f0b941924835906a22da880c02908cd1e763ce8564a1ff1e5433a501d88e2407287ec6f90dad43ee3988362a1f3105436b50f789a2038a87ad00b11c942ae20790aa904b220c41250f38d261e3c33a483d91e2)) (q (ReplayFast.packedGroup 6 0xb20bdc05d02f6024a79dcd8f04c23cea9a3c0c121da144481591ad09ae038a88ac00f22294d1641788f30cc54d0e0f48f08a68323444188092a67f138c32f85d7085d4cf61748204a67708bc0ed82048b9f173c2de86d68ccb126c45988ad11e6229c2a6854902ea138c04f8437050a175c33253398ada4cde23f84a6a66b120423f8f78a4fb113c93e5333808e108a998c4810cfe129a880c0850a260d74880532f895e15448ab532d88d2448a995c61308ee4a2488f846684ff171423d827f22d54ca6473862ca64f11a420e532588ee1184319853aa6471cfc31548999132149a990c10309e54c7e2e28644897b031c25e531d8df2136a98dcfc5064a4c661fb82c285f71dbc322411381ea23e2085c11305f6042a8e9c07123a54c5e23a841ea62b03e42b053138166341a988c4af09224baa987c6ab0c114c3628184970abd4c2e0268424a61341cc38b5307816236aa982c4b109894c0690982de95df0d8c0a24aa39546033c57751419f324c047b64aef819a2bba554c41122812a8e55180d315514c0e037849b0861455e24c9156a60310fc68352ff868a100a97ec0fb09e94bee21884a9092e167a97cc2c10c1144068808144a5ef003c8f2411f868a047c20152f5804e082a979c18321054bc6238841ca5c714bc37c877aa48f155c1ef87a4a25711e40454acb89ea491c27940dd8e060ce4078881681af037406b802c958b0e1c1c6837b15d12b0e561837106ee2b12561cac307062b2a569c2d1059e4b8a567cf871eda10e47cc47698ed244aa564d2f115a62b241b68acea5e34bc4565837915894bc61b9838515854bbe9768f7d087e3d52976c43b087a3d7a975cf6d1f0e10ec68348bd81ea22f296dc0df25b54ba6268805101d14b9e01c8088a5cb120c04a52e387fa1dc41d752e18d1a4a5296fc5b522254b762f38436a5b71c0417a50238426408a96cc483012d48863709220a5af204c48e48f5920e23d296ac46108ae4b4e387870d0cdd4b460388432a59f013c07052cd80ce01fa965c81b01114b26306848110dd434e3ca90d2a58f05d4271854ea58b0ff40ea453d89fa11fc43845378a6e113c29e52c38f121532310c6230c4249b2960d0bd094d4afe08e92bd85c6038295dc823105e02240008092a573183c12a52b7801e006c28481452056022c29c83d70742236295ac7a50f3e0c34959c6bd0e41193636e87128c8b1914228864ca56310e421d8cfaa55f01dc83a501b8aa2406a956c1dd07a61e8415682c1057a19cc2d28208843700b4868821b0649413e82783ee8e5f1cb43978466a5570d3409352a98382026c0d452a787921e2a952c06911494a8e207847108cd4a8639587d90ef54a7e3708716a53b1b942928752a5371af4360855109e60c743d152998cce1e9294bc7c306661c5484083eaa52b184c32452938e561e8a948c00f08654a3e34f928d88da12ba945c1830a0248f404952898a061274233524f80a6493a943c037250b09ac04452838d2212843394fd98f2a3f6290ec2710115246e90e891aa5031e2458c527f897a4692909c84f10c91ade90990ec89cb1adc272527d88c2191a93dc5090a6949e62308534a4ef16148af52758092022a939c35124e314240a2526f815a3af28afc49d22bd488e42a881d0c1e0994438808909f6000c91181448267215440e860f04ca21c4044813300060952936c449200e149a935c18d21d949a63858600a3471934323872d2345499e2e190caa4cb201c40f52638b8645aa930c76d0b2614e42308642a4bf3a240a88e3ca4bb185c30a84cf09921b5a92dcfe322e549660ec800ca4af184c8b15255814a378a929c831116949460bb8092908f211c477506784ba419a927c5d1227507be0ec81eea49b18b47ef8088a49713fc43845a78822169c2d2802d086a10cc24b8a92a493161429c52278822489a923c49708654916413922ca487143c0d452418c2619d291fc53b0e5a187291ec831115548ee0cc90e6813b115c04e90eca4571bfc915523986c61ce423352378b5a23c291ac5a50dad48ce286850b240d48c601f85af083548be307886ea45b01842448092a457080481e52298c1e21c20fac5a5043a07d40f0522789324412912c60f04a1488e1a88254a38b05148e28140a4430cb438a521f851a3fa290ec84d0455486e29c85350df21cb436b52198e6e485e1ec87a0a42b06a4909c3d7028948461468fff2299483e4648750a41b12cc26d520b82521872800c28d200148262898511240f16ec2e686d6a40b45347f08fe8a407172c1055201843a16a40f051ff8086134486580e301d21bfc08e903ca3fb05d487644f7820613da8fdc48b10dd47e619f82f2a3ef106450f51f5899646928f9c09f033b06740cf8324a3e312ec27a51ef818205128f6c467028a1ce41b1487f83ee00b235cc87f0d7147ae035806d064945a62399168a263065c89851c98182472487651e9a34a119a8e4c145032e47228f3c24500fd16fe26685bea3cb007410551e3902a212411551e1a2063ff28efc6750bd619e28eec5690ac21e542d048c390ea230a8edcfe1012d46e620891b8a3b305d404951d7808a08e403f51d5822e0c928e9c0730649474624681810125473e04284770c261a2c24e8ffd082a46228e6c4770ee6134c29d51cb8c263ff60428ffca393236429d51c78a76) (ReplayFast.packedGroup 6 0x387407184d1276710fc74853ad81ee4eb415d83a9144d4eb69d693b1945621a41d853ad810a004401087790a5e3a9c07182651c3a24d406789aaa72f46d49d69396a75f07540d3c3a3074a069a9d6c08526f203dc16b80b3016e0fe465a8e9d03aa00c4241856b0b0e3a8c0b58e1d05d24e1c74090e503b2208c40e8845115e07b40f884a7044a16b433d8608a72f02145e580f7059e119423184530022116c0108e8902d205bc70e8ea3235a038c2658587218207542b2833b0e5646843be82b90582173c3234bc9a6f24eb40d687a9010a2f245e2817501ee0b5c20080b303aa32d42c9858d00623a8c752816b02de061470e8e8905d24e1c74090e503b2208c7f3884503da4e5c8118077127d4eb60428a6326ee39d49d3939ca75714ec9d4c5ad097e106a9d3c46308a61dc492453a58ee214e29d1c2611e9e1db41328f4aa7430c8414f539f8e521e329cec1811d492a3e1c486271e9527564d889d504922802543ca87151d4e6e15d9190a1331194229826504ba098415f8f4b21323be29ccc33d0dfe07f417a5397866a0cbc49f51918f5246d4511405f8f521f243e789c1137a1bec8c8405d80ba017c40b539587a2100a7f3c81b104e208c4058fe6a72702cc65a5391850e413e197904f044d4e3e1a082f2a7030d0437a903ca6ff14bc0715379810a020c6e4937902ae378a9bcc08326f2377401b81d926fe02146e480f705ae0044010815102b2370470080e309a212fc6f580891046207c422889703da48c49c08e0504ee24d29c0c22500220064041807700fe326a9bcc083010a37249c093791bc54e361d4853aa703020c04281571b91069e0d389bca6ff020c0428dc904c209746f18ddd26f30ba40a88dc0856f11942298081067a07e4141903d056e1bfc37d8642a6ef4ddc9bf8e74a6ef052c9bc536d84ba4e22531ca411d12052c75e4a4182ae058c73a496f872e41da0e0c1c10296054471541c19c3a057473a40f7a70203dc06f846308a60214040936d1a96357c4b781c1039e14d46d3815b1afe28d484e83a9217528d65208a630a4a28d24b7c25926da03dc9c080811abe02146a593771b3e037c19f846308a607040e681cf0a6a369c0ad8d7f05da0ba46b9825f1b564e2c6d787210af213844b78869025a28029c5c46508a64e16351876f0c914db69c2938126ee03dc06f8453010a004474e8e75023232d421f936ca70f09741308e8105d23a229c2d38101ee055c0ac938504ba4e249c38f4705d23c929c4cebd05d23aca9c3c46301ee037c22981cf0a694e160ac815727024ddc07b80df08c6114c9c38535270a0ba40e78ebca70f3e5476e81191a06114c008843f083e3da29c2d38101ee037c19f846308a614d429d86fb213a40f43b883a507521c844d0812d12be3f6c0e2909b1dc94e0e473862ea70306b49bb80f701be118c22980850102004400c845b083e4e0c6cf8d4b1b1205340a784391afe369c6ca82e90a6a14ec2188d730ef21dc485a83a5075236ac2cf8daf04be4e029c1c0f701be114c008841f035a4ddc19f8463010a006422d814b02c6059474e8e911d123a8c21c82e926ce14ec74d8e810ee242d41d283a9086209742cf8eab2703154484d5377867e4ddc07c937d03824dda9bec0b5024d4dde07b80df08c6114c040808326ee4df49c08d2102ee05340a78d7f1b4e0ba429d8d730ef20ea46d5825f12bd4e069be814b26ed4df605b937726fa03dc06f846308a602040418d5f02ae056475e8edd05d2160c29d8eb3205e0ea412e895ea6fb03dc06f846308a6020429a937d1abe4dfe0ac8edca6fb118c22985350102052c9bdc14f1b4d4dde05b80f701be118c22980850102352c73a93770a6a4de29bbc0850102352c05b8e7526ee058c7445377810a02046a580b71cea4ddc9bcc1651d454dde04280811a9603dc1748e8104ba02dc73a80831b92037c23184530b0614ec75283a90302257a9bac25d04c24dd41748de303063d229bacddd03063c9a9b9cf4705d24dc612e8f24a16f05440ac8e5c81ef42dc05b80f6a16f258407b502fa05e37440bc8e02a05f060c0bb8ede92c302d40904125810202146a580831a4236a4949818307be258207bc085010203dc69a8d4b024a054c6bf4125a6e2020404280f71a9634d4231845302aa369c09281cf0a71049604080f71a6a02146a581551b4e4dc419f908d0ee236bc231845b0382073c05990b7205e04942b0831d25254dc6040808501ee352c69a93698292357a07bc08501ee4da470e536f8ef219229b6c41f1d214da619f808502ba05ac0b48e751d463a240e79367810a118c22985390df61de41d487711d4e3aac390826526cb41b44de40f7a6ca0cfc0a88e530906052c0ac8e2b1cba4da440d882701ee024c02c936681ef060c72f858701ee02cc092536b812e0254003812d049d4da60a58e2b08ca114c9b4808904b209741328e3722ce39829b4c03126cf02cc6535365810a02040418dc11a4205446e4536382aa352a520c5210a4629029b0c41108264bf29afc7d71ff14d763cc81910ac94d069a0854aa6b720c446853598462179481653578eee1b5a9aac2e1047e0812979c48d25e54d36025934ca6a715ec253535188be19e29a7c197018247b29a6c27b0115203e40286eb101d4d2e0f0802c8ccb01bc459866511e6111c32f534988be))) (q (q (ReplayFast.packedGroup 6 0x367c6d4805909061a0c498928a86ab09348da8023010236bc09780911a6a02146a58a2707f24da2126c0230102024469a80851a96118c229824d029205546af91ab1b4d09360978081004602146a580911a6a1dc412642f9825e008c04080911a6a09640428d4b271636bc8da82f90292357c1fc93b085f30204011812f012234d40428d4b0ef209360aa8da6825f02440408023010a352c6bf81531a69024612c80810046119422980911afe096c1318d7322ce36aa048c023010202446af825905d235cc12f8dab0046020423280b3016e321c6cf843f22c63622048c021002203dc07184bf04b2020404280231a96020c690846508c6114c0a7814d1b4e35fc26882e91b1235cc01f825f1b561de432586490d4a14e42d6867b1b3e15ac241841b217e129a011c08500460704520809126da052c9c340918042004407b8085004607040718a6305d24ddc2688a4126f20b5c2328453012214bc09782f902964e2401b81d90112208c422880b03e245342d6824d1dc50be62328453010a3a44740803903b202244118845101607c48a685ad1d5209363458642825f008400880f7010a008c0e080e3097e298c174937709a22904097814b1d4e3a447408039250a4294918412f85ae4e247628ee1006e07642d7810b8112210c0f84091810a008c0e08a6305c64ddc23184530a724d9c3b883a9029646d49b28ee480470b3c2318453010a042c04887a90b2614e437d87710eda1d749d1802324be04ae0ab81691c39008e23184530a6a12fc29c873f08ca021422d84d10996008c0ab8bcb1d4e3a4436b80390112208c40f881d11da225c4579037246219ec74084af1d3a419425293311d51008e23284530046116c6058f4b1e6e1b5c30780390112208c40f881d11da225c45790370c6248c433d85ad1df212bc2d58f4520ca177c21c84a526623e22048c10b012203dc1678023002200848da812f02a2055c126812b04b20be407184cb06aa302c84c825d04ca3be47a582090ec2173a1aac77905d20c1612e82651e510be671e82650ef23982126c1ad08c6114c29c81c903a625f44b38979130204c636d9296825704bc0ab815102161cfc098824d02560be433d90368257042c097815102ae46d428b809126f203dc008802111de23b441292bb0112123401c812b1c7a43dc79b412b835a0ea41d2895f137a0724836812a85f3042c097815102ae04c4126860f213a1bec8da8517035a02449bc80f705f20ea41d2892d12be24d44de89a1137226940e4870306720b241aa87cd07d604ac444848d00ba4a2a17cc01100423d3c3be8e3d0e56038c2978a8682631bec097815702a246d4085809101ee0044010877902623d3c71e80e30a5e464419d81c7207a09cc4af424da36a03dc00880211e963edc73083a90eca038c4de92e320d904c63bc863b1e9e257c4de81c9038e24444d8412fa36a042c048937908c6114c042801908b6275475581c9038e14e48c884e10e7e19ec82083df0e561e8433384371d3601842448093105242e481b86911d4d042e0488085021646d409789d51d463aac0e481c702d605bc81c8e1d1d120ea49c39364825f042c8da809102ae056485b8f471f5e0ba49b893ad20720ea44af89bd039241b2085c09126f2042c097815702b242dc7a38fa905d212349b88f25006e02240ac881b104e024c02c80b31a0504be085809126f202147518ea502d605bc2468e1d1d124e1c1748e81006e022440d8827012601649c9410ba6f203dc231808500220064010858d02163a8c0b5816f1c3a3a24071938707fa0ba40ea8e81031e00dc044882310164534754915f0966229427a410b88b61634231935d0a7e1ea40d6937901ee0b3c0a8815702b242dc7a38c5f18b231741fe82e305d207549b88f25031e00dc0ec8325025604bc1ce824d127e24bc50c89f90b0204c446a883702160164129d26501110936108824d0b0228044a4835506620fb44448885102e2484523939f14cd093646a88db106e417418283ed05f20ee4086893a825f02144d889a507621604434836911a627143918921077e1e32095d09d075226c449a89a51342160419883b9111a0faa048d37901ee05d45e4815702b2060c9cb809102563ea47a3858d258904ae231845308b6164c0ea853907fa1f6c8778f4881234e5c9bc8bc9030605640ab815102ea03dc041809104b204ac0979373216d04be22d846321c20b3c2328453002200842c390c103aa15942b085350df60cec1d2908d0e5612cc8d092ad0dad04ae9ba8e5e812346d49cb93791792060c0ab815102ea03dc04890b71c7a39941298e5e81234de45e4824d272e060c097812b025a05640ab817526d63d1c1748f25006e076404488231036202c1278255088a02429d6c1d3034d4dae010801101ee038c8da84d11e6e3dc47b582538b0e4eba126c12f025604b420380390112208c40d880b104e02449b5844304a502460478091100609344375397979204ac096815702964de407b8085002200840e0937701c613449c48ec5006e09740ec84070112208c40d880b1006023c1274bc982ea03dc0428bc913aa07045318e75270e06bc0d88935074624fa4eac0851d564e5c75280b71d3a15cc9d6896f03a60ae415689d4a75b021405b8e9d016632d49cb91b51d5603dc008802103aa165c9d68e8902d2) (ReplayFast.packedGroup 6 0x5d487684fb049621ca4d8c05916a126be52c866e835701140d549ab8862010c2088085018214248158145005a040c1eb821d11fe0c924d2d1d3022a4af24d0c2450585262e2c385349303013c99e497d8af2129a4bcc25d180525be2e5903a92cf0b2c163803703e12596026905092bf163c257495b8a1214ea4abc359031604fa4a9c18d1293143c0a0493f8b8a082249dc5d7085a158249ac5e90c0524ce1a68720925f125c2334871a4623fdc438492d81aa00b2295c52b08cd22de31d88b6922f01648e8491188ce242620990f8920f125488548db88f223560608509238e43b2469c40f099214a488248d18b964cb2446c40909fa121443748858ce619c41ef861b10d3155c3d148618a1e49aa42cc4731087170c210483788e645da1b2c047083d04f609e8364902f0604246857109fa4d023f7c48d012519de1d091868ce319dc22c867085c70b8c83492208f1b11ec0454751818204fa31dc41100e645222e7c0fb024516363d28a8b07a60ec22c0c7270ea5138637582dc87d71b8c1f5445b9a7e449a222c70101be47e21f6c38f03d60b6a1f5c6290e4e0df43a843d5866e1c621aad05310c10d4e36d871485f3084c11342eb8dce0b72171c6e105b50ade19d82a78df640f20eac7eb068e3fe20ddc25f1ac906ae11c8208834f36e412f8d7882631c9c859412f87ba1e92092c7250f19046e1ea836881ef0f5433a40998dde2162010c02308c6114c0428081002200846d68ea9029605440ab81591dc6398c7a68fad01c24ba408d8f6f0072073c0e685390e7e1dc47fc87791f723ed45118265011219ec41188ed206d024644289210f15017e6ca84391b3d017612f8d728047024404080850046352c02e909d00be0e946bf83530572268202fc09900ba42740488081010a008c6a5805f06d605340ad83531b4e26844fc939b213a02444d082b71316008c04080831a4236bc3b68283054a078c4e690a12721017e84e8091010202140118d4b01ee35fc1d48935136226944d083310376017c09683b91b5e0fac4af8771111222146d3883712420554290810d135603b407989af208212cc4e284f30a7e4e7a04cc05d0122008c07b8081013204bc6bf81250752357c49a81b9134904be02e8081010a008c6a580f7002200840a9815b1a6a4dfc6d34125835a42740488081010a008c6a580f71afe0ea449a89a513420cc409683b912be3f6c0928daf07d61fa444489bd120e1c62092c7a9236a426a04cc05d010202140118d4b01ee004401083a5211a35fc071815b0a5e369a02ec081010a008c6a580831a42114c092805d0f5246d404c814d02b60d4c6af8da7218236a40c1903912de072c4b2409980ba1ea48da812f024a020404280231a96020c69080991abe05dc1608a2b2112430a04cc081004635fc0928091010a352c04c896f0746072c85d4099835a02040118d7f00ba1ea48da812f024a02146a580f7145621a41d882a702624284517812d21860264198833312a502663c3856b010202146a580831a422de45be801908b605d4923855720820f7c3338da9035610dc24685010a9a03b46ca88d100c220c404c8287204104c63d491b5145621a404080850046352c4fc812d2071017609781250ad6020404280231a96020c6908b7916fa03dc6d781d50fc61fbc0d38d7f05c606b42c9858d1b4e36a40aa84ff030601744ab893f12b6254c1df8130825f049404080850046352c0418d2101ee04bc6d781a71afe075417185930b1a369c6d4815503060bac0e4893285d7020404180231a4202146a5812f1b5e16346d481830b26369c27f856b16f22df402ec1c9091a06b44b3898106620fac444883700ba0434079934085c7020404280231a96020c69080f71abe053c0bb8da7274e451c4b381b9126507560408023010a352c6d781a71afe024407b896f0fe60e8c1fe89c1126a26f44d08d5f06721b6c393814f0e2a1d4c4648904834f05340ad8d5f0b26369a097c091010202140118d4b0f5246d4513896f025e0e8c6bf8353140e282c3df8a0e825f270484389bc824b024404080850046352c23184530a72369c0aa815b029e28d469a8d7f1abe1c0417182e9024a04bc6d791b5034e4642097c081004602146a5846308a614e46d3815b1afe053c6af8a350e02055469a82e305d204940418d2101ee1194008845b07fa1ff40ea880110d20ec40978285051a36b405b80b30ce6321c2f685e108424bba097c1750102008c0428d4b02aa34d40ad8d7f05d235cc0ec8091010634841268dad0f2a36a48d7882910aa489413b8daa824b008c0408d730122020c69080f7024a04bc6d783fd03aa05d434c8dad049b123c8ed914c825f24240d38a5e824b020404180231a420a346d683f90d3236bc8da8a5e8123020404280231a96118c22980911a6a04940aa83550a72369a092c12f0122423484e824d0046020417c8dab04be35cc17082eb1a6a09640428d4b16fe03dc167814902aa357c6d387711b5e0d5448b81d505620afc1ef81252066063c83f43558102008c0488d35010a352c0aa8da70292357c126867b05f236ac30780831a4215ac2c885871b3e36a40c185010906129c45788ad10e2209c0048092849b008c04082f91b56183c0488d35010a352c0418d21049a36bc1aa908d232205240aa8d5f1b4e02cc2c88587190e)) (q (ReplayFast.packedGroup 6 0x29404d82c306764e52129c06b058a058c16482cb007230445f7861104ba094a162c06b014a0a641628fd1003627e45d4816320562eea162c6131526177425082990cea4b4c0358083058a0f7c5d48477231219242e087610eda1b5c209932a80d72ed403585c50476191410383a5058501ae0528b3f059a0b241658039080e01ac59d8bd104ba0224411881b1016200c4d582551127016c5f5860b17b20f662f08a9280d72ed403583d908ee1de4420864508b211842d6809f00ae224a1ecc2c5175e2df40b2851324fa1444596909680d701ac5da80a7167e0f6423b87791082191423085ad0a7222741fd858505860ec42fd91750ff122764de80390a7214ec2b584bf0836227444b8825116202244bc8bb9090210fc253868116bd0f660358bb5014a029c1ec876f07f6191416185fb046a1fe43868bc087b32df40b2819918ee311c5ff8c7b18e616342ce825d0afe1e2456e406b976a0b14250861315264b4c33a85e310822f047e8801b00d64c6c5be83d9027d2f0616283df16fa064c98d4bb5814a0a1414c809b05522f042e2927d0c8a081c3bc82e9073e050c5d7883917692f065e28bc11786182c23082c905962ebc3bc86450b5a26f412b4bc585920b2c01c8bd117d6184412e8fed04ad2f0e5e086470c9216d42e087790ec60b140b28b7d175e2cb48c54bc1889e11dc5d7cbaf16f92ee65fc825d13552ebe0b2815d21da2eba5d4c16302ca30325bec16502962f325bcd01505852d5e23b877921812d46245913896933d140b18bda967f028c0478b92934b0ba410344438886269259bc491265d1b1e19790228b4f1b1c2d34b33891a4a2a595c25f22c11636849858c849b0a341264ac588f24ada561cac51585289e23b92608dc709cc51342e3865a0b8a1f6c6e307d90d4e3df83529653010c95f4a9385324a0a543c3db2551299e1399166807b00f487d4a5f808a4cea52cc3c5273d291e24c92dc946b0cb494f4a2f81f64aaa515c47924e9288e23c934c856f0e9415b4a0f8fd242d2505c04d262d280623a930a93ab0cfc96d49c181f6429a440c61920c920ae3888a9282171164324408f811e09dc440808f0d4227042d685c5105611dc3bc864908c2224c02c810b167d20ae415810b17fd27063508881011e20ac01c8407059a0b2c322877916ae01644038857141611b421f8c46937b00e442b8897137926ae16482cb12af184412a4881811e0b1413b86a10166220422c845108c2255c3bc8a270c8a16b4449805700c2042c5e88b2917ea052c5dc843313562752085c03905960b1c08548938072101c16682cb1006224c4ded1110835255e440861318d2123c230860b016620ac16482cb17ca0a340a58257179a202c417809723fa2752440c6a1011e09dc420882b00720b2c16388810b5a17145ff810b84ba042a440c82b011e09dc35082450c8e191423687750ede311c21c8c3500d2275430488ff0e41210623b936e81d703ac10343958c222862129c0891fd60952047cc07140220ac01c8407059a0b2c420808f11020964139808904a60e54411881b1016200c02c8b57166e11dc0428509233a46e46344881811e301c44084770d4200e44ab83950b8a09847f68a0a872b00e420382cd05960e5459f42538072101c16682cb16922fd402c826704a522064158039080e0b341658b57072b0164401881b04c20222047c8410d42280412289bd04b209cc4e0808f016a0e52439c28d030209321cacbc318522fe495289d518d20304247919d2056202c0ba92ba811f101c01c82cd0596022440d8803180e283c43985ad103a22bc45388231102202c50086030e1e023c9528a22811f120c23b82c505920b2c1638bc1049e09548a6808f088e182c6348643239e1cfc3b68c37072a30fc2b9854d0f76129a4dec9c1137a289e12286a1008a171410486450eda00744e2c9c500fd26f642089c1180e26f45074a23a33a31a2507c03917ea0984952808918d2208c308880b143126f623b86a1180e255e01c826710e602242d688231016282a439c03904ce21cc04448418072101c16682cb00c2200c40d918d180e10e401c8407059a0b2c030880710ae200c4208a0f08ee255c05a89bd0c16286616482cb04c209524dec6a100720b2c163864722ce16b421d89bd167d255e16482cb1432182c309895694331a8416582c70c8e459c2d689bd17f1283e60384390072101c16682cb00c2200c40d882b188e02d45ab826121c9282e16482cb0c8e45ac305895792ae31a2503c0f9035128060ab8c0693f3052c0ab8bd293ab2ea405989d4934309dc4d049d582ba2f7a4e6c5090a71271685a8608938320ac62c49678ef2256a439c823108a259a415c82b016a21cc0b58ba8937319642a649a589fa15b4329865b2672428c2a6487390e631024abc28d04ad21ce21c81591056010c20b82c5178a2cac617806902ca2f7c08c934703160624119807e90572d444398c690072101c16682cb00b2201c415917290e7255c05a887292af255c21d8b5092af05640b582c517522cac6178bc513720304007807302de05946038bdf12ae26924dec26703e126c6236916a90e7310421c8873136226e4034816517b126e64528c2e936302cc439cc41087e05640b58b33166e310401c8407059a0b2c4d888032596120c20382cd0596201c41580950126) (q (ReplayFast.packedGroup 6 0x4bbc6774ff59f2e10fc6824ff19fe2342a0f7c0b703dd3bc62f0915725a219bc4d784f30d9a1e8a474c7471de107be0f790d911d23e7261fc285125523a686c8ff5214e09940f780b304761a5c01c8c3f0bc23fbc452860f0c06181c00d800f0b5a46d4102826f1e8a1d2431888e9112e106c25f816901d2394a86cd0a703de10e421f90d9230f342c9528f8aa1b3099401c8ff5087e42ec044882311da1a0c85386970476436481b82850e92459c1fc917d84de0b0a7fac0b31fea33ec7fa826503de00e478d8f9d0b5e4394411860f03b223b4422880b0c6207c412a873f0e920b5c1a88f4522ef0fe41d74ff5887e10e4853826503de00e4044882311da3fd40598cee9feb4a946678d0b0b5e1a0c7fa50a7a14e3e6c85391770c1a099401c910b016632628bbd0a704ca44146fc50a7887e429c0598d08a14f10fc1328039214e42ea8b3c0b319b545860348434a2bf474c27784368c57183433e862aa2931c34338452789fa149a819c2e9206544fe1cf8144a273009c00a80e8a24f0b3c16883aaa23343946675033a066260288bc16f1f293bc633e8ef0934b09bc4d251118e161c343ff5105a4b6439287dc82722e5430e13290e497b309bc5ec50a7851a4362852c26525cd2d3e132808883df02cc0f78b4f016e33ea620c6a90932178485392d1214a3f125a7cb4f03de10e48618c4104ca00e4044882311da43ea317c60d0cfe18ba87dcccf1a1216bc7fbc60d0cfe18b2620c2650072022441188451fee08946208cce9fef1aa47fb4b4f816609940f780b7193643ec5a78b4d220a340430680391a02442e2479107851a24ae4958088a20b02dc11d8c3f214f1aa485350fb807210e487d8265007243641468d08a1f708ec35482651fef33bc5a98b5521b212642f088a5050a4b44303867100e63fda87ccdf921ef10e46fa50d989060224411881b1016209c8be9224a18707bc64d50bf91b23f743fe50bb8166326a85bd0a30dee1822850c5c90df6081a0f7c265016e00e420b80891046211421f8df9214242ec21f84171e3642dc2d7822503dd42ee11d90b78d524bbc6228c43214f12642f088a50c0e4b44039871f064a429614b87970ce1428601c80892142206a851c6090c0e16942ea50a1887e209c8b98f9aa13b01bc21847058e0a1c1c32f4c0d85d2303284dc46b0b1e441a84cc67f0c1a4932844c44b08ae127c89f853b0ee2167a843c3cd0736236283fc41503ba00b248fc719123e1e2a828c48120a120d60868835260941b619d8324a0d312fc9185065800e48923cec5870a061e72820c6d70b924102336c66b0cda1802828c60d0cc14106192820f21b218022d8c8cf0b6140ee2598fc701c140e637e84d6a067009c967502d87a61e9245bc04f116d311e3078263188d408e2608edca0433b743a78ebca01f20ac07480e3067e403a7fbc79722313fb62b68cbe9fd7140c9244fbf8f121f5277ec5e1086d3bc6306862e9dcb16142994ebf88f214ea73bc5530b3d39be46f89030e2d317608e8c5c8a9714048cc854a9cdb13fc9644b2b8c1e2caa716c7950b0a1ffa712c8552449384e062802c9a2b41cc38a4ced8c22198205fc043022e02fc071423d847a08bc1924cc586a2095a63dc4d30dad31de07c832498e715fc6d74c5d85ca4b3a62cc60f04be4562616c57521993046022823d182122de04190e9018203a40c98197116d2d2e5a58b4f087630b25a5c43f08722d2a5e6c49b179930fe20b8c3e988f1d243174c418b5e07ba61fd2ef256233b2423c8470c61236e88b84790a1228ac9c688da986f13fc9a992c91159083e118820e986b03140a34c2f88723652614c5e32059304617282048a9705e4280854a900b21e44024c0d81824b3a603c50902852276287889c98070ba40914bffa436119a5fcd32914310f6630983d8937b14244de4bf58a1247ba5f7c16302d238a241cc83917de05740b58e7697df20e47098e1e90ff080c43f4beb8026463a11bc23705ca081a5f2c0871a7e39ba5efc16302de3b5a5edcfd10036051a5ecc2e917a70fe41da4bd1889e11843244bcd8e1e1c440378436979311dc32293250c952f165e2816f02d638925e2cebf02d238b25e1c4b309ad2f0612e82611df92eee2b685791a292ee613b8bb58ef219125d7ccc30d0233125d4c56d0af23bc25c9c70f086d2df613b8840969311dc8cd4b3f9a121a0468548b188ee190c23085328217112c085485d8a0221ba180c4fd0c2247ea17fc6a1263d0bf611b88b0859b120423e8f8e85970b3c16883b285230b541688144849f03f407c92ce811f3ad40ac8e6c80d715d42bf8fbe80c7023c5c980a7014a01ac12c80390112101c16582cd1036200c411880b167e023c18082ff05fa0b2412789ab052221745a4843f0872018a5afc49f03320a9404f4b3f84ee01aa59dc6fd09b92cb6060804f05d203a2549c513231528662ba933693f322bc99c49bd81064d3c874406b811e2e4c350806a92f3005c015820491630b84103489d8182051a449c44b08b2192a1cac6ff20790b162cf853884a71c44081832481371c3c934406b967e0b341658039080e0294035809b17a62cec13080891046206c405880314320e54449409b80d6029412985c5047649f43228207175211dc3b68a6708b2026c1629115013d0b1614a88d913f2058c0a18bba8137) (ReplayFast.packedGroup 6 0x132c013876501c20ed480b82ad20192d7e6068b2d204e4c0a10dc06f093610cc2ef85e5213a13bc208808300a243445e680c103322d7c01693bf03c2172c10d4295833e0a5485593bc852b067c14a93bc916f20043fe871f0f320c9214ac295247622da517c3f70e411da680a85850ed21b5c3c8928a852b0a5445bc14b1d390a56018860d21d2064c24d861f213a0a54279867b0d52132c2cf853704ca1cfc8674295a1d2064c5fa82d1032e2f347e2806f0936028c84e843309e6179436084cb052a22dc8518a2f068203920cfc487033e3654940c15d1c9d067e051819f25bd430e0ae8ca69ccb167c94042b18cfe2864682419fa70e4b6c15890c31a6a00c40cf93230af639720cfc0312276067c99888af103a02241358e36833f01bc24d84330bbe179484e84eb09de020c28192a3014604845e6856b1cca2eac3549015033e1da487787330dad430e15893871a6a4edc99888af103a430a9dbc5751cbd4c8e9988fa7915e2aae40e8b4e85634e1c7d3815d01460484083867f02920ac40cc8d4a8563403415882ad152e06c45554fa7a5b64e1c0ae806f093619fc306909d0866175c7d39331115e22cc0b090b911e64144142900d020613cc25c84b31b4e11c429d932325e13e9e2ba8da89f4b15ec2ba8db0869f1bfc36b419fa02a1aa40cf855d1f8a0d3a2b8cfa50ae23e9a1a7c3250e3e18243fc834f0b96171c3b582f6a277172c89d53b587be403296dd2db01464b7e653815d27714b6e9c3843f1c8a05746c44cdd82c2362a173c2e70b92081a14ad131064a0a5404f44878146016c65d843d1daa016e050805b276a4b6c9d390ab090e028c9dc8cdd25be170c68352df80a210842398d0699bb028c132867f19ba207445793b699bb02240b2803719ba4f2c66852dba72e016c051915aa47f170496f51f38b8a185410481db1269456e21c8ce480b7028421e805aa113026c8d24fa182963a4a790c04f04de08ec17493ce80b74ed402d93971d1f11cc028884298a3115c29d405b88764ed432792db1d1e4e5c6cf8f2100b6313c628908902ca3e8202dc0310c22016c2438409169e208c40d88ed101621bc27d915b02ca13ec78e81d926f2200c1a880bb0272051474f515b89a2432c238915aa113020c26890cb08e216dc2e39089222648fc9514e8fa79a47cc74793cb1ec93a3e0188611090e10245a7881b10de4f2c7b0830109fe3d8c91d8e8ea79f03a40138980a79b361c9e5c23b0b96269296dcf4502c6367a8f9d0ab1ebd08de11d92da8437127c0278237041244545f581db043647ca9dac0a127694f2630b8368a78f10e49e2c43d19c944ee029913aa7871a8c9e153c1887a321a458c76d1161273623b89cca64716b499153b5a76a10f49e053c38eda19129e0d3871da93b962818ee4a77f0aa404f53bd82ca3e529c3d3871b3d4eee88984710b0a14cc3fe84c90f221b5a9dcc0a3190d4ede9a98d02a76b028c64380a3194e028c9d8c15d19754ebe2e1841ca75b09dc2e18bb4a74f028c67d53a38afe1a04253539f8a1e06640a0539b8146333a9cbd397084e028c86c5397814e3d7a315c7470c554e4e19b8226a5db4bb4671539191ca3fda9c6c44b083d4e2e12e8088a113134484453898afe129a9c3c15d1ca54dfe12f82651ad94de60ec8956a6eb28647b553738b3e2c629b8c26d04d63bd29b7c26104ba3bd29b6c2d903e14dae01b80351c614da64738ff68437020c14a821aa1eb43d47fb5367808a49aa9b2c25b1af94d762bd856d1ac54d5e0548d729d1705447454ead82ca3ab2047c165011d4d3e07c91a092231d843b98637122141163408fb69c3f1b048224e159c2a055c0b78e1ea047408c71549cd8ef227323b2c76526ad3c561328f149e430994790406b8af601aa9a3c57d1f3d4136362904ca6834b040444efb84ca3bea99ec43918614cee17483aa9ea3490c0a24efb84c23bea760cec102c605bc7744ec19d8205947a84e659c5615fc732421f8436087c19253378eda164c45852c384c24b0a997c2c31a230c3c688513f840e2fac93e913ea65b09847a24d11861a0a7a5ddcbbb1a1a15cc688532984ee19143ba91a29317140c4c5532588ee2fd487483d7263f2ee41b188d90c2e190a17dc27705f54c6e230853a9c231204708510b8c22442a98bc5e90c0144862c191209d5b052c756530b8182038273ccee902b239e2982c39f01d13c5612e8f14a5bb097475b52db8b8a2692965c1ad01713c8612e8f20a58b1d6c36b52c384ba331a77dc25d1df54afe3bc84770c954af61a8873f07614ade12e8f1ca55b1b2426b4ac18d4245c255fc48f0a02060c9614abd957e2b043dd8abc976b1a845da4bc98ef22f22955c18124594aa68da87210de2082a94fc3d30ce9469e01c91a6a52f0f5c0d4528b8eba1ff25f7cbef1e8949a61499268a50b1c3c3858606a21700e48855283850a4932935c2cf05a60812934c297064933760b1816519b9499684d87210c1149867fc87210de614ea92dc35124b541b6167906ca4bf021c05c525b83b24ae2926c6a923b549261378207058630a61fd91b480db01b461451fd9f66066475451fb8fd246d28edc3fb058507be05281eea38f13ec0a342fd84de0bf28d7cd0508763e128cdcd0308763e0a8c8c4391f11463e7cb84391f0946367cd843f1a1143669588417214f))))) (q (q (q (ReplayFast.packedGroup 6 0x4dd6023936b80d201fa8ffc16502ba38fa583c787160d46ae23891fe8b0311dc8d5423186f2160202dc1ad00b501b6118806c976b09dc5da51bd8d2a46f2616c1ad18592ea62bd8ba88b7b16f49f246b781821ada8f8c15d26e912d637684b49737058c5cd4c4f88f64fa2173c23f05cd1e7601c936a85f71a8c17d419183221e725e1c6f317850bfe13982fe86a70cdc1a94a8781f22a1a2a9c1030aa503fe07f91f097bb2e745ee48d39086313a296c52d11a547b604291ec8ccb122c332521b88c2486aa09c0c10d6e08f280ec4cd22793f96284805109a243a480e81c51fc95046246882710de00248e850518cfe4142869c49d21a5503e03482410b96435c8a9d1432666112c8a9540d83b2200a158c5b505614f960ee85e727c9502e351876d17a246aaa04c8a5001e2162a03c66f135e447aa02c4590c8544a626880512251500e1329106818b01c40628431020640aaa00c42f22db4b448b645538aa645b29ffd1b501c14ff601b8088a7f719ac1ee87a0a7f336241328f6c964f2c945908b0b964a2c9a583cb0b16422c945834b0b8f661eec3d68b0a964f1f1c5934b258f9a1edc5924b078f661eac5834b258f862c929fbc3190daa13ca96dc51325b547fe02380c109a247fc982d30512b546ae3b691aaa7eb28044b2863f0a75467e25f919ea7e72f4429c52078c2e11640348365240e4fc62598430a7df0294243492f8a1e0214208892ea7db3f8412b53eb850244aa970d25d25454a260c6902aa46b142c2868461093a1e5434692e10c8e19bc3b39234a21f443c94453e985021dbc970530581824c145fa520d8de64832577c3470de21fcc3904aa785b6484c11444b58656034416f423d89b2030462e8085255a2a9c808804500ce12d406f8117064a08f40ed820b005a1bf448444b589b2030480891ad181a135c25a8aeea55b1aec9564aa78daa1b0c26b4aa5954e0ddc55253e7a7ce4fa457f87bb16394fa63dc87d116194f9e3e687cb0f662c0a6a1cd811a5e05546a153e58c2a16aa712ce251051481e9039142a7c709948855289881e11c494451e5808a479403f53e188ee1db497053df809648723f7c0590fdd4f763798720a7b72e7460a53d987a60f3439e53d7a4062e7442181ef1831480e029823b240504ce40e8b4f000a04ca9eac06f093610ca9a5c4832031210e4218bb326954f4e21f8b2e974b143c16882d517494f3e24e90fea43f02b45ce4c7d84e608ec2e2820698730b4c167804f04153006929921e9687184c23b9288908731942398b4310852d765ae8b9c976702cc5ce4b5d815a2dea5a1d3cf172a011c5a18bb327a62d740298c01005e003c12e81d901123f9c1468c7d114a10f461c53d3973a0b44167827707f20eaa5d9c04d16f52d0e0268b7b00a62ff49e78b4317292e960c6814696872d0c017825d0112208c4058051001e4f4c8ce8bb3114a10f45d253d382d230225a1c051008e01345978b3502d22d0a9e7c0a517392d8e5b0817716c52f9e23985c30c852ede3b7864297370b449ba816f02ae2e6c5f38bf5176d4c867f08c58973b4c845ce8be0a77b0204207804d21a14ede138804b276d2e769e7814b17394db604393bc973b2e749e752df83b200ec9b64b9d973a053c62d4b9d96f62e7413a80a9145625940a48b35087e2e7a5cec0a906160c6416782d5029a052496f8b9ca7a322b49984b85894602e25b1c17505a20b545b08b630302051c2878b84a79f2f1c921c31506320b4416a813f24860a429e6c28d0c220984495533d84c2442a922d33d18312d6e922881a913b22745ad53bd894601d405c53b980921e329dbc23b24d5480e16982cf24054d9e11c9366a6434c845f0537582d605445f3928b176d4c86050932126e94ebe23993aea643103c04182d305aa4c84037802d00a22dec0ae8baaa6434c8421e8c30a74f134462d534ba6963062165c77905954e1e34b85e108621574338537b88ee46e29bacc1901464d2e21f8b52a6470a6425086130d2219ca990c0a316a5455616982d50822455282ac36d20aa23722c0c6e70b014b7e024812701c14a2e2848290a13b038c19f80e89fbf11dc8d187730c893e9e037849b0822020c84e8433105617949a54b4984de1de417f42b18b822d2210dc23b04e6171417f82070c121dcc9c7419f890e067c10d8d95056205948558f829f4b09ac9438fdf1fed0ac605190a6852b0c3c18d840284370a540cf82b121564a2c7d2821b26f6352a7d2c19f052a0ac494590ab1f4a01bc24d84330bae4274028867f01463e9a945d0ab2516086c9bb528b80de126c21985d7213a42ac028867f014630b47d3d331116623cc8288285201e403426693208563067c14a82b10146321c0cf829505621da2673c005259132be00492c88ed310fc6c442b181460ac43b4923b16bf052c65a476982ca10fc7b48b5f247610fc3b488af103a4a1c0a58bbd251639ea5afc43f2476058c0a58e848ed301bc24d8bcd09024e8c7b8909d08663064280c6a909de13ac2ef85e50ed10ac696f9323056222bc40e9287115a028c7d3800500724b246738cc90a022d7c6574fa79f4e0ac2991d2df0146058c66d42b181460ac296fc43f006219fc7d39374852b0a542438f7c852b0a549d352db81820d740a24295852a367a945cbcd0146013c11d89a504de0ba479085b91302) (ReplayFast.packedGroup 6 0xc4602910b182a014c88f4c05891e09cc469860d220d2fc63558bf1009a47a43678bfb0d9e2e445f8926b091e4ef402b921097e31b3c935867b0d421aac9db8b91182a234c5fd860d0b5e23be31688e520164532367cb9d015a2ecc367884324d62fc46028ff711de20949fe93d316dd30165d986cf24d6210c3068b9d0cf60b4416786a917e216bc5b78c27006e433c39f874922ee30125f8c843173a2fc40f793d28d9f1b3c9018bfc8d9f49ac4218b5d27fa207445793310cf600dc30690cf0d2e1b3c361831506161aa43d0872118e20aec9535363a4fe2e725f8cb6f27ae2fc293fc1ef16f549ae34b8c6aa3d309c488fc2bf24d5434602b90d0a0db3f8497247a38aba0f7c08187a30d9a13e2614c8a5001e455c228861b083e1084259913c801b21540ec9229001a04e495c4c038b9a47a25c1c5790afa3b0a011c0231f99233e2ac911e8047073401148099c96363c0ae8eca81ab4ddc6d3402380460cfc60180d4883700e4404841a843b104c207844d0a72137a06ac2c101a9036e39e890881ab0cfc467904901aa036c4ea807d18521bfc01183a3074a0b3c1f88607250a41b45c18067043a00b493f8453083e192485153518a1e47ba047c08f0376053c6a0825f1aa14d2635085d4a637103c22686490ba94c265b5884097074d845c1408f84ba023a7d0cfa11b15370e1e987a29707103c20a844d170617526a6c1651b8533767568d5919ba34c2695c8391a56353469b81491ac14b766a28d8b02aa34c2364c6c909b508be022822ea11f1d1c2be8adaa0c7418c8478e26a0c7053c0b08e169faf36cc6c585af1ae934ae69590631a5934ae0b0814f1a553ab67568e4702ba3b1a756c16502d6389a73ccead1cf1233e0118c29067e0b3c1f882c11fad1ad613292dc8b67242c48288cf212216cc35a84c2985330a4011446f88de022a953c7c10f5e2b8a8c5d1ef25b6462a93fc46526913f5e3048fd70bfd06ee0dd8d54845f08bc0ed4fa19f423b1a919cd3526c6369a212c47308490d5e1e18356a38311549a850958cb24a9a83bc213272541367a28cd7087a3cd2628c44b18a13a2e6168edc9ce306cc0968e749c2b39c470a8ec7029a3a4a738cf391d0a053c75d4e1582ce056c7384d438896113c2b246c582c6055c73841db83b6082203dc6c500f638540b58e8a80f71b146a1402380460b0403d4f5384264e4c19b86df261132e62438cb89ab7359c2438d5a9abb123c306940296d7114498d47519aba3d12089c547022501ee03d86ff0dea14de15e8608888b3f14304413d889610ca03dc1cd067e049c19f82f3027a1d4481e844501aa028c5b5833f0a6e08e406a82cf250a18242dc911300f602d443f8455089a24249b085350a761fb439585690b3d14de39081d50fe614da5ebc70b0e1a1fda3a8c33f05e604f45eb92ff238202a43a84f518b8a1822607cc0f1e7e3d2a607c74b0e923dd25ebc33f07ea0bcc06a813d024e028c054852308b52e0e3248bd124fd2dae1e8892c94fb29f453f887e925b148c0d0475187a20fcc3a8845a8f0b098c6bd46c58d8a1e14695815b1a6d1e160a990948d8b05a470a45239ea204fa09ec33f079a04f49c8903c844714942918a36827b0f3419f82cf24660d8c362813d00ce405a0e1d3930db62f5a09ec2ad20ee0cfc1e68363209a070c91986bd05e6084416786c5041e1ce47ee88d9027a4bfc3c28445125a088c226853b0d520cfc22693df08aa0b3c10784450cea2e0c15c8b6a97af41cc3894b6b824e01d45b58bd70db6303c83a8990981f14946d38f4717d3058c76e4bd7947e2a444df8a7f13be149432c83931ea52e0e10785ed057203aa5b5ca4313362a3436f907496cf2f5c5b38b8302ce2daa5ebcbd7181e058c5f44bd782ca05bc5eb41c3838648cea2083cd246643b4812523388ae117491954439e8210f466d5441867e0f3417993918d7a0d8a3c2c1db0f090e5643f8394925b036c4964e6d9cda4e424dcc18109fa120c2bd8829115e232c04b89b926a54fd63088b329d7f140c20784790102432c26893f50a6a3afc2c2872f226548ce2279232a87f016440b543d9062245a8d4c039235247423aac61308f2142413c8691218e471432441f983f21d52a1dc6dd0e2950e6399879e8603101c180539d8d1e4a32962c69d2589401604184a1200949e62289278a05f40bc73a939d1b9103f654583df034606a488f80fd028950de1a39260a86b1b84910920fa41e2412962d2c5234a1d9c2e08644a58b191c32485c10b6a4b12a19c03300f140063089000a8631354500542f8d7a1b2c2ea46bf8da21afc26b542d81f250ae2ab81a4a84f1044a1347598eb21c52a14c7290f15509e2488466a84b1954493505586661b8482a54238cb2249e3c5868711ee249a919d02506c6030428991eca3d3103c91991e8a473143c87691ef03364d3491c5421899a13548d1541fa1d22fd40629296a7a34b249e85369a6d24cc2a0ec25f2299506e2c18493095d3f462d78fa4853b0a747e854198a26144489e527588f60a0493a48f584be09323acc8f50d0d1d5619e82a68d5f1d543578758a82f07e49c054158f762c7a574c38f06fa2ba283ec6e120fa4882592c3e921024882576c36f07120e045764b21960e2c845928b08a7d33d2c77d825f1ad54f961878321024d494e8e892531431)) (q (ReplayFast.packedGroup 6 0x47147444b8182ca2e025ccc0a319b52e0675e8b811e892e5628490e90d6e06a25c4c1651e8d2e068b38b69887e3cdc5b48d7f009a2e0442c8f4a97032e3c75e8b811c7a2e240b08f4697032e045ca84830902378c1238f4c972b2e045c48f47171e3af42bd8c0b18122e5425393310d063d346208f4e972b10fc79b8b691afe23c45c78ebd17123d1c6058c09115a209c0508de300b2053c0498e8902ea50648764b8f96d202b46bf4b8996d235fc9378b8116d235fc21f8f37237e3d2c0408c0b141623c437e8c09099211d42db9113244e3d3433f85ad215638f402680a11bc601640a492531d123d24895892f243609642b5936896eb43ec4564b6996ea3af421f8f3716d242ac0ae8e3c970310f47a04b7580ea510c21f8f3716d244ec77c8c0b18122dd47a58859275e5024350800f002249747a690fd184e126c6f14b75887e3cdc5b4913b1df2302c60492871036209c0528de30906016404a828516ea45cc7a64b758d2e30a48624b699e8e2da40b58e3c96d310fc79b8f47087a3d045b4881d115e021c03a84a31d1e3d2c5ba8ebd0af64cc47a6824701712dd692a843f1e6e3d1c5b4881b104e302c604848300b2024c0ba8b7502b23a225bac05121da113ca0c842096d300c40b58e3d1d1e2d3c7a54b65865e0fa25b1c7e10f412d06393835683771ad40dd40c381862d025acc4eb086d2d0602782e9099603a259ec461239a47d259cc68f0ce92cd62f09400965f183c131910895970fec3fc497d8c261a445be492984d64392296c4cf0a5914ae30984950d4a11b4207885922c6170c5f3801104ee0a9415a841d0c121cbc29586750fae459248ec469084120d630985990b42127434690fe8a6303cc2cf8597035a145c41a452b8a6214aa45dc7d7252521c61a387f327b9215e2019395079a050a409c3db18ed1b96373838505b503ae1a086f501d64e021e5c6f31265044e2a383cb022604944608928821301dc08446d58dea4e3a273c6f506820bd2087c0f3096203442739059021d08a637581e9260208a2359c4b31595131637282dd10ce204c45d891d098a1acc3a946d3a872424c32446c389021a044be44a985021de49f942d585a604dc60c42d385a62d0443842d385aa0b4c8f88baa85ab02dc43842d385a6319443880b705aa003c597804f002e0044438846d164e04dc361830b0daa0c64167812701ca135c42b85290b06163c25493f725f6119c30986d290af0b540278856966316b420d485790e2029c2368b270d9e12bc05b8491092a1b4e42b86d285ab21c4593830b06320b3c16a80e1016e049a597c0a710e1234e36186d5113b14bc26b487185a62d3242bc43b17ee2e3c6138c3a85a72e640588b2705a62ec2369cb3d062a0c6416882d50296148c59c431789c650fa169cb990d9e1b4c16980a7168a49fc42b42d38da649fc5cc8491062e187c9fb93030862003c1698857a48634aa169c1370d9e1b0c18582d3059e426c3908857057a081485146d386322c9c93f830b024e2e6424882cf05aa1b4c9fb8431001e0382369cb99026e1b3c36186d50da62d1426b46d386322c9c93f830b024e0b3c0724317a4fe04dc36986c30c3e0c5c2ea826f04b22e6459386cf16f600e4438846b2836029c044881b104e2d4c4698be090e3316c0b28b9b17a90c5e5cc8871047630e493f80a716f60c2c5cc86cf0da61b0c18b8603113a499424884950bd12276921883890e349fc12c8b99164e1b3c36986c3062e0c2c05382b510e22cbc01c80891036180c41385e9092a4994618843b167a2d640b58b3516620b44916814f02ea060444e8b38965f2cbc21d8b7490e32e6459386cf0d860c2c24891bd24ca21c43078b9516c616bc5fe4b638072022441188ed104a101c20d863118b6146c6358b618c1a123c4554871880e2cbc5b48b6517022d845c485af16c618342479083105242e444a887097632d4c21d8c30974b08ec1034b999886487c9b14b9184ba442a5bbc28d16bb00dc12e892a969b210c6214b4181622dea09bc137164f02d45d98c42901b16242574137901a02dc5f08137101a029c0b291f10296490c5e790ab1731234e6308917172920364068b27026e2d749458b41169a2e44624920317f62ddc4698473184e314c931827702de3d125bbcba5189600c404382d105aa2ddc044881b104e1fbc0ba813e96832e94945813727ae210c042840f05a20b5409f817517622cc45a08b5909064a1c0b5881b166a209c02890d101252ec64218bfd172a31849438b6f9fc61fba5aec13716ba0b3c16a8bc702b205445d88051274e03a25aec2cf05aa4ba45e3815117552c9e92f813690af0b44167912715863022406c0a5100f2e74621413796ba2dec0588c42801b097c0ec880d001a201c4148857012604dc95c4b0f960e2c9c5874b4588d6506a367c6ab0d422d1436788d317ba487c5b74bdd968a234c3678bdd04ca2da25eec6cf04be234a5bbcbfb04d62dda5b7c25f17f52d16367825926ce1a849db920311a62dbc5a68b2f168a07bc5ce4b6f97ba10fc1328b6e97bb09945bb46cf8d9e2fc435088d28d9f2fc4367926b014202940cf8bdc980b16b47fb4bf1814e1b3e36780b517e11b3e3678c4297e31b3c9358bf10d562e445a68b77180a2fec613d19d1fc245ca60acfc321c9301693586cf0d562e445f88b77169a) (q (ReplayFast.packedGroup 6 0x117c2268a670d4247ac22e802508aa244232bc45f089a299c35091eb08ba009422a91f10cae24464888f38a40728c43d98a288caf02d43508e5908be113420784550c86170415282b9056a47ec2f689330ce6195c1f187c719ae266c8ffc07712b1195e207898f144227444a1865700ee33aa8fdd1fb145a1efc51451fb8f9a1f1c54651f58f9a29828f8c0b723e13ce622e840f005247d48e28f3902b23a128fac45d081e00a40b78157238a3a4a8f8c40f1d8947ae72c845f089a103c20986470c92425c395936f137627243dd87b90f6626a44d98aef137d47a622e8017005247bc1ce80e8a3c7005c00f91e6837b117422a93610ad106d60da8971037a25a27f8c25921c9396672c840f082202d47f88f70a37b01848d4509f854a19ca10cc2190bd139667ce8e590822103c8648f5c9cb33e7420784391ee12fc622e802907222fc45164e1393ca0de44fd437da3ee28520dbc1b706de0dcc4e141b793520df451641b5836e06d450e4d499a5a268c1c78a109a5b0dd41bc89c297fb117c226827717f908b619b822c98c31c0426e4c03a36a039a5bcc6df0e250dfe4fd837f145908ce2398c0283ff08cc5bc41f383e607fc016490d81e60ce44868714986b01a42184b39915a209c571c28d25b12b7e6a48d3302aa368256cc0850a124dea44cc613092a2ce20c4c1891869204e630909f1c8d05b60b6881302c6059c0af8d36807b130444c803c8d671acc56f8add0f662b6256fc7b90f962b8a359cadf15c21ed456b40fb80d2458486a804701f61acc9c64d15852e434a455c4071155317639586ef0fae1df25e2d081223d05b65e288131a5a05b46b04c118e621e0a4dcc2651cb1219e4f087c313bd009e608802718b9204e40991ff13723602409cbc51aad08b668a822c80cb02140328e128dd7029c9f743079c0a028c68342df81f603e42b44229868a0f3c409832501f615a2084c32b0dd607a416f822910ce0c1c4088108a3331b7c38b517781e20ef440a42db8dce079416d921305f1415e19580cd0dce0e4482b51678fe624ca8aac7c707d1449e8cc854c83f30ea40fc511f87760fa288ec5fb0c894426281853882e304c40b8883b10f943fe8e9843689d31c2418488c109d105ce0b885a702e5314e91985a718a543f68f5809ea1f701dc87a493981a6033c49c50f58dd607a455341c183823622868c0cf1cb9428e1a393dca0f741ec38b4d2f88e6174432349b982c2059c6974653806e099c044465189fa120c2bd89b90a7a194c328809726b61532847c3bb04260cbc8f1507d8c261a2c33750598996134c88e4ffb8d3a1d6c3214c09981240127f1c26523513f860b1852a9df31de477c4fc3914a455c007900e9df3210459e93089d57120c9a04b8f962a2c5c3e18afc8b4f2e3c0a885a71969289e2c993a48b03160434e8a268b4f05740a880b31ce9141e3b8852a88c711c41b284c9099e450c034804708ae118c2838c7722aa169c36b4a27a47e289a598c4bf16612e3e5c781511d3a05740a880b71ce92ffe8898bfe98ef1c44387842e978f12449464b8f98c205740a88e7502d22e3c63b815d02a239d401a843d17962f1c74d913b1d0216ac77c856b0b0e164c7528eab08fe3f8440e88af094e1a0c7e14fe1a50e3f0e9d68ea69df344ec74084710a721cfc3bc87711d4e3aac13586830c1e433a2d5c4710a0a141c89e841d099e115c23091130bbe16ac00e843298ef05449d94c718d224a52635d1130992440c9514c6182a205ac7514c539cba056470e4c4b8ede1a743224c4988da3fea61dc311061a06a261cc0d305b90d861b58361158518d631a863d08cd30c63bc93089817014423884d126093026282846308ae0ac25fec7630c912fee307825f0c592fde1c289f097e347148144bdd865a41f23bac6f909ad1d9e3ad876712111d8e3b1877512110bce37d82f297ab012405e4bcf84ea25925d9c25d04991e3626492f087a30f440d440bd84f21e32006c03b017a00325d8c28d04be48125c4d0f5229914ae2958b819e8a2da466d8b81015235fa5c0c52b1e8a2da466d80a31bc6302c6048b891e6e103c02391b11e962ec47a692a51e822e047a38471123244ec20f85c71df2132494391031036209c0598ebd02964aac7448ffd1e912ec62958f4516d2336c0518b891e6e46c47a58de3173718342418265051a24ac001800120da48925c4c52b1e8a2da466d80a31bc610e47a092a51e9a2e245cd8f4a971314ac7a28b6919b6028c6f184391e824a949f18f4c8a57302c604852b1e6e2ecc7a580b1016e029c05a8d7f1d7a378c66d843b1e822e2423584ab1e8e2ec47a68c4121ba3d3c3c082a504ca423a5c4c52b1e6e02c46bf80a7016a2e2466d4bb3979e02d466d846d014e14ac5c48f36976314ac5d88f368a572ecc2958bcf816235fa295c52b1e9a029c6f18c2711a23be25d8c0b11afe442c9f1825917623d2a5c4c6ab08763d0424880b71d7a052c0b2815d1d123d1c71e941b283d14ae05a8cdb0d3611a446889071df2029c05b852b1bc63af47a580591252206c41391d11e92506c5c44bb197622ece05a8cda97631a942368c271df2171417f8c7d04762eae56084af23f63d425cdcb6919b602a46bf91b11e6e2e6c12c910a973702a46bf91b11e6e1a84122910b04ba3be437185c505fe3d1c93e8beb02b2) (ReplayFast.packedGroup 6 0x4a4a96ed29f079e0a4416080991cb211742078017005202c41d3839b074a05149fc91eb20121cac0e092e301d14a7e0ea8290879f0a4416080991cb2117c207845527b63d9496983cf0dde24243959076879f0a441608e590132103c7b283cf1012115422f92d327b6117420a841300524b741d3839b0eca4a7c94681450b42103c804808f1f414b7615c82c11cb202642078f65079e100c121829110124a7c85b500993661f2c4df4809874a4022148c2c10132396422e844d081e005c014829106764b747b283cf08060e8c1cb808b028a4ba493f880905d24dfc0dd8e970296363a974d1b505214b7614891b505220b0404c8e59082a103c15c82bd24fe4c3c95386ff0baa0ba440452a7881e02c43c2529f847625e26a4c2b91fba35221e7c45f08aa0f3c94f5295881e3dba83bc2ad0ce91e861a383d325661e827b2cf650d0619f47b34f659eca1a047bd484f8c4626d2148c01700524a9c1489295079603a2148c45f089a115442792a7068a117442b9101005205141cc814105220b0404c8e59082a103c0158017240620240749017016a09142d0820509a6175404d8908909f4a9c16080991cb210542078017082600a496e80c901d20f2c97484d3109e1efc3d689f315220f4c81f92ff07660acc13789990baa29bc3119342909f396420a840f082627d4546832d0f661b8454a83d3207e4bfc1d9836b05660a8c13782dd1336195c2ea886514e2213c0f49076a5d34a3400b802925ba03a4207845b20220fc41b482b907654b76946840f03814a9e00b802901c2202494ad28d08ba1134207943719b9202694682c10132396422e844d082a103c20980290382337440481450a760ae493f86250c4e29c454686fd0f6640fc54a528d889a005c15c808aa4ff270c937c9bf0f7e26ea935c02908ba0514509895d130604b40d78e749e77155c54547859e7609943c2462994da18a4542481390264b72932c0e109b9498e37c84de927f00ac00b893e8cd3105420886690441497e0968e84a4ab28b472c8413082247ec51285ed0f8a1eb45108a1d146210a460f8a16a4873f744f1504da09a2a343e78a64a0c3505c830523388523d5244ec6f91139489e54887b11519487e72c904d0f861ec49238a90a2cf39645168a290f561f0451892471439427e22f844d0bfa17ec32149d793ae0924501506188be11342fe85fb0c8d0d0e4cb8343144941363e187c914c13ce64aa87c312853b1e4cd87b11339307e2a884f0982f074c9014bf78e1a2e0e39589088dcb0c9c3724b4784922832433c86713a10ade15b899a926f17ec102465793ba277c3df89e08397072c53c42d984ba3aaa15bc98f0f8626620e5ca770f86288204cce5908be113453386a10132072c16a8bfc839709dc207870b0e1a2fcc0e591ea854322645448a7f0f6e28920e5c277089a103c00b808b04ba2dca04cc6a11cb2117c22e840f08aa195c04c8313063e1c2c3868c1725a630943408a8914fe1e243da87b7183e297451290e10396100a04cc40f0cae0b54350845f089a299c72c8415004a115479c80991e023d146c382790152191c3248ce3015a17048928b831d860f8c12d8ec7136626a42fd9167130a01dc49b40999e72195c350845f089a299c72c840f209a09e46bd80990c860a8415c8a8523f628949c08bf68543103c22f84550d02364415c91fb0bda427a04cc40f1e72396432b904d04f235ec22f844d14ce35b416a86a1082a009422a91250c7e0adc3408d910572103c6bd8d6d04b2117c22a9061168e0b64698921f0cea19dc1508099131e07a450f521f802e00a4395916501d1418672c906127021cac44c4b479cb22d1c4f242b784b2396453682b7144a487c53f87b715121cac7ee9061013227c290fd3810dde27c4484873101310ade15982b72427265c0f489f0a09b0b54350845f089a299c20986470c92425c398904d242626ec504836f06ea289415b89f0a427117c22686a10c92104c32390970e56115434092130cea41f42f682ad1131484e20784111b223d6c05491f1887a33aa826c40f082235ec054904c9e73115422682d5082a117c01291f1224a3ce2763c45f089a104c32391eb0e56425a5c1cb831ec215fc76351f1a3e2103c32b86a108be1134533845d0826192432185c12426487c26e853aa43f396400b8029243e4e04390834d01c1489622f845d068e4f64201521f857247ee8fd8a8514fe1f0c5125213a42639642078017082600a42d084d7240624cc0715203a406298453287bf14b9484e2078eaca423103c67292058822103c9775203a4062a143e58a8ca4071f143e08a7ea3e3195c207841101662e369778ce4813339641b689a314121eec3e68a13013228325a3c7bb0f9a27dc04c89f28caf02c45a382d50cad2d1e05880b50d42117c2268a67081e11545b98b4717e64b4c6128c27014e2e328f5c9c913761ecc4df46578cae103c6c44899a4061eec3e68a908caf1a8422f844d14ce396420a841123d6195c7ee91f10c7e19dc39888d91132242418d86ef0bd20ad430051f18d4224448f882b9144947c6350891123e21eb415c8a30a3e31a8448882b91459244648887bb0f8e2a52488ca890f622a1232bc45f089a299c35080b523d639642078657141224443218a850b820ae451283730f86335c53f85fb1266265c03b89509223)))) (q (q (ReplayFast.packedGroup 6 0x3ac0e081f9145a396451487ab1462026420791fb1eda1d243a087470f8228741d4820d12d2459c2ab86950a6108364fd845d089a103c209812d06ae3a14749887d075e14ec41d8173035e23ec4a141f99cb203ac0e091fb089a005c0fc820c8a6307242cf420d9cb20704826837107523f5410681c101d60ebc298420d9cb207048268371075203ac10682ed0a624a7c1d845319cb207048268371075203ac8fd85310d2e491a298c40f0a621f0c5068bbd12f514c62078a11177a25fa176c41508263f4c176903e8753117401481451e7605021b8d2270f861edc54a420d88ba11342078413102607ae630853a838303ac04c8e5908ba103c01481eb041a0b3c37d839f028a2fdc44c837103821edc9a08a890752204c5b9852f12ba29140678e448753113400b81f98576022a0e0c2cf0df62fdc07580991cb2113400b8a310f6a28740e0808b03f20ea44c7878105ee0cdc28b852f03c6080450a8a1f23321b7c2d941c181d6396416786fb17ee28c43da8a1d0052117404c839f028a103c2098411102607045b9852f0b22161c4a18a1509e20ce436f80cf0a62285a1b8c099073e03ac72c844d081e005c1b88781075228d404593f90f6e26a21b8c2cf0df62fdc014845d028a1134207801706e228c44fd87b5143a14bc07186c5075226a404593f88d8b0cfc50e844d002e40f490e840f0eea073c3628d59029a35123bac40f1d0a35ec096814b12d2071475d4371859e1bec5fb802908ba0514226840f002e1edc9a08a130a5e0dc4071833f146a3a145de903d0eea260a51ac2cf0df62fdc226840f002e0ea404593f9139108360758e59002e00a410680e90df228d42978b830f9e1f349a08a5d0e1a1cac36789089707103c50e87b51832306c5c18a30946b005c01480e90eef1be4207841309ad08360758099081e104c3bb89e5065a1b84106878106d628d448290531872498c50a420d9cb203ac16a840f24be28c43da8a1d0a5e2854069820d1c720ddc5f889faa4bf1cac386845d089a1054207841300521d9448486f9142a14d40698fdb1c7205041bb8fd313f51dde72c840f08261edc3e692e30132113420780170eee1e0492f8b9f2686402466e534388ba00a4950814512a62a2a92fc0990f021134207801724be02642078e4b0f0211742268017005205141ac83a101163374698895304ca4a4c4e452a1881e113400b925f9026402613a808a8eef396422e844d081e14d43bb90091c720f8c1c183711c4e27dc4f185871515402622e840f00522e7c7ed81411fa62e845de89e301a627f25dec37124bd2e864b180d312d51dde22e844d0a6a1054207841300521ddc1068b9f0e1a3f6c81f876502821b3c5de8977025a28225cfca4501a627da106c415081e104c5d0900883d703ac72c8415081e005c209802914524d0c0f5852f147e08344f980e90706034c5d08b9f177d083672c80eb14524d0c2978a3f0132117420a840f082600a4167839f028a28341b8820d16e625540678ba1177f1d9471c4b738df60b3c2268415081e104c19f91f905ea1d949a68bbf174205445b9420d802e00a410680e2873f1bec398839f0ef9083619f86fb26861174226840f005205145068371041a40f4742812d12f61dd60e28ebb27be052c6bd420d889a103c00b936283d7103c209877501321e0472c80eb14524d0c22e844d081e005c01481eb14fe22649508fdb0df60504074820d10260e8404541eb81321e0472c80eb14524d0c226840f002e07ac398820d26c70ea40459362841b28fc00b802913e603a4069937a83d728fc04c87811cb203ac5149343081e00ac00b80290ef641e437d8a6f13e603a4069937b074208344df81eb1c614dee2078e4708ba00a40a28a0d1c2e418c09681c912f54d0e22e844d081e005c014934114c21c3439593430d9e242437c86fb0a6a03a451f89f30a424d9e0698e46a6134c243e887bb14d124de0158017126e08329b1d3f9137d47d69a191f514b94d0e3e887cf14fd4d069a08a690f6e29829a0c7cf0f7a2a42984ca890f7a2972982c76526030c2c7fc52ff94ae1f3c53752e9857626a260fc4130822307a0f3c413082227ac4fb89ef0852307c4f441e5882a103c0f281e713ea29c496ec6ff0ba94a7e15d91faa467103c209841125fa17d4529923314f1416e37984d692f3105420786f10ba90a4620a840f0baa17ec4bc40eb8522074c0754f6594fe2a243d58a8481d74a7c96e82910582026472c845d081e005c01481c7039a43b407091ad059e416c0758a5d141225dc0968e97177e3a144848749150a1cac8da8a890f0b1ed453f40eb88be4b74148929f002e00a40e680e1235a0b3c16080991cb2103c015845525d21e143868909057a1cac05b82b9055a480c7b280eb25e317b43394785a36a0a4404c8e59081e1e1405b8f648f0b4b7416080990f0a3962974c0ad05214a7e96e809908ba11342078413253e1e0429a92e38df213723c2c45508be19d420782a30f0a1aca94fc02908ba0a440e38141015a4a7a96ec3f905214a9e22e86f304394a7e22e844d081e14e44095009973e1d920e8ce59002e00a407080e903a20f2c90142918582026414882b91376103c94693f8879f00ac00b834725510a4614883cf253e4b7415c80990f020b049539008a3d744cc30050099cb247ac80483d30b06) (ReplayFast.packedGroup 6 0x103c00b841300520f2c37993dd068249921a4ca7308322912176d177208d0aae20c8098841b104486c41eb93b210644e941c192e610644b5417181d6199c33581cb042e219a075c2111cb247ec20a84110bd2072c10b821510ce0aac15b40cd9cb21f0c1f0801700520e2c06680c9038247ec8268371075207ac0708955235a038c17681b9141a0ee40b8897b07be155c94c80ea82e3103c209812d02e2145c26b41eb9cb207048268371075203241c587c302aa25ec0d881eb077a037c4f9832706aa0baa0f5c1b101920e2c00b802901d228fc1768525141a0ee409681708383005c01481c10796079e8da80e88383005c01493fe81d7072c07587071cb241341b883a907c247ec064838b0f861054209851709a640fc50682c90772070406f8955066206e40b8812d12f6487c2a9866b14a2219c07982171fe50706064838b002e00a44f980e1064e0bac42f8877168225ec0aac3df038a50b2075c7071cb20dc482683e123f61f0c207841309ae4044380929b27f627cc5288867058e0c9c17583bb042e217c40a80f512f60f7c43440cd819a07ac1068e590f8607040aa80eb13e5055672c904d06e20ea41f091fb07161f0c207841308220b1c19382eb10be14d479c89c114a2137438486bd0dfa4fec53788670776055415b85f30692072c0f38217102914d672c87c3209a0dc420784130372137494d8a5101e6415a106ce59209a0dc41d4838b0f861174226853b147e149471f820d1a5634dc72c83e123f614d43508e688a6b07bc04c420d889a005c80441eb819a08348da874103820e2c72c87c707c2026429a81eb0be217f42fb86e50e8e1d1429289e71476264451c832705d6168c0f485b110c91b9671f8d3704ea0ed20f5c411147a14940f58e508a6b1d040e08e590f8e14d40558d370e8e149469d869f147914d63a081c11cb21f243e38017003e14d403f86e5039e1682372c0991cb214c451b85f70d8b106452b4535813217ec2fe83e794da106451e420d819a1d040e08e590f8e104410682230a4a056451e8a450be20ea460f8a3b1c3210a4519420d8e8239720f5c43b1951033606691b51cb21f0c1f08099209a0dc41d480eb03d628fc0678f39041a1bfc19fc41914dd083619f904d089a47e417a934d039e34aa0f5c40f08261c0426f40eb88ba1134207841303d503361c58e590f860f8404c845d089a103c209841101d6145c29c853b0e8247ec1b889f307520b1c19386e7019a3ce44e08a5109ba1c2435e86fd27f629bc43383bb02aa0adc2f983490396085c0f3881510ea217c48a88e30dca16bc3ab85d90e4e193c90b8a0c83cf03b407a8123038a25ea0aac3bb0e120c9c16381e904261b9442f9053102a221c07680f507ce25ec0d683df285503ae1c58e590f921f1c0158017082203ac29a81c1041a13841a685b30752307c49981e70de217f495485f10a4a05545198a3913ce264451d81e9085239f22d9c9eb01a628da0f3c4e10132104449986d90de217f42f885b301a6079c7c145b3882228e44f3899114760c9c8cd81e9042a01d455345358f86103c4f980d309b228fa270c93913ce03344a2420d947a034c4f841c1881e1362075c40f09c1026672c840f013207042d9820d0d8a14d43a08f6d01d62a543a38e4709c313645cf40eb838239642d9853501d624442fb820d0f620efc4fa8a71064e0e0c3a48959037203341aa84e08e93070472c85b30a6a03ac48885f714e208344fa86c5081e00ac00b834d0796290c91992a901a63b1c0f48e3081d7070429a86c50e82083407580991cb2103c51689e51eda1d1c72380cd01a6250c1e58a148a6b1b142d981c10e1603ac72c845d089a10542078017082600a437787490eea14d416a89090eca1cc40a288c701160aec3bed30914621ee451247758e920704385841508264c1444c87490a5e070450786ef0d8a0834075809908ba103c014877d0e620514463893d0eea3fe249ece391c2e05347134775805211740a28775014242c2463c8c70b4e35ec0a98d44918f38e470b81571a6114d63a486c5041a16cc0e0870b01d6396422e844d082a103c2098535143a27ac1e593090706252c36780cd177d22663a481c10dde1b14106870b01d611742268415081e104c507852f0392498418589090eca1cc47228775805211740a0840f15462e845de89e3019a24f23a4c1c10dde1b1410680eb0132117c226840f08aa1e043bd91010e620eac13a88128d8b08340e0801700521b122d9c20d0382005c01485b30d8b03a41e580e08b6703ac36285b313ca28b40e080991cb2105420784130e82303c1d7903f0de6285429293668d8b070404c845d089a1bbc3958bf70ef60c2c93045b38382026422e844d081e005c014820d0b660f2c29d80e90d8a005c1068029038216cc1e580e9089a117429d840f13ea290c1c180d31c72391c2908a6507524a822d9c5b30382083400b802901c21d0404c840f0d8b1b147b6474188ba113420784130a761bcc26e46c587160834075840f1e7e4d0c1da827519b916ce106801700520384075844d081e25644fa81b9019a0e0c71c8e27075e2a2c4a990c125411646014845d028a28445328e7112fd14c62988a850fa22992298c7c70f922972106d1b5038107e69a088c6838303ac72c81c103f228a451687ab0f8228c450e83a91faa)) (q (ReplayFast.packedGroup 6 0xd1c38580f101d60264096922508060c541e989090de20d22096c1110a6a03740758099025a2bbc1a4412d81ba0af41b5845f08aa0ab415c87a125e214d404c91b502aa10644ec8995136a04b44f641559322274c4d689e7025b0ca416d411181ba0af408892a71cb203d407880dd01d605cc1a383d308061c2c04c82d317fa04441e5812d002e00a4070412d88261054379903f08aa1134257845d08220e8c29c821d251a071417481bb12f2180c7e589d7081e1f142be857f14da4adc7eb41119cb203d407880dd068e03ac0b9870b07a6100c04c82d317fa1174226802b0a6604444bc826f0bf62604378845d082a104c014903f028a4a346954111813239641f387c5021f1b1451b40f58582037607580cd0132396420a8413146203744f280f5021e28743e28a250bee17c40f48a1f1442250c1958419142a1bcc81f85fd13f6263c1bc821521f5043e07a80cd01ba2794066811101d628c460f8a170a6a285404c8419143e17ec3789255131e24cc194894300ee043a088c535142a0dc404c4109830639d207ac0cd01ea396451487c1143a47ec07890ac81eb033472c8a290f82287406e89e5065a0b1c0758a310a7e15442ab8a1712d203d44fd8379021103d607a80cd14521c0c72c91fb01d628c420a84130e6e40fc90c93fb0c9e199c43381cb078e085c436830911c223042ec88f9143e1bf450a4109819a03ac5188e5914521f0450e8557005211741a88147019a25a472c8a290f82287406e91fb013210441d7812d1d0e12b421c8f4481bb03ac0668a310e1a396420a8413059e46d451487c1143a0424484903f0e4627ec1bf8111142e055429f855712d203741ab80f5035e21ec4a188bf055e23e450a4155819a104c20a80eb1462042481f89fb059203c48da8a291cb21f0450e83a90e0647ec0e8896922ce0f7c0aa81a30c9e19ac33381a51286023443381cb01da0ce41e0821720250746209841501d603345188109207e03c48da8a291cb21f0450e91fb08ba11340ba80dd035e250c25682af0a761672088c413082a03ac0668a31021240fc8da8a291cb21f0450e84110aa21e8c7e3896901ba06bc4a14109819a026438086ff06f903c60668e5908ba11340d680f10222074450e87c5144a07a429c91b5021107a62fb8a1f01320f2c20c8a148213279472c87c5144a005c014894302122854073851f01a23972084c5f7143e103c20986f309be17f4064898f00ee04220e8c111019a03c429a8a1508ba113429d8525039e285400b80291286038c868411183a604420e2c9b30f8a26ea0b8c02908ba051452e89f1141228f48428976822302b472c80eb058205cc1f980f1068e04449598b6282230b04078845f089a115408882a30ce617b432180f102220acc1fc83cf050504460b8811082e72a243e28a6882e303c48da893682230fe4075845f089a0b0432480f1270205c47ee845d0a7207440884171939227dc1c793e882231174014814500f503c672c81e91cb20c7c3e080cd143a0724066831f1cb21f0450e8173128605c407580cd146239648fd81ad0e6e2a2c90c8f3b27f614fc2a8858b0cce25a44338a17240a072c07883c7042e04420b9ce59063e1f040668a1d01d628c40d681c507523f5406e41118e060ce40888833206a139440a4171835a0376014845d028e03344b489fb0e4e103c1bf8357025a21ec43e8863107605cc28b8525142a03744a182af13ca136419680c905d503761e182c901d603345188e5923f605c406e43dd8a2e137a18fc0cd145239640f4c2c1182d03ae07580cd1cb20c7c3d581e914510e5e19d83cd072e100a18fc0eb019a28b472c81e98f0e07a41608f6481b7117c22e831f079a036a157c40f082623ea0f4c7b30f5a2a32075c0991cb20f740f482af0a6a13a42d18aef01d5168e72c81e9055e14d43d683dd01322bbc1f344e994861eb451e42af855e1eb43d78a5c855f2a143dc8a6483d317dc1ee878708be115420881e9236a13a415793610be2276433c8a4b14d61974298c4291f1113a62fb89ed0a6a28e400b801f0052253407380d10bfa01fc4ca8077194d0aae2148a4a83d30aac1ee83470f0e00ac00b84110a6a46d44f384e9055e17f49b092a90be247044e98991146628ec32e81e908523c5a274c535068e279c4a2802b002e007c2fe92a9132201fc0f48077199d0f7606680991cb228b43d68535144a28541b8c5f723ed033604c8e59019a1e1c3d88371122214d42fb82b7948603ae20c8a70819b033454a8e590a620f845468333056e29c436e80eb1cde0f72075c0cd152a3964298904d07c22a3419982b714e2307c52986dd0e06491c90c897f14220ef416480f501d621aa1eed1fb0c9e19ac33388670396085c2ec42b78cd239641f08531019a2a548fd85eb0396413454683330b460adc2d883dd0cd64fec3d292470e6e14fc2a8897f1422294c1de82c9085203d427446699cb20f8429880cd152a47ec54685a3056e219c33482bb138519a6199866905f2078c35081e48cd30ccc428890f0e2e105420986d9049217ce81f8a108b6347ec10a8213039619a443345a39cb217e48fd4531819a2a5472c84150826168c2fd86f10bda17dc4cd903f14f214c4197821514221c1c60f893305920ee4529895901e6205442491ff0455168e066809914e214d420c8a428a6b) (q (ReplayFast.packedGroup 6 0x480c72c8801036e0d3c530821d0572297422f844d0c9226cc313838f1e950876910890520a60cb437382d706d60b74064821d0b650d3e1aa92031cb220041fd8355071229fc0db92031cb2200416b8411069e10e421f82b9137618948358cd9048a265a1c4c4a506aa480c72c880107f60d3a1a9d2031cb20fec400421d88ba08721a7c355240639644008455089a12bc0db81c39a923d120dbc35507aa03743d481b70fca070c4f885a313d627cc2528713121623dc15c87a1133d070e1aa83d501ba06dc3f2870d069e1e3c1fd833b0dfe115422684af002e007c208903d03fa06bc19080230c9906de1ea80dd06aa1c341a9838913ca0d3c39b878f13f60fac37d81b703850fae20884e487130d4c1ea838913e60f541a983eb071303741aa870d08220d3c3c7838909cb139491543898e1a0d3c39b83550df6070c1c4837313451396187833d035d0fae1ea835306aa0fac4f8845f089a1924547899e87d703743d483330db61c541f582b513110fae4f8890f20ba0f3c921435387aa0d4c4f280dd0f520d544f889f30b460ccc38a890f20ba242c47b890311be0dac1f585ef13de195c35884e507d21a2418184390bb5195e1b580dd0f5208ac272c627056a267a1f5c9f301ba1ea420a84110c0e3f2c1f589ca86a70dac06e835508be11340e1871684571b6c199920f0e29070e06e87a9082a10447e581c3144a29fc1f589dc83870374386834f0f1e086420884151f961cdc0e189d113be273c4c384e506a5070e208841501ba1c341a7878f0bd2084410c87910f261cdc3d4840f045628a44c786db06a60cdc1f981c3121610fc0f188f70cb908ae06e87a907d628344cc832f079e0924444888b137e213447b82010456187c21f868887d71b6c1998bc50e290f561aa870d082a104454689f5069e0fac06691fb145a1e3c199865706d61e147e5821913c2266c88f908107a91e1622f844d0e2f1bec1b882008caf195c37d922b067a181a37dc6ff08be105498d81fd0c0d195e386834f019a1e3c20a84111f9617a410c830f24560b0a1f5c70d069e1cdc508833b07d60dac915837b13850fae19d83d30e1a0d3c39b8a1106aa105420886fb1cb20fac9018fcb03a6195c20183a3049249fa37dca85089a11543f28a65095e12941fd8f4487d70af4303435585820d521c1d06b13350d5636783eb0fc603345fb86af0f5e3f6c37d81c1067e0df419983bd07061c5c4f38a3903620d5415d89ac86ab0d547e4471787060ccc36c84190f0a1c5c482905306f10e0e37d87c908320e0c4f347c987061e1210ec6fd04391f064fe84191409193603f90d887d71b3c1f587af07db1aa406643eb8f8228a43678a1f0832285435780cd0f52193448288c907d61b3c20c8a150d5e03343d4864d120a414c1f643eb8d9e1abc06687a9145a10542098701207e27ec1f592e887db28b44f2832d07da4ba23e0c6cf0f821f0e3548e588f8341345fb86af0dee4bfc20c8a370f9e28fa3d7c6f717ed1e9e3f48ff88f471bdc1698bf68f43189c344433f867e28fa3c2c6f70df627b23becbf706164d7a3bac2cf0df61b5a3acca09142642544e747498e9227c23abca73285228123a4c9f7082a104484a878b1396193c32a822113dd1d16509836f13911c1e1df83b914251c0e20a840f0c721752378d1f5143a28a43e58a24872f0e5c9848a1c8dcb1054209876b0dca1b5a376ca0313fe150450946e588ba00a4398875d028a116a36ec6dd0f721ecc53046dd8f0a2972362c40f08262272357c6f917ed19e63d987cb14d119ae5e0825b1aed146628c886e8cd3290c3118a3c840308042fe466789ae28ca1eec0dd0f52117c226840f0826187c32185c107ba1aba32ec6890eb2187c327942f0f4d0e6622f845d089a105420984550052051488083990bb21b5a314c99b0c46265a312c9bb071e27c22fec415081e4b721a7c41508260b3c1a745f19fba137e26f8e128bb31c2c38687f88433105420882188b6311742098455082213c427a81030ac9168e37386db13e5162e28f8fa8819b033406e8a2c81d703740758a948aa315444e1884f1375154631486270c4a29c21e8c0f907a113a62a18a5487e70cdc1f944e5921e41741e744df870a0dcc4f143f3845641cc1a943cf865e0ee41b9915487870efca1243c1882a10441df8927284a193c1108a7887530f24a1141e583c607920f4c1ad03d107465a481d083970c640e540db87a6036a1cbc56b0ef90a46378829086ff185c7fd43798dda30e21b8c27727090d5e1c48ae882e71eec0b943458b7246521a1c5cb22450c7e24a939c853711ac890406d853601b218ac07326b1037639f80dc85b7444445b42c789323bc2157c67f186d0a8e28282c4843711449034215889e48d20f4c08d26d90746350821a83970c448af41c588a2486a0d7d2852259067e23b940a82e719ec585415589024e8a096c1ad033d03d623b931e81e31a5459b40dd81ba396409680f10582480a078c12d01ea03c472c80eb02aa03741568657057249bc5a383d30e6e0ea41b440f181ba3964075812d01ea05541e980f1019a1b6c3df817308060dac0d78997066e07141568656838b396415c926f05b609244f88397141106be15e80dc82e710542088345068625449578213042a195c7e58a7482ab2a443df8a88825b0374160853501ba) (ReplayFast.packedGroup 6 0xa8619b939310a207e648787188123034411581af052a0b4c09387a908be1054209845503f226144cc899d132e1bfc94286070dae02443fc899b055a189c33a89870cb23ed2048c723132e1ea4398898d01221fb41568993130e12941d44091878a261420a84110586263c110833306de193c04883e8852b105420782bd0ff21bdc11d85d483f3103c0158017130a08144cc8989216e266c1c781f883f7049c0db81af0456034422f8415081e00ac00b801f08aa104411282050baa181c85b86d90ff21fdc0e982ad0cea17a41908211052a07ec03f90d90162163c0b6429588221054112822b081e049c0158017040a181c068845508be06bc85b87f9055a19d42f482110642175437e86d90052039c0fdcfcd00ea02d40e190750529049e0d7822b082a103c20982a10dee18fc2ea81fb250a0b4c36b875d202206bc11582a10dee1054207863f01a20ae41bc82dd082217540fd860708aa117c15286750bd20c3c1088321250a104c16986d70e621d74391827103c608040db87a9002e007c093858921b201fc09180c905c626644c6898f20aa2622171c2e3145228547a989d085c71c1c19782271092213449088890eb223743a4412786f2005c0148599016a049c073816c85bb104405b80b321b10a860d780d105721fe20dbc1af01a206dc565429585ba2a320fcc99b133a26144c489970e4a189ca1a41b7835e08ac20a840f0056005c20886f70ede17540db823b04de49341698607250a4d549348220836f1054209831906461daa0d7c0d11cb206dc15082bd01a206dc169822b1cb20e0415081d301d6117c22a8411250a07e415691df052a06ba0fcc6f7082a103c0158017074e0e943b19042836f08ac06880eb0dee117c226840f0056115420886390e0617e435581f920f21e04880934d0576260469580b3036e07bc818843f15bd07e606880eb03f200a411586f70e0617e435582e320de1cc4938844d08224f7c86c8313882202cc1898751087229047a04313882230bc3a842e381d614bc3678415002e104c00f84110eca0c8c1898b4b00fe073c790812283f303440fc422b85c608ac068844d08aa0cb41c184af077b14bc2c780ea87070b8c06884ad070607e672c82c103f10e0e35382e2865b0b8c11580d1077a1154171844d095e08ac06883830eee0cb43fc43bd8d4e0e0e3bb80ea85c7104417190d887031b74548867915110b8e171870f0c0a01f48f142e3843a08ac17186f901a2105420986d707020e0c0fc8e590eba1dda1c1d1e300fa4be21c0c22b0d8a0b8a1bcc6f10ffe39621b6c3d1069e463a1aac32921e90d3e1a78a6909d2260a1a7c34f12e215044b6434f8a8a151c524433f94e6292c2a3897285c7034407582e30d521fe2171c2e3065b034407587f50a6d0b8e06880eb0fee0b043fd422b84561f0c11580d106920cfc3db82d785820df2115c0d106920cfc22f845507ce1ecc115832d06fa0ccc1df82e30c9e4b4c33a834f083250ec48189051242414c3c587230e520b5c3e089e70cee3f244d6434f877e0ccc3d98a3916f2240c490878b0eae1c8c33b82d7136a27b41c08b24865b034422a845f20ee0b8e30482190bfd08ae19f80d106920f9c3d98e590a6e1fe20dbc1b7087610e467f41b799ea10fc7c040d181a2117c1aa844d036e190c20784110456182415a855125d508ae068835501a5070e2078411159d06de20781c3036e234c35741b783861f6472c81b701a20d541f387cd067d070e0db83e101a20d54386844d082a104c22a84af0de239640e1822b0d5e1dac1f3810f094a3d141b68fdd0f8108ae22a8355089a12bc10ec40f0822491462141c38e1a1cac16b80d113da10640e189e6836f1c3439582d701a20d5410e81b713da279420c89e705c61f6c1158e5885c71abc20788d285af10542098774845727c43e589ea843b034419f81c385a61aba0dbc2d70e5603441aa845d002e00a416986af07ce0df43ed8dc31cb21f2c0878fdb03a606dc5a281c307360e9c0a380e908de34aa0e1c45f089a0ae43238780836f03441aa841121b2034e122860881a31e8c20a8413036e0b5c0e1821d069e03440698a3f0dfa40fc1d740d381a20d3c1b58355036e070c10e91fb081e104c5ee80d301922cec52140d386aa06dc0e1821d23f60d3c1b580d101a60cb4910890f20ba447c910890511922f7406482e303c6105420784110456175437e89d31f960aa4303422b882a104c30f85c107ba08ac81f872713f9034e20a840f145a285437e922105c62f7448281e3019223241ee85d481a30d3c1b58355036e070c10e91fb01a2034c51440d1836e0d540e1821d069e0e0c1b591fb01a60c9c1b580d112aa0ef4444886306f10ef688f83e913be0ef44bd8557150d034619380d10a4a13121c1c36b23f62a34069c0d317b90d3e1aa81b7038608748fd80cd07062a34516834f06da3f745084383843a47ec1c18a29070a14aa1c4c40f082640e21a9c41106a50e0e06682d70be20d3e208834f1e8a163c2088f411e8e10ec66d8bdd015605ac6bf43539e8a0d3e21c8f4085bb29fc31389be843b1f9406e8a8d065a087450882b9057a270c6968382843b1f9406e841508261cdc81f8a8b1e76406c37e853f12fe294c45e8a42838706dc1aa844d08aa12bc9018e59100208745428a65094a0d4c0e1421d86aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f8420141b78446290c2908a648223117401481c702823f4c00b81cd01c6074c3f086d5022211740148141089a14cc5218a1114ca25fc84289f4824f117c22682c1036d03ae01280eb024e1fcc04841b785721922093c02501d6113422a809100461fc425740e78e7a0b4c48440d1802e00a4071402581220754377877d036e396401286ef0e16008c20a84130e420c2c3b2877701ce12b42fb80d081cf00a40db91b5216a005c20a80250e16104c377872106161d943bb80e71cb20834110845d024e25e4148827b028a314a0dbc0250e1606da100c0af1b4d00960128ff90456008a012c023014e02dc1108c5d041a005c0148311061a0d041a6822b0f0200941de80e1040108ae22684550fd21f9c25740258442317472c822b072e17dc012422b84421e0472c8029069a0d0400b80e70046029c05b80b518ba083422f8455082212b42c18127235e30ec2f684e10cde49ac3c48e628443008c22f8455044212b404886ef0fd2396429a822b17ee09f4187830d068e0d2c09385ed0c7e19bc16180a7053d09f611087a7012108ae11080910fd24c02110c02308aa4a3a106c2d10e6207e2100c45d082611540148411028a24b42b284f9069e3d240fd8e7502a638ba0fdc15f029a388202dcd5b1b4a016c6c941f98e161bbc48441b7882a104c169876a835f484c536410f9166035645487d481a3043c068837c8047008c059820c80bf117422a87910abd009672c8349021e1ee43de82d707cd008e048870b08ba1054209802900be1bbc01187d70fd2201c36b8731028a117422a841121b216c405181b680470b4c012809100be1bbc011870b082a104c36b8bf70e6203540fd81af03f20aec1d541fb92f209bc14841f99cb202440d78535024d06be0ea809081ab024402f86ef17ee0094011845f082a115420880d5068e0ab416082bd0572100c33a8291063624d206ac02908ba017c048870b0dde105420986d70e6205145fb80251cb2008c00b801f01aa24cc29a80e109c2049c4bc81af0bf601fa0d7c44d08224f7c3a88439087e328a093c37d07ce1eec1a440d580be009404886ef00460d4c15d8360804b0b4c048805f0dde008c385845f08ba113420a80170826009422a802908221b5c3b191250e620514499853501c2049c27084391c3239440ad8e3a80bf024438580d500be03ac06683d3068e0b4c1608bfd0805017e06a845f08ba1134208869d0c92190c12c85ad035e14ec25f841b00be10440dec0a921b106be208809101aa436400b801f213e01fc38d871f00461c2c20a840f082600a426b80e902460c6436b80a902e3117c22684551a5644040b640d580460354048870b082a104c208871f0e36070c86c80a3035e02a435482d323c61b5c0b8903f037a07ec0fc8439185e3b4c0b18f4083f71174207801708aa00a42c282df2022422a0fcc41121b202442cc8741022e4a5c22e802902821d420ded36108ba1154208855f06da1ff20d1ca2d072227920b8c4110046024422f845d089a103c00b8029028a1cf43ef87dd0f221e3c29c81a3202203a40b881270cfe46420dbc55f231e068c1a741af86d6024401180d50822436405190f9081e4bbc0e1871b0e16105420984550d5209141fd82d323c60ed41d786d726c20a941378399207e0d6c48089790c0617a41908211034206f48c7833f0b5e18a475983550302258a06ac091082a104c06e80eb019a0f4c1a3840305720a441d982b70de640fa011c41100464362068c7bd0691008e048870b059e1054209802301a21dac8da40d1804602a406a80910dea0d0420784130e42070c3d483fb0d52478c12288fb08ba113429d80910e160b3c20a84130dea1b5c22f845522020dac3918d2b1e4225e415b837d07ce1544311839d132a281451c83cf111e4a72011c0a901aa024437a8341003e40f436a91d7022e037c01181af01a2080415b837d071614aa068c0a901221b5400f80d50dea0d0481e91d7035e1c8435487a90386045c01182390e160b3c20a84130dae1c8c01581ab058616b42f69269036e15ac3ef81fb03f226ec4e489b7135203441e141fb88222a545428a2d14f20f0432a919083f30e4c29541b781221b5400f80a90dea0d0481e91d7035e1c84354811700461054209845d00521ff481f8145062506be04886f506821c8438582cf0dc9035604886f5068203540d7903d20c224fa0d7c0910e160b3c22f844d0ec6192c2fb864881ab02a4048870b059e105420986f50dae117c22e844d081e005c00f8455035e1d8c88083a3073a09f4066873d09ce1f7c3ee87910f2614e432185fb00fe23ec08b81a50b22088c06a41af8e160b3c20a84130dea1b5c1a0844d24560dfc3904091835e1aa40484127a25e3d12068c41126d24642048c1af05a61134093845f012219243b381b7250a1db4208824505ba2d2c0588b6681230b4c09381af0f5208ac06884150826104414a809103f61bfc2fe92850c0e078c36b872305421fe416187310442193c171833703f241744289393065a0c0c518874516c90cb619b93930606247a171ca91145226fc506870706de1e2c8578b64854308ac04881fb0dfe0b4c20a841301a206bc14a92850dae1c8c2fe81e30c0e1ea422f8017003e11540148411055a19d42f483210422008c03f82a114fa2a444ef89550cb20ea403b843919ed) (ReplayFast.packedGroup 6 0x24406989b280bf103c2268455095e008c7af80d108224bbc01280990f52104c02f80db147a297436f8b79120a424406e8a4f09ea4bf42d8811101da25443ed8339036a41ea06ec0230962148426140db881e113422a84af00463d7c02f80d1043a026460d8767019a104497780250f52129451b86df048a42dc4c981e3045903462268025004611742078533036e3da2048c0232529017e53f84a514c100ae0c08650804b008c20780250122087460d802b0826103c06884dd0192017c0128517004602643d48017003e2424391875d01ba039c06d8a85149e044c03f899711f627c437380f282272a1403a802301321ea42fd807d14fe071c4a840e78046026401280d112121d7422e844d0a71036e01280d11212008c04c875d0056104c20784dd00be005c01480db0bf601f4070833d03fa40f42f780230f0a026206dc02b004a034448480dd004602643ae87230826103c26e80c900be01d428b8017003e01fc08e88fb022e039c08980db064a08440b88a8d13ea266c370907482e3008c04c87a90b4605c40d1899901e70ca41c880f28347008c04c87a907222f720b8c9f307e62622089c0230132105420784130ff240fc1d7811309be3cda089c02301321ea454689f5145a415450840e78046026422f840f08aa104443887df0bda19bc0b880e714a62a540898a7881cf1b9c07341718046103c20889ef13d227dc089c4290caa3d6a073c02301321ea407380f3070a068a079c75325ae0baa073c3270652263a015c0250122008c04c845f2302070c068840f08aa306c60c8f5f12121d742a8802b0cfe3dbc069c2a5120100ae01280d10046103c60c8c1b1212037402f84111eaa007c20980d30056005c527842914ea17d403f88fb041606bc78140dd804602642098455082213c427a81030f2243ba068c05f0dfa1bcc06940cd80464842048c0230132113422a895e80bf00940118099081e1154208909b17190096011845f089a103c20987770712135c32186f31eda182415a85508047103c209802501a203340e98091004605c42c7905b03a6117c02f80dd012217d422a802501a203340b887df0cde008c2c785890b2a039c051841103ca0f9c1a486551f123ecc7718fad1c0e10a4215881681bb017c226845f01ce00940e9864301a20334207841308aa1044048802302e217d43ef85890b1e1c6c33792eb09e2135c0f283e7056e0d2432a862305563e2202fc1d302e2079c01280d1019a02443ef80dd03a6039c3d4805f00460d240e083e7056e128c2c4872507522a1c0f5405f80be0094226845f01ce074c321840f002e007c208807f25d503760e98171004a034406680910fbe03740ba805f0e36113422f80e703a6190c22e840f0826115407984e30ad23ec42a38a45039a135a079c02501a20334048871b081e104c20880230b12163c278866681bb009406880cd01ce104c20880dd01e6008c2c484f10832292a079c0dd097e009422e844d0a6603440e980cd0ffa017c048871b08be039c32185d9082610447d58c6512121e442788a530a3e292206ec1d302e2138c25f817500be009406880cd0122113422f80e703a6190c22e84550fbe15a47d885470691017e0e9817101a2037401280cd0122017c38f81cf26fa008a02fc0dd03ce104401280d1019a024420992fd0e36074c2ec80e70f520c6407c890901e629c452589731472017c3ef81130691017e0738a391496009453880d1019a11742268a5700be14cc2a1858a83cf009406880cd01221c6c22e844d081e104c26b81cd0a7103ce01281d3083219a206ec1d3004a034406680910e361764209841101ba13c427a831912121e443fe85890045037607381d3004a154406880cd01221c6c3d480dd145a266c4ac8a71065e16bc0798227109a22240f381b907dd079e20a8413077e0ee42f98a9481e700944cd8213054a278206ec0e703a6009406e80f30c5216bc31181d301a2289407380250aa203343d482a513ba084c1dd81b9209d03ce07381d3004a1544525870901e6079c15289d883cf009406880cd01221c6c0e985d901ce29b44ca8a1f05a6242422a8411050a24040f3865914e61f7c0b841e79f1231a421d908e83cb039c51d841914d5074e01280d107d9039e07385f70121039e073802501a2033422a83892136008a0e6c58f0045039e01280d1019a117c20984550822008c04885ed02e21f7c2c4866f09e2039c5298a79150a2a5432a853081cf008c04885ed08aa009406880cd02e21f7c2ca858921361c6c25185d90f52039c16889090e46074c0e68a1514760f0c52241cd88261044278802501a203343d481cd14f6288452683bf124e044c4ba81e50cb2276a0f2c0d11442005c0148a87129e038c0dc9022839b104c20884f1004a034406687a9039a285c1e18a54839b10440e641d3882610442788a3d149e29d40e6c4290a4a3e0a073c45f0122009406880cd02e21f7c38d85d908ba039a0e3c6db1219034616080d102e3113422a84af0045044620984110aba13c2068c0d110e20242075c791212d03764a886231299034604880eb002e00a43f081e7004a03ac38687e101ba0b4c08880d107f2258401140d187f20ae44e18127057a266c0f282ad13c2290c22e844d12b2034419a82f91096414c25a89f50dea242429d928d02e1044608883d3068e)) (q (ReplayFast.packedGroup 6 0x10f48558ca7038e057c03e437d820e37021bcd0ab1cc10cfe21e833e86db4e6c6ee43538c2645fa19fc0a919c90ce680588e5246e3fda19ac57f1f710cb68d88dea864f34242438c9a81a737ac2438f6e80cb0274069832d067e0ce419e835300ca066e6d4860f064d01960a78d4b1ae60d24142849d0a1e0de486984510f2a02345ce869706aa4f040238245250a24041b68671050648048a1841f07f601942f6913d066a1fe425b819b0742148a1bcc47d1b5e0dbe12f860f069d0db61228697058619c41ff83f50bc64804032832486c314ac6d7868303f10d5621c8d8886a70cfc19c832d1ae62ec46d6434f8d061d1c9c1935286934c847f4433f865a3484051832d27810cf61968da68673034c1968daa866f2f3c29541f983f24d4a19ac5b7173a128c115849d0c36438401491dc865f133496d913c865b02a421c821d087a33945e7809d02ce01f2193c47d081213f491e92aa8643030418cc6b704f50c4e24e92d521bd0c3e89e8a012862174a069c30f087246c4069430fa78210e48df93c4860702a46d3422388723da210ec43d1a0508268d88d8883fb12749699003045107ce48c841f0b8e16dc264852d05c5027604e8ed283cf11c413988370ba2132492e864b0ec203820d7c26f23b5027610e8209013a44ec0fe93cb1dba039e0b78ebc813b039c10e81e704121a5c05191b11dc20914942804708fa10245ce86b5035e07cc0448823103621140fe84711232107c2d684c9227a3acc6e88061013a38ac00681d91cea200c1ae80bb24e1027635a809d1d7907f676e816b1c5506be8d886b508fa10248558eb3006e4a1c40d8dd100c23b740ec860f100621bc27d80bb0812209c805886f245a095427f817506a20c0a073c21d03fa06bc25180e70412088c6e8830b97363b8a181c1471ce90be65cd8eb883fb06bc25180e703fa02e2178c70f0e1618120f9c037006a388a00bc01703e5019600b806485d7005c31a42e3802e2ffa16ec01722b9087e00b821e85af005c91c42d1802e0e52167c01720090ade00b91ca8563005c5a142ab802e0ac2150c01710fd0a5600b89bc81af005c06b4291802e4caa13ec0170e5d09ee00b91ec845b005c8f0422b802e3ff2114c01708cd00b600b802c844f056473a4223a3623b82110c8e911ce1b0a10ec4391d89086612e92e684272ea4776421184e6171417f8beb041b49f48e2420b84b64532104c1fd1abd074e307825b03a507f605481e683f322bc0f5d0b9165d079e0d78cba83cb1a748c041d3908e4b7a0e6c26b04d2355a0e4c70f2291071e13a912a8223184c35084a126464b4c2ee8110838746fc77041c184b603ca0dbc25b25bd06d613c9256835f10f476941a3833a43f20b8c04b08f609e43508a67047609fc8f941278a0a132425e411d8a0649da089c6830e8e15e487184a68223005c30984a1010611dc604918881e70a34836914c81cf028c65c8cc281c3082410381dd0e021b5a06ec0170182014401640db8e020cf417a40d1819e339204cc56b08ee1db42dd861f10861a8c5eb8098813b38ac96f8eb281331734889853881231c04838407d96d2336a02fc0b11b4d00a637e911a804b28ac0408509002e030402491ef02821adc0d48c3b01f204048d682f101c1008e00b85090182471435b90e908f201248f68539013a15540e48c3b269e06a200fc47712ce235200bc01700461aa404c401780be008c04c840f002e163c2ca8f691d8a02c406e4017804a005c00f80d0804b008c02f8029081e009403e809101a702a46c440cf814637aa066c15d1c8902462078023039e3b1404c87e9012202ae0b28f6881231174226853a80fb103c01181cf1d8a026406681210b1e02ac7b44029881e008c02f8025013200a40e78ec500fa3d7c2c78f6901220484055c023081e005c0b28167029e362479b8e9123d211ba048c40f004602aa03ec40f0046017c01481cf1d8a034c01280990f52128c066807d0c0e18240488a3d14fe293c36f8b790962241484880cf0985024620780230946033460c8c1b0132104c05480e7012219fc0e18767024e425c06d87910ff1039e20780231b12073c7628c191836026420a84130bc6039c3b580ed82c63cda073c023081e306460d809908be117422a80db0f2a434c11487f881b7073c22e844d0a761662014c017003e00a425180d08053009402f80d3081e008c04c87a91ebe163c2ca8f691d8a00a44a38955128a12c436f8b79120a4244067c161098d00a6207841100463d5402f80991ebe16247b584850b1e3da427e802501a6033c2b587a9080a00a451f8a33067210a438c8a3b1216228447b844100ee264410c85ef0c9e28e431086848053008c20784111eaa017c04c8f5f0b2a3b142c78f69004a034c067802914a212c42148a7701b63394055c0ab01bb05946c440db804602643d48077020e266410c85ef0c9e29bc37484c7117223dc34340298046103c02f80991ebe165476280250f52005c0148b7912162284220810701c63912067c02301321ea451e8a7f149e254436f8b790962241484880cf098d034e208802300be026400b8413003e13c497e858901a3479c066405f81a2113422a84af043a008c04c845d082a103c2098c1b1ebe1d9c3b581c31e6e017c0fc87d7041a1fac3ae85b10abe3da47b5856d0dda297450e867f06de) (q (ReplayFast.packedGroup 6 0x405485f8bf480db0a6424e869700da08ec8be83f707e207240d1421d81862cb496d8c7a82032604174913881f31ea42cf40178c2611dc042850921d2030411482cf0d6e06a408080f9049e303400b82a1238a224a0c7c9a5165a4b6c2df4171843a109c0d68170823b06442009111023a2244716818f0e3e49a412985e305bd0d4e23b868d06a510162b68526843b109c04e81dd087a0872201cc8919020c0464543ff899220da1fac01325e90fce64680a31a4d0e8e1d18e0087df34241f6c0a31c0d0e4666f80a31bc9019621e806483cb164c0f240d18cfe1a046dc4065884e034403281dd043b02cc64340d18872034410e8f0307220fa60b28f24879f057471b439182ba42ac71b421d81a20872196cb9b1e550876213809d087a07a60598cce81a3034419683cf043a059401b825d03d204dc030847d0112340c411881b103a317c8d8824511da23cc413889f115e3eac7f4922d25560ea414281751f523ebc35483911f5a3fdc998867f0c1a16b42b591430c0643cc6a1421d843a0974213809d087a01841f49313236203cc684925704ee0fae0b7852a87d300dc044881b104e48b40ba88231016018423e8409016607643078803257221bc05d8351026a13ec0a38cb4843b109c04e80b304390f9e2b684fd071d0f762bc83d58d063aaa1e7c43d01a23da4213832719c90f1649d86728783045c03f432d81a210f4213832d0746044605281108747028c681432d9c02109c64d8327816604460b2809c81a3097406840d396fa3cf2068c3c1173a109c04e80370112206c41380d10c3e034c03081e902964aac08883a32362170c5aa8d05239e32d2088c111236203cc684411181e63dba069cb9d01a60444196843d1935034e25180d323620c9a068c037084e0274044881d115e206c4138b9d08fa03441e281e9255648b40ba83cf07aa341468388910752342a1eac6971fd20a142388245008e42ac48c841f250a171c264913d22060f5424e879b0ce90f56955815d1cbd0f3e01b80891036209c9168175255607a40688471103a22bc41188ed08fa102421383d51a12341c998856b079d0f5648c85ad07aa0f741f383e91f6a05547db43e987523fdc7dc43e79232011c238841f099244f42db85c7048a1aa42c2875d0f224eec2b183ff07ea270496643dd9f623fdc7d943c5884e02745ce83c508fa00dc0448823108a207445783dd087a42ac86143dd88e201d40518047215624641838b97083e37042d685c70b6e0ea426491131c1244f4881875d0f1e1cf40a48dc906ba4b7c29543c5806e022441188ed09460f14193c43d064d0f1603a80a312320c1c6028e0681a300dc044881b104e03440a5922d1d2205d487480cc81a310f406843c1878210f41e29267275a46c465383d182d214aa1e0c3c104ba10f41e290ab00c200dc23e8409084e022440d8827245a05d41e883dd0166341c6538d0b0d063aac2b98d050a0644d407f8141001a32d21eec3d1006e022440e88af07ba15ac25380b3167d0f7623880b31a0e0f3c68443d598ce3fdc63743d182ea42ac23882d508021aa42c980b32222329c0a88cb50a1240ac60385390026031c3989150879f00dc044882311da20945b0862f09f61cfc29c43c5887a02cc8ad41e58b861a8416a8401266e0794888925c8787055c6e343c1887a029485d43bf9f5a15b47d943bd8a7a27e21dcc75b0ff10eae38084da87531a0c9c443a78c1e146481b43a39ed63db423b82b70743052c748439da4b6301a1ccc683072f15cc7554391893a1a4c3ca89010ce20e442eb842d0ad10e561a880bb238d0e46227850b227a450a1c7c4730b862f9c8cf841c83bb077423c93df084e02b40438064871746ec7b643898a2205121b0cb9919250cfe056809c807700ec92c433d8a1203048d990e8845b1db45eb85808447133411641dd810e109c0568170833712740ee417180ca02740b88223067a0cfc0cd838885bf1a647ec419b808a11f45ce82410b9646c48a1844b089e11441788697014618246908361115a4d4c6d5819b0d0636bc8698d150f2a1c7c93482df25990d8623e882725563fa46d482851b56434c924836087130194111835486ff023405c433f80ca4f04111c0a921d64f1a104c4391d090776286861b045105c6032809d041205c40ee8d211b4e36b42bd837e83bb027487581dd044615ec19f837f98024cc219fc0a9087247c20eec0a9087210f464a4171841201940b881dd1b56128c8d880b883bb01940b881dd0872363a0eec065041205c42e28b85048209cc0d5c6a1035608bc0ee893482e343ac21e8171015210e467442098142128c2438dac83e711ec23a8f7480cb0274032833f06fe082421c8b9d1ae607cc5bf8d891a4211c403083891b524aac9298829087a1a0c42a8c871b5e011c8a1841f0b6e171c2649113227a440c3c7875d0e7a0d440ec825f25710e26030847116fe11f4204843d190e011c8559143083e34d42e384c9001a08b46a541f3973a020c2508b7f1b1211c421e8c87008e07ca104c4391b5610f41044383814634821bfc33f013a0e0c1bf438584be4da21c1cdad1ae62ec46d684a3025a34821bfc33f1b56019419f84391b5a0dfc6b980611b1208249d681c116d10e066a990e91a7908261048c8686ff0cfc2518dad090e348219fc065013a10e419f80a9009a) (ReplayFast.packedGroup 6 0x32c11281dd0585032e12e81d90066419c0f6943301960cac077880e859f0b3c09583ae859f04ac6cf83d9059e0fac16a82770d16126430985e1135e41f496988a522ae3104968801b0032474c4678fc507ee2aa43018607017218f41a082c7075a254c3cd836885d71ea42cb42cf82563d14133868b0932184c2f089af20fa4b4c85482d51fba0aa445291571882180c30391d3119e46d41a3801905d62aa43208ac8852301941f58cee82570fac032812b052233ba095c12b08de0a461c785e10932187c421907d0d16184c4d7829100322292095c38f059e019434584770c2625f49778be70b86499c207812b1e810b3e167838e8523184c34592d308ee08a4148923f06a50b3e56c897d059e10fc8549409050a4dbc872881b104e4d2c1e18de0859f12643488ad908ee0a6416780a5201a49041ef81a502064c0a1c7c3eb071e333c1c780651e1e0e3c21f94091e050e3e1f584ad071e340a167c69109320b3a1c7c4ad071e10fca048f68859f0a64167900d0ab64902262c34b094912f60ac8cb4895b0fac1c784bd095a1264309869125a6187c42190a90bc22294620829725a2003c8e98fc50c0e46d41a6816b02b2329c9858cb4897b12b41c78499098a15b427e85e120fa1e1c23f825d21ca206c45384bc898b0e3c24c86130d224b4c30f8843215250242f0829720fa10fc8ab92d11f8a180c7b5879b09d6425a261c4e30a9112c62bd8d5e895b12b42588768897b152425ac4e322ad12c6a04838e895b0fac64344a584ee4c621c7c0651f060fac0328d95071e01940ac8e9a871f43641c74485887e33c21c7c38f00ca3d5423982b71f090e3e0328f8300ca0e3c9778ce0871f13f42b68691006e184c12e80891042401c1c7447d806a38ca237c0651b29119e2bd8e0088bf05346a543eba54a0faa22ec0b31ba1115602182c0889b010c90082c0888311cc0b8914287d70fac1d7442998764e521f5c0a900ca02cc345861307d62df404e8f8302ca36521f5c0b300ca02748d88f4102c630bc6c243c5878a35bc1308ef6878b09749b243af80ca3df210ac613093a085411442dd85ba0c920c7c35d075d02ee2258457238a190a032c065036a02a41e24065802e367c3488065017608ec63e85c505f646d47a840bb80ca02ec00b8f4500ca184c533847717bd02ee8b4844c80cb005c6cf86130d2201945be827724ae005c21383eb0176115440d8827113e063c21443c5802e11020c7c6130d222df413b9257091201849168fe902ea0a1441a818f093a143c1e2418f80c2005c213818e88ab0d6c758842d82ca3c72215c81b27150fae309869100ca2df405d83eb002e3b5c0a58e9e8177019413b92570899019605d806488534e5c21540bb8176005c88b8f448177005c6cf84770852142416780171bf202ec21480171e8a058c5f78eb124ce43a41338ec302ea2d6c973440f8a12108400991c4831f103c76a91d1231d02ee23b84290a120b3c00b8f45265a063c00b81690176206c22a40bb80c2005c2048827245a05d4874902b085a38d405d940c88ab11547f28e5288ab4b9c00b86531e01113600b80b308834ac4976442d806e00d471a4429802e10a474e442ba1f237a2214c0171e8a055c03244198336425c8b5441588ee0bdc38087730a75104e05d927288230a04420410983020422207cec323a23d8a0fec19b03f90fae0ac81651ce90d6e01b938a86ab1e6c3c7859a85830214060802c85431f64949418f802e37e20b8c085241208a2032cd9f002f10f40c78065002e44ec681817100ca063c15093cb07d50a8600b817102d6329a11ec167013908ae11d869722fa07761fc80b8831f10f400b915a81db029464d401781da019421380b3013a005c9e58fe102e103b6213822b02e210e407681ad002e2c9c0b8843900ca08e40ee826f134a0ba42dc85c914be05947909033004e045c0c780c3183606ae3b286d7064a0d6c1d9418f9f4230748c583590479005e0b88427002e02cc080cfe10139033e5cd8f6e802f019411c801702e209bc067818f2276172c8a18beb0166113c41c8141020205d4414922c831f109c115817108720332067c065014605c421380cf227602cc04e815d1a99033e21c80ce82330a84074410182e211f420492231071005e0b88065084e210c00b823903560464080818e8357019408c913b002e05c47d5816b1cc10466160801780ca09cc11c80170c9e109c2e281aa802f210c0b88065084e005c21c835502323db4080c2390166134404e810102c63d2a08cc4390472210c2138119031f08ac0d681651d8239e463a818e86ab109c1158843002e05c4193c15d1cc1046608c8f74820309bc08042c188723db200bc065226e01940b88427002e0c9c1aa80b3013a058c21c8c2505823cf21aac01702e2109c21c8e4d0166057404e4327802e05c42138439064e3dda104c16502ba39aa00bc06504e605c421386130d220d54420840f0166027400b816302960822207c0650c2609cc348884102e2109c059809d02c6057421c8e3886ab1a44032823902e202cc1aa8237042308445f2435582e202cc21c8eac858309cc3bc82e9076a0b0477c422b8166027208cc16f02ca05ac0ac8f4b013a392c08c8e96802f184c23b822b002d046608c8c0c84a711dc4b3417182e2019489d81dd06a9068e14b82930342)))) (q (q (ReplayFast.packedGroup 6 0x13f424781d90c220a3412d885a80c7018c0b78cfc80c700f4031816f075d018e0b78fa2807f061c203810f007a00fc6428da11a3e36941658da2807f00f43d482dd021e061c199803f1a022e4464c403f830e043c01e82770f520b741998063080e00fc62680331bf900fe01e82770f520b74199806306b600fc1d7cc271bf50c06979935b157d00fe01e82770f520b74199806306b600fc180842a875746948c9435b880e31540198dfe8667101c7918ccd1e3e376c78e82cb891613f4308923d22e5061e08787a905ba00f41d5410f8f520b7401e818707c20fe4165833306b61a04240843f177631fc6458c89094e1d2c3c4810e85970b2c99a83cd0d02129c45988a9075e0f4c6bd8d8b1b1a1d2c7df43d9887e321a1adc4810d021ea421f8bbb094e22bc40e92c325cd0cce199843f0433337c0b78d0e830f061c3d482dd051e1a04240835b043210fc5dd84a7080622b210cc4810d021ea421f8bbb094e22bc40e821886b71a04203843f19a6334430883bc866710fc646428f807a46320c3c0170f520b7401e82cb266a0d6c1e68681094e22bc45988ad118a22a441388a7075e0f4c6bd8d8b190234745b88d8d16da1d2c27e80590f121fbc20287d30faa4b942a48187030a23f4199828f11850f4e25388af103a00dc9b78088879b3cf47bb816f1b210d6e01e933505960f3425388ad104e0d6c6408d1d1b220e9602c828d25c90d6e01e87a905ba0b2c99a83cd094e22bc40e88ad104e0d6c1d243cd84ee00f43d482dd0d0231a46118df119d63644785858d006609744d387bb138d0f066b8816f1e390ebe77a8f0502de35b21d5cd8719c63c046f48c271ecd0e967858dd922e633221bdc8371a5e1cb48b2437786f62b1c1bb8acc86f70e341bd8aea86a72bec1bb8af686834f9c19f83410f9e1ef45914341867e4f9c58487b516090b7617f82730b8a08ec16bc1891ea10b2e2bc85731ee507760ee9025010a08a2032c44b280900f61e9803d0c26019423b8a66843b4a2c10e42b186d619aa157c2cb1df10a8624b82dc85271f1c1d740298e2200a20e5c497039507ce23c81f281bb021406e408f8a2e023a13fc481055d08fe04282d68197123c800406580ca032c01e85c50d1609cc17f8ac10fb60ab492040cb807a09cc2e28ac100ca0bfc63e83a50562202405983d880cb0f4c01e861f00ca0a841e685c50d16032c120809b05fe09cc11f876f222a01141618c7d0c121c7c36a83c124d108fe065803d0b8a0904139868b05fe18240c4d1b51ff208fc10340cb807a171413f868b0c3e019415083cd0c2609cc53382ff18fa08ec560927d08ee0d4c161809b01960a4c7a891b506821dbc19288d903120eac1ed43d9807a08ec13985c51582032c17f88d900ca0a8413f861314ce11dc1ed8beb0d1649f40a283ab875605bc1ec43db9efe12147ab43d982b6351a1e9d16900790f364218c2a875735f474381591e8503661fa80d907550da604e8ed0854300f430f83cd169a12642f0907d0e561a2c30989af25a617142de82a103961e541078601236a1bbc97b8b590dad0a8634584990c2617844d7907d25a6171485485bd25260a8445d87db0cda0da411f820f09da43fa1e6c2ff007901ae03583cd07a64d1c76c43b985c237b476481771d290b860848dcf02f2371a16ec4ef2629080e58a83b9162d07de17081f704060b72035c06b0ae23b6a1e9c5770ade3b5a1e6c57f175215cc77343c396322c5c3d88afc87731eac58c43b1971e0ec458d87cd16010ec63e387c50f7e2bfa1d7c7ad0f8a2c0a14ec19705390e3e3888b92868f03041a343758772460c3fc436990021e3c8c1435787be0f6c33a435385860a6405c43479526050219fd3e7203e2c543db8afc85631a4414b92410f2e417a109c52b04262b241ab8af306ea2be20b9cb07161e2c840b987bf16190836106864481971a4414b80ca84270f845768ac8836b0304027941301d104ae2ba8cbc819749041e982c280d701ac109403d807a0ebc06581b502550a460fe830d079a41241da41fd87660ec419d9048836b0b54158412b81960b5423d827922d631c437b8691010246e424c861302560a4419f81fc8257032c16a812a807b0fac1a3806519de00f4065834700ca184c3458411015a1d5413c81b5013a28ac21f8e4102923a321a3c0cb0c3e210c01e82b1810211ec8dc84990562184c348827918e24b4c9f091250bce501a0eec73b06c500f6065861f10860774140803d08f6184c040849d0452142c34592d308310cfe2f3866f0ab210ba01ec0cb03ba313c140927508f60fac032834717760cfc6788cf3194613f492b916b18e233842d6873f00790d1e06581dd0502019419f835324ae0d1a1a9c33f01960774032828124ae49d4056809d087e0584720433f81960774148c08108f646e424c8c4f0c261a442f0940683bb0774148806503ba032c19f81b5068f10fc7ab433f819601940ee8f4102ce0cfa07bcfdd01ee0d8a167d0cd0ada3a2a10ac57b1fd90776065861f108604ae04084990c261a44969847b04f246e45e8827d0c8e1bdc3bf8215014202b405e90c7001e04ac28a84b91df904ae37b849925a62a4c2d28a47135e23642918103027d03be1ef9292819704ac1678f1a80670dac02c803303b2097487288231036207c7f3884510062064142828b050e) (ReplayFast.packedGroup 6 0x167c01e89cd02923a82125c18108522ae2097c217005e092c7a281671f29043e3d4810f16320f84849812f07624474161424b84ee00fc3d48217005e00f4125826708f602a493a86d3051e02843d4859d0aee1e241518dfb19fa39540c0828d020e2ae45738a8715610a8e308848b080e13f422488cd02c215340c08dbe84cf092c01f87a90b3a085c017803d0546099c16584871b3e15dc3d4803d02ca3dfc17087a5025e4ed2170c27715ba097478e823702ba3952165c5770916101c30882cb1b42347c27e8181224d0b2e16582e1172210b2170c1651bf50b2e0ae8165046e3952133c03d04cd0a8e3c482679f4605946d2424b842e00bc7b0824b24ea0584721424b9ec205946c34217807e00bc76a4187979a30f20bed4390f3e1cd4114417988ee00e497382590c8a2f449d540d38b3e099a017c02f014200fc0bc821701a600bc16587a9007a061a017c0d3042e05f423b8573007e1ea401e824b04f21b4c7328279145602a423f85730676129c45788ad112a209c01782a305c2057c6e242e1922e057c65642a39bca245c66f402f84f2071c01782a28497034c10b817d02f200fc3d4803d0496061e3c4859f030d0b4668d914d1ad5061e2b987a9030d092e23f85731ace349c2539253030222bc45a80570002016444a883f191a092c6c183e3037e057c0a681051a7a0e046a98043228e30ec99280c105930b4496791a0849709dc15140d3807a00fc0bc82170f52034c2cf824a81a700f401f857302f205f40698789042e11dc3d482e104f20b22170c78908fe15cc3d48d1d1ab206041708d7b07c6043c199902d248e2ad2199cabb08522c22170cb7d0c160a349a28ae2842f05f40bc803f007a1a0410b80d28597023401e843f07e5085e01e821701521ea421f8b3e84cf11dc2544217807a1a046d640d39b223b3413c8a2b1c9a005c0a48f5b1d32142486380a1028205141eb81a9018a057c22c80d282fb05e401f87a9007a167410b817d0ae61ea4133833c849715cc3d48267059505f62b987a902fa092c133c789030d092e1b9824b01520b8421f8266849711fc2b984a7115a209c52d8db51a4e0ccc1de818125b209dc1258ad686e7359c054833a82fb15cc3d4817d0f122c643d291750f3e0f7c39a8ab702860ee210bc03f02f200f410b433d814236b2165c0a11b21085e340817d0d021ea410b868105960b8621f82e101520cce6da81671b050b8666f81671a1d0b2e21f8267015236b2133cc8d1a1e49d40b08cac842f359c054826682fb36447bb8ecd02ce058479e92751c9905e601f8179042e05f4165808d08fe15cc01e80a305c2121c1c984a70666058c19e843f19b10cf624d806f0f1211fc2b9839085c311fc19d833302c60cf2165c17d042e05e423f8573007e1ea401e83730f12121c1c984a7115a229c17083af00de126c16583870cc90ebe0b18f3485c311dc17043938f1211fc2b9809d00de126c2538391915a0b2c33288a7070f0a142eb900d258e10da1b9cecd184a058c0ae8f3d1c9a0d6e13b82ae867b10fc1c84267887e2eba10bc179007e05f410b82670f1211dc23f85730f5200f425388af103a4b9c12c82c8866709dc01c84a7115e22541514267807e05e40be82170f1211dc23f8573007e1ea401e833304ce129c45688a702ba0cf40b18de0867b1e243d48abf02c63a1471c8bf524324dca133c47f007a3aec25388af103a194c757827304c2099a199c78908ee15cc01f87a905c300f413b82c98da64dca10bc573007a085c01c847f0ae600f477184a7115e058c40e889525ce096429582a397724ea461842179d9a37c461292530002058c0ae8eab1e7a393412c82ae8363167c4e6417d82fa1a040bc803f007a3b8c7f08477007e2e743d4877904ee2df45dc810b08ca06c4122928505460aaa0d8c681051d05f63408179007e2e743d4803d1d9a05f40b18f3c82fb00f461284770ef22df45dc86170546425a0bcc573007e1ea401e859d06661e243408b19021e1e948ba902d0f3e424c097831d06360edc1ef8afb0d9a1b2c58b8ae5156e0b241b981b1201a027427c85e907ca05f40bc8b11162604c43848217100906c62b9868115f62c5c1b9878916320f7c55b873502860b84084843f036237344d08c8e867710fc6614333807e00f47d682ef82ca3b8a165c49b00de1a042b9848b0f1222cc456866511e6229c2eb8b51086e111c26142678da62b820c3c10f16320f8484992b5076100fe052803e821f2c648168afc807f02b401f810f1b3d055e177938106764f9a087c03f1b1202cc1ec406380b2070201fc03f0f520b74031810f1e3602cc6fc803d01aa0a3c0c3803d01aa3d1423b8157067a3a720f4cb6f21c9061e0c38c271949061e0b48f44821f3d7c031c03d007e1ea416e8063087e043c7d98f2701662e4464e410f887e00e401e80d50f520b742b9810f0d0207a40c38eab2175061e133852a821f02cc1474063807a00fc06a87a905ba043c01e803f01aa1ea416e80b30ae64cd47b786810f12018c0c38de12582194a0c3c0370d0215cc9b78eaa80c73bd46ec8cc90062018c253410f9bda3d247bc8f0704ce194c411880b229903563d4877916fa09dc1fc8bd3287246d40b940639d5622cc1c9838701a900fe0598187080e043c3d482dd007a00fc7a283c100c6368468f8da51b46)) (q (ReplayFast.packedGroup 6 0x18248da83cb23c90b2e3c092db0ef50b2600b8df4858b005c7aa42bd802e3e0a15cc0171f110ace16e8f0c8563120c70842a3903a22540bc4293a66242f494342918e1e10d208cc047219646ac26880c102310a3e0838e4484cf2f3460942198a120862125c5751d890876060907f043909260848092843343a410bc6b7140e3032104c24126d502fe87686b7017e06a2101c4b5287d07ee2f080e9086d075625c84bb028906c600b8f86830f1aec36441739c9e3e0c74d8c0b1e81055e00b8d94827b15d46af412fa156329a095c56d0255047e61482c681d320ac81d80e8807721540ec803b08264ae2087c67306ae412a07cc0f926ea043c8138c3522c2112c2f69142821f011c1b28423089617b486a40f980d217ec2fa813d2285036e4ea80db00fd03d626984cb05c503562388ad3144e0ff488885aa81a7178424c916d22ad02467fa8f6a80d704dc1398fcf08e617441ff91a280b716ac9d7849b25c100fe2b9861f108600bc3d4803d007e016c8d885c3025e167c0358b190f12005c04880d324ce46fc3b980b9030e035413982b905ee06c419f40d595ae3f7c1ff81d4812307ec322406b8f5200bc02d859f007a04bc01f857301221a042b980d3237e043c06a83410d660af403581d481ab1ea48da81b081a7170c30f884308e61ea470f80d306820af415c809b06f61acc8d181d50df22802069c7a91c3e170c30f884308e61c2c37791a52346096413c80f4812300f43d4802f025e170c322859f01a901ae2e8883723860244103405b8ae6187c421802f08e61ea401e805b0f121a042e1812f1632034c03582ea81a700f43d4802f025e170c2398be70c8a1184069859680b700bc01f87a9007a04bc02d811f01f205cc17540f98c6e09cc12c80ad0ae60ae419f9381036203e208fc05b007a1ea4017812f023e15cc30f884303f6055c17541fb85720f0a0eac2b11782360a08fc02f015a00fc2b9861f10861ea401e805b023e04bc087815702e714bc9d741578b8611cc5f3846101a7055c0b982b301a614ea0abc46108e61c2c92e853a821f499c13980d502ae043c0d8c7610f5207548db90b5061a0d2c1b18abd1b5a499c8d881b119be05a465641b180ee2a9403e411f80b600fc01787a9007a04bc2cb811e825f50e48498be6823f09642b980d50c6e03e2087c2b9068103e605680f59b5a46c410c90e51042401c1f38fac81ab0ae414994151601016e017847300b60bac2e1864500d714bc20e405b805e11cc3d4803d0da600fc30f884300b6458c2e1806b06820af493c80d381364972035c61f10861c2c92e93ae80b71ea48b185c30c2e19148b293ae807f15cc3d4803d04ee016c01f806b0f12167c087406b807e016c01784730f5200f413b86d30ae601ac2cf811e80d700fc02d802f0f5200f413b85730b3a296c8b1860b077a3eb201fc573007a035401784730f5209dc369859704ee170c32283f90f5200fc19f405b805e4eb40178bcf00b600bc01e86811dc601ac6da81611d1e34f2035ce8f0411016e340803d035a035401e8ee3005e11cc3d4803d04ee1b4c02d87c70f76165c1fc85730f520cfc01f8b1e80b71ea42b9859707f200bc23987a9007a09dc369833f05262c0401fc0a51ff23444262402f805e00fc3d4805b025e09e4515806b1db2395c069815f1e9101ae097805b04f228ac0548477005e00fc3d4803d01f206c40fd850927be431c81580a124e230ec1eb80f52092034c7a4885707c601ac3408ad1071a2bc20fdc279145606e40fd8f48837309e4515877916fa2ee451181fd05224f220d8c02f1ed504be0178f9700b600bc01f87a9007a04bc04280f903623d240dc8fb302c6057c69c80c1264a43a40ba8f4907c615fc00b81551b3222d441f81bf020a10fc64580a3008601a461d82c88373058c6c6412f805e00fc76f812f1e92058c0a68d4e825f016c23b803f0f521de413b8bd10589047e13b877917a211dc3d485330406428c1e1405b805e016c13c80f9023e3e7c9dc81611cad047e13c93b9025e09e49dc80a90372058408f41b9887e32aa097cf7302c2392208fc43f1a1901ae21f8d1280b700bc07c805b01f200fc3d4859d00d600bc01e8fb30d02047c7a483e315fa04bc0b38db0825f0ae41308ad6823f00f4017803f0f5201ac2ce80f91f661a0413b810f025e36c43c386810f5216740358ad714b612040aa88ad023e0ab4572865b049221bc57d851d07362c5a097c02f007e1ea4035859d01f200f47d9868104ee2b5c0ae81651cce097411b8f2e823f1ea457e83c3068206e485a8aae81f300fc0178ede80b73e7c0b28da2805f04bc10b802f007e1ea401e82671e8a0f8c02d827901f21e240508477007a09e43698a2b1e8a047c28493df218e10548158c3b272a2b541c68af4823f386c7a240f99456057c72d405b842e00bc01f812f04ce3d141f184770aee1ea401e828f0f1203e404180a30546058c02d8c85093605f414a8d33020e167c581811f156103e60178217025e00fc07c824a8547099c3a8424b807a099c7a2828f0496096413981631a3e21cc6b8424b807a099c7a2828f0f120f8c23b85770f521b4c58181630496347a147c1631b49099e3d4803d0aee099c3c4859f08ee1ea413b86d30ef22f445dc810f0a662c7c37e87bf052628bc58e426784ee00f462b82af1cb6) (q (ReplayFast.packedGroup 6 0x2941774079809e091c02780790142055a03cc111009d01de2518202809f00740278223047a04346348dad00ee145c16a82b900f206161a18451068a172c11d82f112de112c13793cb174a445409484310e02446a03cc16f1e9901de0f68f2b00ee05ac731886102b23aa203bc48300b24a1c40d8827012640641e3803104d60f747dc840118da06b428b8fb3077e13f40c281d9050e48bc03c80770d8e286c0e7894083db36b47da8e8f02d6398a09fc4a31e9e00fc7a4410d89460b5401e813f023e06c203cd0e5103e20644118845006201e40f6832b061220440b5810c827f07ec14784a3007a005c02c848305aa047c78a90e51046206c4058827012605d47878c3302b23a6c0ec92b906a2050c09f844f2832004c210411f847e047a0fdc4a3007a005c11581fb1f0d08ae147804f0062120c251860f04ca24ac142822b02de01f2147c04f051e0b540ab811f893231dc08f428f802e013c16a8d95047f1a5c24e91570bc231dc27784eb185219bc4d7879b1f8a44f4301423d803a088c0278e07002e0b54690823d1bea2e5c08fc6971882047a11ec16b1b8221840ac8dc88447013c5c241fb8d2e17842e5823b0c05013e056804e83f320dc2e89420809f013c16a814f1dc6053c0fc809c809f0b5402784a303f610f47c48203807a3e1a0fdc04d03f221647da41f991e216dc50584750102455c069819b0051013e0278e7502ce2f3c5b441f78a1e0c82027c2d5066e43ac0fb804f04c61d3c307847502ce0aec15a928511e2282c2d685c7097e18c44759007080a3b7c71582231dc507de3a781671d6648dc0e9404f847a098c3a78bcf0c3e145c251804f059e059c2cc8ee317c62b6c6208780809f11d449781671dc62f8c614401d99ca013c056801c8237018c784401d809e028476282d5009e007408d81f70a2e38520fbc11b03ee07e493a814f1d2d07e608d906283ef15ec99888ad104e0e940a78dc6823702840fb81f90236373c0318eba8237046c0fd8bd51ed907ee0fc8deb03ee01640e081611c7107de327811b03f2078c0fb867b0d0207ec13a80170c2207641d2828d1052215412b835104063d646098f5d08f6431c1c492c4840709d47b690c7028a115c289851124fa31dc84b41fb84ea37bc6f98bd50ede0bec1fd83b520924e6468884a483ef07ec6e783a5104e22b40fb41fb89024d4c4568827074a37bc5ea81611b7507e608d838b1e05046e050811a83ef12040fb411b823619fc24081fb1b9e07e46f0411b84ea046c101822580b2081612f80f2840719fc2408dcf26a6097c4578221217221546f9862f26f20fec95e411b823607ee02c828d0cfe12049728827115a07de9a98ec4823709d400b867f0902193c0408dd91b9e379c025934d26a6113c45790b9047605846dd80c1134a1adc31d85ad053e18ac9268df2803b0074672406d89fa504200ec04f015a01b47b78ec5009e02846f5801d002e0b547aa84831836183c12f834f022731047b8401d803a01b67b784a300d9007616a804f015a005c0898f6f02363d54781801d1d8a1a5c2f081f70a1e127411f91ef08a23f7433741f784e20a3c090861f0a2e306c79b874f04c631043c08a9e803b09c40258081269a114424e823b0d2e178444090dd25a600744d7866f086e072c3cd84eb24d20b9c36b411b9d8a01ce0a78e90803b143c00d801d00e644544a48145040a0f5c0fb411389464bbc05080ad1ede3dac6f582031d8901b601e8f6c809f3624112806d044a013c089811b03f60bac1a5865285d7309c6f041fb82de3bd2089c225009e128c16a82eb049e3c0c7b78f6d002e4dc4943881b103a209c4578f55022637ac0fd934a85d73dbc251824725dd0896672804f023608947818c271bd5089608d84a3259608920fdc28503f5089600b8f550236013c25182d505d600f413b8c23184237c47858ecd07f21a84019c05909060dac251803304ba07644d390e51fce0eec40d881f050a0a1c41388190586024c112943306620bb2175d3f91eda3c0c872881d115e208c405811318b20a147b781fb9ee21a5c0e48c4082631d0c098840d08161ae2027c04f1b1205bc79b411b82ca0dca08ac16f16d101b60b78cd6809f0bac25182d5022a06b405c84a305aa0bac08a811b009e364409682371b1d013e00b8d85093601bc174804f00da07ea08dc2d505d6059408ac26f0a2e0cec6ac8bd907f24cec398811502350cee19f83571b9e0cec7668b9b046e3b2a19dcdcf090632dc01884a3007a3b2c307826506750d5e13783f92676045428b8bd904de0fe499d87310237046c1378356822b005c28b84a3022a429a1abc23b046e4284926877a822b013c0428b2d018230341ac863b255a045219fc33f014a32da19fc2e904de00c419f80a5046e2e9476585ad04ca426219fc03109460294766803d05323b2c1328b4f103a22bc0898ecf07f61a6411d917c85d7145c17581ad19b90bae6c482eb067e0d5c1b9c0a51d890d5e0b58e4b173636ea1a5c81b104e45cc6f5433f9d8a128c17580a502d6392c7268dbb1942183c132848300620cee495828504550bae175833384de0bfc35085c5047644fa175c5171025093e01e8f6e836b0ba40da402785d2009c87686b714be093c1924217842e43b2171c49721aa01a422642e1802e365a158c47f05610b7612085cb12de) (ReplayFast.packedGroup 6 0x18c03c84970a0631dc0d88fb480f3140c24b913b18ee06c403c406380420b540ad848300a6061442c813e804302640108e012276381c25180b908e219fc30680311bba09ac867873f2181008604c82d500c6128c05c8b9b0a06125c2c390df08e20164241861f04ca439440d8827012605d4878856109d600841148733227a187421085df2521018e031809882b7056c04ccd210132062c6d34099813234820d8c47110b24ebc008925d045102666d3913b0131061e02981e7057e01aa04ccdad00b236ac6b993ad038235fa019c00b05aa00cc0ab80990592005c06acb9b1f11026600b8df5057a055c06a8017013202740b9c14b02ba058c0b940d5802e3e447c9924f184e3c4a04cc017057a02647c482bd01aa06c492793ad0d02016400b81e5078a03cc78c40d585622dd425340998ae63e1c04c8f8a8067002c16a803303da061c0fd8e0301aa42ac6e8815d1b81035670382b10cfe08fc89d80d51bba38249438573258108fe8558de302d237020fdc1ed030e07ec5cd8fb283f707ec5cd90ab1cc6057477141fb973608fc0fd868301aa3ee20fdcb9b006244ec06a8fb903f63caa11fd0ab0a56088e0b48e6283f709ac1cb40d58b261aa406a41ed830e34840c5cdad227607ea0c3cda71c02018e5cd8fac806700cc031818b030d073e3888290831719ec0c581cf208a3ed20e7c67b031611c43b883fb0bb236ac85585ab144e07b20c5c27716fa116411f8c30830f061c7d540638066018c0c58f4b2156088a0c5c67b275e170c03284cf09921d840c5917118ee3f7a031c2b100c604fe09f8f4a80c711cc031834302b738040e78fac80c70d0c03140338066090c14484711b560d0c0ad8fb485133f046d98e0d184e06147984243a75a061a019c2b100663d2c09f84711b560d0c77d90e51046202c7948fb50416381209fcfc11b66383401893cc806700cc251813f017102662b5876d0d4602648c08bd724ba22c209fc4730d423a3c9d785c306860794032813f099e13243b0840f05ee0d9c1bb818b856a01ee04d91450c0500ce019818b1d1e01ea0c5c47303160d0c70083bf039f309c792418b8562129c45786a1103a3fc40e740339b4e00cc25180b904861a8442c93af0b8607940328015099e13240c582518ec20eaa121c4730d423a3c9d7834303ca04fc26782f700ca40a4297835280cb170c9d78be700ca08fe63b925c847b14ec628838f222500ce0198b84827b04f46d4418b970e15cc5c5403388e61a8442c85c30686004c031902b24e200cc0c580e880c736046918db500c635d2111cdab02d2398200ec82b09e614440a0400b8016007402741318e9a04c2036c82700d9013e00b8cee803b002c00e804f01420074005804f014a321c0b28cba831b04b465d404f85aa013c08f8d08809f013c5e7804f015a01f405dc167197501b60c080bb00d9013e16a804f190d0376688821e809f128c05c80dd009e12f41fc8497010a143c4a9818d21c2004c06382231a0e08ce5cd8c9a844711cc13b919704664ca48d284250c661c041da40dd809e145c06e8222845700dc16c4223830e06141118c9f05263242111c4811736083666a81158c222dda06ec56d1a0902ee22192d8809f321c0b78cda8067116405d400b803a013c08a80a1003a013c08a803305aa03742518033022a0294213800b05aa00cc08a820d0a2e061c0b28daa841b029428b81871dc1002e096800b1abd080e6d581ed9cc205b60ae8ee081bb03740b641eb9dc2052c753419da606040c9ea85e5179a4ebc35081dd0966090c0ce84f283bb4ebc2e1920d0c1105b6052851702d9073e42c85c300260832074c3630e72077206ec0a50a2e037422d40e381c642749f2891281bb029403780dd00a22f3491d93d52606179490085a9201e03a417284d522620d1a08ac115179e04540e780ad1ba2059c6f141cf822a00cc16a8bcf03d602b450588f10b8e16b430f85170446125c63b820303da39d40e781290f0608aa0e7c8f10b6e282c23a8081039e09f411e41ed8cfe12040f6423d91e216b473a822b8cfe013423a85170116096415d8e6d20422a0a101c8f10b6e282c30f84750c9e080c905892e8447145c167936904b22592101c8f10b5a013423a80c101160ad412c82bb26d24a141679419092e0c620f5cbcf237e3d2c23a834300c63ca20e7c4cd061d04560e78203022a348433f822303d601f2111c8290749080e0e782031a4201646d591371afe07046b94203839e080c7028e8f02d63702101c03109021844146892b04c201f20e7c1cf00660b5421385170016061469081fb80b208146b9400b8cfe1834240803104ca2d3c86782211046206c40e874d0e8623b4479880b115e1c144d584a726720e9c005840d081609444ab888311460a2449288e114b2176c32f41cf80660b5428b8185039e061e3508186839f056c6d5418788e64ebc42c8e8f0b8609dc0c3800f15824fc4994415b9c0a01e66138f28806700cc37580788223056c6a54079822202846ca40338066073c00b8df50cfe120403c809d03db4d4c45688270749073e0198017021b2e6c6fa4033806606c48df815680f3005c0568d948067059404e8017010e06c4350807902b243940b782591d1e05ac70c8e3b1b7a2e8c5d383f9066600cc7194079802e206c41391731be9013e0278079067a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d6056800b00ca029429583d9094600f4684933d193503ce4728bfa81db127427585e11ce50356350802e81a700f46d6409988a203d493c4065887e002a02dc25d03b245bc973400d88e222948ab800f00321c4420f910f01a5002e005800d19c900860798bb480170034005804e802b320c5cd8c9680170b5408f8015001600346818113237e341c050804d038e00846848c9b06720192010c2630a55005616a811f05aa002c0068d03002a008464d8083179a016a010cd0701da326c68484a30319005616a800d0016340c0108d09090600546434065a29a333a00ad13b041a170c9d788590d421e34267800f002a01940e78250804300346438b9b1a110036005800d00420264162402185aa0034010800b00aa3da405680d4823b12648ab88a518ee310400d8ac51cee40aa01dc25f0075035606a811b838e003c45240d5894600f406a8e451d8a057c79b40d58bc21a5c23c84990102012451581c7056a0a9486281c90ce2118430d905916d649e462e87d923d502f6712809480430034050800d0016008404c84a3002e429a04cc2bd015a027402681c7215603540af852a804300340058021013207cc7b48deb017a02b47b78f6d1d8a046c0e88f02823709e4241811b218e49c4815835102ea420c41488550c220a340ec825682373a4435081b9029a3cda05ec049038e02f49ef8f4b1ef6046c6f740999ed211e49ef8deb00b23dbc1028f028043008404c811d215601340e391bf1e96057c730411d815a070a04cd1bf1f55008604c811d21d642ac010813f009a071c295815f1cc504fe47885ad009a071c875860d0cfe04fc2958ddd1c0609a45fc413f8cfe01649298f4902be397a010c0ad0041047604c811d1f5a38046169331115a209c48b8fa8823b02b476e409985aa0262089c04d04e244aa04cc497009a02044788a0b18ee16b408981ad023a071c75f850309924a8c89e872d0e721ccc04c852b027e098c24081ad092e3fdc9b488e50ad615fc413930d21e213bc0ba81a121060c6c03c8e08827f3aa40a48e62823b43ac7d68e01044a3c92089c0ad21d6008204cca0b08ea301c8848feb24e2154c00d92fa80433b8c6e882251d650036006801700423d52031c299201a01bc2509386801b0034031800b014a0084089809d002e0af404c92808227027400b80ff82963a6a066d10f083d00860108247001b003400b84a3004200f47b68f5501fe002c0108063001a3da42f08deb0062120c3078265169e24ac40d881d050a209c4579083022605d41dc90e9019a3b12089c48305be3b141d48f7081ff003400b8f55001a37ac005802100c600347b484a3007a0b547b680ff04ca1a5c01890e51036209c9a5828503923dac1cc811281ff1a5c01880ff023a2aac414411d9102178428185870932437c0c881cb09064d2c841828502ea431418a91350c3613ac82040ff8a06161c24c90df0d2e120c9bf90e51036209c9a59083050a05d486291350c3213ac0e2400d80c600840058055001a027400b8172801b008402a80171bea0084005806300aa0af400b84a3007a0b547c38265002e0164241803121ca208c40d880b104e420c0ba90ab2276393c787800d1f0a4bcc1ce8e9a801b005c61984830d2e12742818587023a44d47c580ff0d064a2430790cf1d361cfc00689312219018e01080631b11026626884710a12302c8e4406382ae015616a811e8067311c6bf402180160b540108033058a3dbc6c48f69014a018c00b82670d420264762813f04ee2ed45a482af0b6a01547d3413f89461a8401784770936020c7b8814b0eda3a4417f8509052a08a402a86151f4d026600b826701e62ed404c40f38936020c15584eb2605018e0528f6d094604b476240338042002c0318f6f1bd603cc6c480331ed22d246138f0281e7362404cc52b02c63b12031c2d5001600847b78f691b12018c6f586a10946309c079813f005e0264159413f8d4212040188b57020609cc11d8c7d05fe423499782f281e71a8425180f3027e00bc159413f8d4211dc24080310a062d5c4c591cd0996040c11d8a670b8a4222081d36f0c22441a079c6a10133164c11640639bd63624019cb9b1ed90086005802100660af40ab80a50132018a06ac0171c9d02669d69267002e393c0b48f4080c7027415c8017094604b47c340338042002c16a803300c6020c5e6805b014a42ac10140798d52161480a82da80c700cc16a806327aa177c24d8083179a16ac9519303215644ec30f84710c3a1b3435e827d0e7213cc188810305ea403415682a5075a084a031c2d50c3e029424d8083179a16ac95193d50bbe42ac89d84710a7e187413e806300f20994872882310163b8c7958e6318b20a14806814923f901e630f84a3025a06ec872881d115e4cc42b5910880c736b4251812d1abd00ce16a80331f56126c0378e8f0d424c0c0ee819d277d00ce7d684a3025a436a010c00b004200cc164801700c601e47c480170132493c7c34099802e309c7874079802e01646ce8d9b249e35bc07993ad0789018e00b80d5002e01646ce8205227635ba019c2e1059a00c400b8f8f1bee309c5cd8611051a3c447c6892b00a609cc2e8823b08e6098417f8a670d42076c7a1876f0312185498b40218066002c16a802100c63804281849718ee06c47024063801600cc010809905aa) (ReplayFast.packedGroup 6 0x23cc4578855217215ec30f800b00d2091405490d7009e096403285ad0c56059c0d393e9249a0a1482885d701f501960349152809f002c054824504424da408d85ad0d5203e43044005800a3eb40028ee302ca002c03280051b5900b6122849721aa177c2f28069086213ac27781cf061a344438f81ff0c120a0c89e876b0f222b2a002c0e9005a034c002825904d6023c092400581a600b40748481001601a424b843109d601940279369266216b44579333103a4a1c0448005024a08e409580d9244634fa095c08f04de14aa092cb9b1bbd03a6016867f09021834005849721aa175c03280d300fa348c070d331116623cc06ac28d0cc100b606a802d01a6187c06f8259011e1ad206fc04f266222bc456881d21720224317851d19cd013e5cd804e81ab0594016c00b00ca187c06a8259011e06ec06a8259005a023e0058069173a08e48eb85cb00d2125c21884eb039e011c99980e1040e037c094402d81aa0964240860d0cfe002c24b90d50bae019403e9331116623cc32f8787115e42e4034843109d6187c02384a32402023c042850f08aa03a401681a70b4218ac2b285ad02764ccc0b3931d01b60ecc9f4408f8c3e023a08ec28d1a2d03a6005849721aa480406a82590bae183433f848100ca01f499888b311e619841428069086213ac30f804708aa03a499985ef02ce49349f440e984b2187c005931d01b6059c9f483fb07690356240860d0cfe002c24b90d50bae019403e9331116623cc33080d301aa0a3468c40d58902183433f800b092e43542eb806500fa4cc445988f30cbe19841e4853f044222bc85c862f024a248c43c93690b5a4ccc3a787430e7e1e1c42a80690862034c023814f21660354168920101d2115490680db02360fec56582bb0769046e694914d1af103a668b914d1a8103568a18453266601a424b843109d6011c11c80d9005a075c12a40d38146002a03ec4b11b4d01960348497086213ac86a808111e2282c37e85ef09b6435c06b81f512c9013e2338dd08097455c9fb800c802b092c7b5400b802a002a010c5e10932455c96884f2802b013c00a807d0096046c010404b80ca340c03e811d04ea0194074804b01aa10e409f812b0906101c00a869701a6050c679818109fa183c91483bd1052232c341809325b215340b08cf9029e015c1428787194649346588671009208d411d85dd03c20b020a1c12b01a6012c25188a522ae015c27188171fe9012e074801500fa047413a8b9d0946050c02590d90d2e08ec94285e11fde3104301860726aa17243904143802a128c86c806501d232ec24e8b9d027e04ac2418c771882333c1b78d0a802b019400a8d08825704ac050815a82570084027c4a321b10056095813f00fa00540278a23028609d48958013205605d40328c9b00ca23d466740d381d2034a0a1c01500ca013c0a1807d04ea28ac0ce8cb4828703a465d404f80ca340c0b9804f027e19fc30680e900ca12042038cbb0af64d4c9e888af115a13ec42a8827051a2b8c9728175000e33140a141738256056e0328c9a809f03a4032864f009e05ca09fc04f00ca341a095c0a10029035609582151a19005600b806501d2013c251802119ea02740968014809f0354032804e81ab008406a807d27d60a04009800f027e094c4e6902b0aa605063bc86a1021610c209fc02101aa01f435081b881ab008403e927501d201940698d0302c2329a069c065197502ee01e8fac80c7128c069402181d201f4032800b05aa00840318c8701aa02ec09f818c8177035420b84a32282091c05d40d5894602e45e68cbb260611dc13b84a301aa062c079d2c50966094a048c2ab1769018e0328c8705aa002c032807d01d2008403180f3027e0242079c00b00ca01f4074802100c603d42038cbd198232fc10a84fd27a24f542f08cc280c7128c05c84a30b32128c06a93d50d420fec3b7914f05f50086074807d00ca002c16a811d004203cc0318c87027f109c20b84a30072450465d8b55193631048c382650afe0f52031c02100c603ce079818d190d03ce68380bb894602ea010c021190e128c01e918d19362d240794021979a008208ec0e900ca002c1ec8113997603d60b28d0281d302b40744091882e101c2519141231a0244681860d0cfe0ef2074c07d00ca002c20b84a301d203d4089803d228103d609f83d9094602948c68c9b066603ce5c88cce81d301f4032800b01d20f640ad84a316ae09dc0cf80d481d3002c1ec8065097a340a03ec07d00ca002c20b80170322068423c93df01e63364665802301d2328c67a85af036103ce03e81a1032203d416a80f309460472079c07d034211e40c893df00ca002c20b814106c2337c66380e9051a3d2c62c867f0b5e402c0794141814211e49ef841701d205020d8c1b103a6211439f889b20d2256a0a0cd07199e09a425185af231a2e2464d40e988f24f7c2848279218e05048e2927107ae0d8c07486bd0d96224c9a4810a836316bc0db41a181ea01942958c8702c632ea0cec149194d064603280f5196a336c0a68cba831b105c2519141046634220c5cb5f190d02ee0c6918c80fb0194681807d01ea019405d41858bda0dd20b9c417080e128c8c68cb5094632ec8a0827f1a05056e20b84a303de450206ac41701aa342a07ac0ad001603d409fc41709464504089c1ef07b1)) (q (ReplayFast.packedGroup 6 0x22bc1d48f0f25ce207c44b92310b5e208c405884511da209401c8483001601d430788ab0c62016c28d828700c9023e00b800503de3d52019c00b0152002c051808f0066348406a80d382ae034c00540d5830215d459c933081a74a946d6408f800e357a019c0331b5100d60048034806700240058035000e028c019807d185e348424b92a5090643546d685d70c1a19fc0704077800a37aa019c00b0152002c01992a502ad01b60028f6e80bb00147624041802e00147aa4033801600cc02e8041038d0176019805d04de002c0228007173a055c0348497071e082461a90d509d613bc2f285df0eca01b4091832505d20fc41da406d8472028c1fb82fd0bd634448be405d9b5a002c0198007173a055c0348497186a0e3c86a84eb09de17942ef876500f200d46b985af1abe36bc2bf83848067002c0548dad0016028c0478069092e0e3c0038b9d0cfe30d486a84ef0bca14ac6908263051a017447280330c5e36bc39f807880bb209c805906525c9011e18e93a0806b00146c4402d8d6e116a002c00500164a9400b800500ee002c00292a50016028c164800b000a4a9401a8007013a0594016403580160014952800b00ba08e401680170906011c002860f04ca44ec34b93cb05ba39440d78035187d01760058005254a005c7c1802d0946001401e80171e2a001c04e848300ba1a0c307800b00ea42ac48c806d0b5a02244958823050e23b4422880b0c623c3c032c1d920ce4ae40f88329123608c202ec60f002e002c02e862d0b5a24647c1405d890623b445992bb0366129a023c047000a4a940054047805a001c080402d801600140548b27023e055a002c065000a44ec005802d00ea0fbc06a80050016011c238802d01a6001c00b841f099242ac8a18b270906035c03481cf01b644f47da8ee31e56398c943881d115e05241d48ea900ba3ee206bc02d1f110356002800b008e00b406981c71b59034e00580a9005a00148558dad0a56088c016c01700ca00b2036c03708f900b60168f87005a002c0548d950016028c086402d8016001405480b3005a002c0518481227601b46ea8eb7022a3592036c00b08e244ec8a185ad014601b47d28b9b1b9501b633f860d001644ec23891430b5a028c68c8d5511de002c89d80f880bb1d741fd818e805b0014005913b01461204016805d1c0a0454794405d801611c48a185ad21563e941e7402d801609149ba8005227602cc054846321562c9c0518dab00ba15ac2bf813d054236bc09186a90059017600584712276450c2d6805d26d10016002806d0579034608a8f0e80db001c036408f802e002c0548d9480db001404e800b015205940ab404f89020452004c0a90015001600580a3009e0ac40038005001201b40478ee91ba63bac8bd80d6811f002c8d8806d0012013c00380051f82002c0518e0d1f760604a078bb31e6101b606880098016001c002800900da05948d88ef280db002c8d8806d0012002c051804f0562001c002800b01463754a0780d480db0594004c00b015236b400580a9000e001400491b11ac90026027800b0152001c0028b9d001201968d8800a8013002c0518069039e36dc692806d115a4ce40158009048a205c0a790d709c635440328c3502c2112c0b38d3b06ca0cbc7a5404f801646c400380051f6a002c05180070902013c068808f01a6374c06bc1151d69023e02780d10016001c002917b011e09bc76040d3809e0344240800b00d2125c0518007000a2e740e780d304361104700814b022a3a0a069c4811e62045470640d18606002a027c0070016013c047800501520344137917b1d810346005917b1b55013e02780d101a5035608a8eb681a7002c0348497000e00145ce81cf1dc2086c220822681a30594027c00b0152001c6af8007001602a403e8497014600145ce804f001601a424b90d5000e0014069867b086213ac27780a901462e740e785c30b8e179489e85ed01a240543c8802d0ff21d7c6088f4b05060a9c56140d38cf6002c24b90d5240201a421880a901462e748a1933308a611cc0688245005a435c06b85ce809f120400590d50bae01a40e784a7116623cc027821b0882053c08e8cec809f349430880d4800f02cc0054005800a002c02780df000e503c7994007809e001406f8fbd1dd6034c70781810aea31e400580a91b6a31a4158806900ea4a1c135881b1042209c41e817b23a24b64122800721ae041403281bf0b5a423c46b40df809e002c054800501a601a407491d700ca16b406f80fb1736374a07dc67f0c1a03ec1328bf881f72e6c70540df8cfe037a074c0e9009e0014069800b00d2091486b80650b5a3e9409240e98cfe013c00580a9000a034c06fcdb11ac2348c0c08b391431013e00580d3000a013ca078c690562002c03480df02ca375c7778bed1d7213f40b78159048a435c03285ad250e208c40588ed103609ac30781d916ba4ae49178631051604c206fc00b015203a46b3404f800a013ca07800a809f034c02781650c3e1ad406f40e9973a002c03481cf048a02a486b806502ce360c2e385b702c2053c69e8d53065e2a4c05f404f800a034c02780e881f302a40dd40e98cfe002c03482450152435c6b1935d1a32355403284fd267216b445788ad26d242e44138caf04b2073431592e5250635a2027c0d3000a0ac433f93531166) (q (ReplayFast.packedGroup 6 0x42f4973402f805e001a01ac00b000a1172017c00521ed00b61f6800a802f002c05480050705002600580a3000f01dc002c017000e002c00280150012128c01e86e3005705947d640078012128c00a803d000e3b8a00bc00b0152128c00a803d1b5a002600481ad001600140228015047209cc00b86e30b8a0bfc3509115138a0bec1084017801200d400a800504e61714350927d001608e404d822f0dc602a40d68017046e055c01680d6802f005400282730d420bfc005823918fa02a40d68045011a128c01e908d0586011c6888123041230ba004c05d000e00240028015001608e413985c505fe1a847a8933d03120bec75e4005802e030c0b280170946005401e8005005e19ec061809d00563cac0a58ea904ba010400f8b312649010600280c30946005401e806c8057001425180bb0029005e00580150152018c002c07b0906045403c802f080e001402080c31e4e00ac792400580f6120c08a802f0cf601ec002800b048a4a143408017002a187c4218f0f1e5a01a424b8c35086613bc27585df0bca4cf48859015019e14ac12c8799030a312a002c07b009e01ec00280410016005401786810cf6005c241861f10863c1477f8f0d17e601a424b8c35086613bc27585df0bca405406781590f3239ec1ba82e30bda1e7417d810280f7010400580a9005e030c01a840700f636a40158da680f7002c00a80a90082055c034802f0d0219ec30f8843092e0e3c1228c35086613bc27585df1b5e179480a80cf0f320dd42f6871b05f601ec8d2875b0a1a1cf41af8da7022214aa020c08f090604540178681011e0104068800b00d2073c00a84770186187c4218f2d02964cf48858e810a56096403f4041811e120c08a804080ff03cc0a04041811e01040618017035a0234002800b1dfe0914034815d1c62010c03f811702962e5473d408f801602a401786811b5e036c061802f0082002c00a80a90cf61db412292850c220a340ec8da903022b8c126882904b2096c42a93c30a56095c157807d86a207f2020c041005e1a0424180150c3e210c00580d100d204540e780331e59010600580a9005e1a0401a8c2f001601a424b838f002a187c42180331b5d00be02080c302ca00bc2518015007a3eb4020802f013a030c00a861f1086128c01e800b00fa46446378069045615d419a80331f6501f62518015007a3caa020c00b0152034c017c483011e045404780410016005405480c3035a120c00284a300fa129c45788b3115a2154479882702ae01a43508611051a07641058ae304ae19843318177030205fc39490b30bae21e42198923092e00bc52c408f818601041f480da808301042418115013a010406181ad0906005425180df01c2058c0a5808f0b3e14ac4e68e80811f023c00540e1802a1a8c3b680e1094e0a8c45740e1802a1db4351800b00d2187c421856b0aea2f5c0198f2681bf0104068c01709060342020c00b002a02a406180170906036c02084a7115e22cc42a88f31b2a1a84308828d22b2082c33082591afe175c3bc810b21a901060058015015206b430f8843027a31cc5bf80411b29036e9ab800a813b027403cc0790069035e0058069002a187c421804311fe47549b540cf8016091403480150c3e210c24b8c35086613bc27585df202a0c9438f860901d60dd2061c009000e030c06784a3002a00f45c88ee2819f001c75940c3800e002424184a3002a00f40028ecd022a3aba04ec0050946093c00a407989060454067404180d200ca01cc20b1afd002600380091abd0056005801500ea0c1c01c800b0946010404e80790472011400a8843000a2b3c633806904124a947da933d22163d2c12c815d1cc2269417488ff022e17242dc8a5f018603560b28faa81870ba406181aa80f3002c0208017002a01d47c380791e51027600a80071dc101e61838483254a04547da4041801602a400a8daa807300540028f6c8067125c219850108610056019809d008207bc5ce80390016028c203801501aa011412090f70412002c03481cf254a01d41f7860d0cfe09945a78165219e208c40d881d1c021cfc47692c9115e3fdc27d933102aa28642d6856b1c12380c15086a900f2179430140d58066002c02080a3002a0354952800b00ea37747e883ee81ab010400584a30146005487c409d801600cc02081ef014600546e84065810a0872020c0150016028c03b4015802a002c0208033090608e4032803903de4a9418593e30c1e09945a7892b103a0a1445783a91f721aa406a406d82ba398a032c00b008200cc002809c802b00cc00a806d01ae002c03a84830b5e4a1c40e88af00c9035e005804100664a94196408f82ba052c71b82e31d0101b600580410066005495281ef00da3f44771406d80164a9417c406587524a1c411880b108a23b440d826b083600e4203860f00b60a1c91786310a36019200ac0410066023c00592a5019e4a1c40e88af00da4cc400280070029033e0028f02811f002c0208069164e00cc0028497071e023c02e92a5186a10cc27785e51e063dbc01b860d0cfe433c0b28eab0e7e3da42bf80791ee1027695280ce80bb001c02e408f8066021c00293f88083023c019804104ca4b9c0f7809d0906207445783a90072002c11c90c90c1e24ac354828501ab06bc7f0408f8066005c241808f013a3c5402092e7103a) (ReplayFast.packedGroup 6 0x160028e45000a007405b8068803b001400e815d1d890076002806901623622002c0051cc2007400280b100ba02dc0b6405d800a36aa00ec077000b007402e8005015e07bc69a400580ba007400280b11a6a38ac08681651cb9017602d801d803a05ac02e8695003a001408d805f03de1a545a28c5b093a31dc03a81211dba03b46208111020e12ac7d782a5055a099454d8a9d0fa22a6202fc43b168a3e0a02ec01d03de046c00e808700ea0dfa00ec0050236007402e80b70162130428b82d300ea13646af8b7f0242041c04d8c4101da36bc255857d1559017600e801502c2002200ec005003a043402f401d8016005408d8075000e002421d90a7114a003c0e380d2800b0074002805d02ca04aa02ec01d00ba3972002c005027a007600e816b02ba01740f78edc803b046c02e8005003a02dc058803f82c2357a00ec201003a3b740a48ea2803b10ec24a808d1f061784452802122ae4b4400d84b9242a0072002c11b00b2026401f800500c500fe04c81ef007d026602d8015007f01b402e811b087600fc8ab800b062e002201fc36902c200fa02ec11b0262017404c8059016e397c7f18e2a8133017405b805d023604c40a8815d1cea023421d80991da50176091805a800b00140f791a900b9048e0918131826204fc09e80b1016e02346ca8d5f029202646a5413f82620b4c08d806d000e02b4246840700ea1a5c03c90a7001231044529157008e167c16384e30aee2b14305854b00fd04f60588d34827702dc6af41318876046a095ce6103de38aa092c0b5190d046e09280b50236329c05b93b0824b046c03b805b00d2048e0f7811d82ba002208dc11d023600ba08ec0b50162321a08dc0a9000d046605b803c80fb3a3c03e405188d2241c24a8051022a247430d835523bd045e34a84950bc210bc33792d122f1044662090dd120e03b42cd410d8d362d1207ec0850a1208a203ec03d092a036c30992570b864a3c5f382b5261e1fa403e40f18a1202141148b3d003d0396309803d092a036c969846d120e425c5db859a80cb1254284928b00ca0394078402588f202045fa802511b60444287835d20b103962c190de813312540109157018a075494b801c80cf045c7e1406588d612540428509018243a45fa86b704f606a41ae8a070646416408680e512b6163c1cf4043a1d20304042869700862ca4033821f064a0b0403280fd03be221404c410fa1d206540608585021e11449e781a3165249a2032c2c100ca4802087c085093a043a08bc495166903c62c1846b092a021408740ed914a0064007801b22ae13bc2f0869b01e203b433882970552087c38e8606822b0144234891d203a107a088c49d03ed043e0cd810d8a12021482c927a821709948de4109810a160c14d8313221d02f6355823b04e6171463e82ff08da2eaa001c6ad10190006247828d1aba099400180010179041695f8b3d179100462488c7708e61074210925d0a520044a13410384e607e2080d24b1052494207ec1c9021d03ee13b814081f3123412440f3891e0452075c0850231005e00b91b881d326c401e40e1863e00f206fc017056d036e347803c81b3133c63540d788e605c2068c4b701b10276247809c8197425c624407d8d5601f48b18be7025209dc8b240c382ea43a4084401788da00f2009c017007202c401980d100fe030c019805b01a6071c00980cb2055034e0af8b8081a305dc068814900b5032e0ba80ca81a328ac12c824c8197093404b825906a244ac0099270818728ac13a8022812f123c308828d03b24fb404b40398072369a04ec28d1ffe507201cc017000e00e404e86a504e608ec2e282ff27860b5a04ecd21013a124424780b508d6321c6d5860d017636a40c08917105e20b447988cd0d56426c2578daf0ad619f43c4933f0a9d027605a88d1013500e60038017013a00e4690407d8b864c9a01cc0c30d4a06b46438d7300b200e42488b45251e426c6d4856b1b5e184414681d9122e060418080cb1052352c12c825b10aa507c03e852a8073321c6b980cf1b52245c414885501364eb401c40cf8d4a2d1203ecbb90ef201f412b40c39a4211ac0d6864f0176030c24886ab095e426c2b58c871b5636a46d783010cfa1e246a58085283e05f40908d35020e2aca061c0bb1b56026c6438da903021aac0d690ab024234d408380c31b5e19f43c48a9701fa2aca061cd350292352c284846b0b1e057c283853881771aac5a2409d816a001a04dcc871b1210ec6ca4005800a26e2047c00517dd01fe0028e9c80f700146214079800a311203bc0051f3101b60028f9680d300147af4063800a395a02ec0051c51016e0028e52809f00147cd4047800a3e72022c0051cfd01060028cb2807f00147bf4035800a3df2019c0051e3500be0028cfa805b00146fc4017802e00b40588d5e805b02dc00bc0051daa00560568006801700147ca4009800a3b52003cd9f000b001c00284a3002a00f401640078016028c00b8005000e00d40b28e00800f001c00b80090a7e128c00a86a1007e00d40a5800b0dc60914002807506da38246e4825d0c224b9c02d8823050a202c9bc835117ea37040b4852b04ee4932003c00b002e001c01a800500ea05941d14007800a380c005802f00d200543508245002e001c94286e3006a001430f884300663774704825d02aa)))) (q (q (ReplayFast.packedGroup 6 0x3ec40f78f6a809b00047b6404b801a342201dc0b3006b02dc0174029a62201da012c02d009e009403b80a500760022012c025009e02942438035009601e43bc849b00de11dc041807b01222ed407d86c10d9a1b44014823c809700245c08163006d00ee050812c806f028400340258142001c00580a502ca0022011c1070011007600a800d00ce00142348495003a184c4be80fd14c500760068ee1000a42ac1934015802a00340338005016201f46d54015800a00340338469016e005400e897d016235fc22f8d5e803b00349838066802b019c24a80b101fa184c6d5400d804602dc00a801d0076187c182804b1036208c405800d000a04dc08f8037009a01440188059104e1024244922d02ea00949bb40519f060594769404d802a007400683e91d6500de30f83050096206c4138823101632ec6678cef16be00dc204848900c248b40ba802480974a1c88c40238076001409b801d002a0994019802f0c1e00dc49481d900b2208c40d880b104e095408f8035081212249168803245e05d409c802500fd003601d8005026e012c05b80150096007430f8305000a42ac006810d0046016401890e51046206c4058827009a014476991d11f090146413808d081212249168175004a40ba026ceb323a23c9a025c60f003a005430f8305000a00cc01780371252076402c88231036202c413825506a2003401a8409245a200c0ba8135180e01fa01dc01d002a02d49528265006600d401d80b3001100ee0308489081200dc943814b1046206c03f880b104e4764012401d807602dc00e403b8c1e0054132804b00760074017800b21ca206c026806d093a209c0058005026e014c2e5823b023e1a5c01a8409091248b47f4886f02ea0a1427d84ff12de1824210807f01a249242288861028e04a407b404d84ca439440d860f000a04dc446811f0069012e89d8004807702cc00ec0710039008e9d88ca6803b0054043808d017200540048107001201ec03c800500a611c40a5807f010a03342848009000a02340ae805b09a202fa00ac015016e007200ac015003b008c058801d1b4e01946b98d5f004600ec021c1611a6900ee0028b7b16fe01546ca8349050a014200ec0651ae6008c6af8005215634d400e8005016a321c02c869b16f604240258da91b2a245c204803b1051008e03280070046002c004804302ce2e02021cbcf0009008e002804d0012071c5c080430012008c069805a80cb0194038c8d10009019600390eb0009010e0a6807e804b07649178803072a4ae2007c137001e09dc074400f8c264b4c06b4005801e01a405b800f1d8a01a4002808d004a36240b28f69029601947484025801e02c4034400f804a019c05b800e80430354770400f804a010c002800f00ce1a545a2849918ee0b4c038400f8086455c452800f254a001401084b3201d019e01e8076804b019c0f7802480cf0b4c0398043000a1a54952809b168a019a04dc49918ee01c2039c02503de0094046808700864a9405c4025804a02dc00a402585a6009405a8407008600140588b7f190e016430780731a962ccc6d4810d00e3229400d807080e70014058808d00ca03045bf804300e31a6c24c88a50bc204440078071085e49a462082a90c0e2f0c1a68c02804b0b4c003802500fe01cc004814f001501ce03f8005009200240e3814d17010096054802480bf1234a1e805e804b1a5c02185e1011a001424c8079004a002c060802f009200248ab92d109c650fc036850f21ce038c35b90110d7e00a45e18444808701cc05b804280e7032c055809b008601cc07f8ed280e7043c08680e500e63da2072c14b016a10ec65a40cb8156037c0658043016a4baa065c04302360234002804300ca026c065809b008602ac046800500ca001428790ed02ea099408540ab8136010c07680ab1dc23b1476f8ed300c203949bb80db01f220a4520881d112a3af43bc817881cb11b43098495000a023404280650452144c2888edd17c2039407340ab81da026c05580ff26ee0234817922d1052207400283a102964b9c7538bcb1482096406d82af1d1102ae076809b0086001404680650156032e0b28f828157021402184950156035430980db08da4b4c11485130a2205947d48c5b237a09640654065810a1254032846b0a12184c11440ed8086046c04680ed205e026c07f8489245a20a440e90a502663a42076c04301da046e769810f9d8a10ec05a8cba821748b40b28829234e3da2076c0050086187c0468065013605947b48fa902163e0a057c83100bd026e02180b1016a026a021c043007a01dc03480af03de001a057c0ad008700d407680af001201a4003814b00fe01ec03c92b10086041e0b2800a80871a5c24e8005011a2fd4874810f07ae06540218fe081db002401a8061007a01dc0348005011a01b40578007029646a40b2807f04d609b4005803304322e02057c1bd00d101d637b82ca80bf101c8a5405d81be169a002c05d000a184c01e849508da017c03a8099816e38aa03ac1650296397407e8e1c80bf0174002813d00790176002805d00ea046402f407580ba001401e846d092a184c07e85a680bb001408c800500ea0174058803c80eb001401e846d092a184c07e80db16fa14ac05881531a95018e0a78d4a80bb01746af405f82ba05ac76e405d82c2369a00ec1491a95) (ReplayFast.packedGroup 6 0xe70080018006003c00080b100150006046800300020014007801308f24f7a002c00f000a0034058804e801f001400680030002023401c8dac800b001405880050006000404680391b4e36b405b801c800b0014001800b00aa013c001808d03c600040094005800a003c03b91bb0051001600780b1000236ac0018001011a00e46d691690009003e0198001016235ca001c00301620082001c015006a00840008b7b1b5636b45bf860d0076357c0018da90082321c0b0805f029e059c69a8d891a9635fc96d811480070004010800f1b1223440008d73004200040078d8908d2124c00a80351b5a36aca0e825f2016239447480031b5d003e000803b1abe005401a8dad1b5600fc69a800f097e059c0a78d7f1a962cb46b98407091e18341468b2b03b2097c00f400f800200fc69a8015006a36b46d5860d0076357c24780271b5e15f40a78d4b080e1d1c93684fb082e2dfc5bd851702ce43b435b8d7f032a003c6b9826f05d230340da820f040e405c0154027800200fc69a803b1abe005401a8dad1b56059c6bf800f1ae6008435680010076357c5bf8015006a2dec04683fb00c609bc2878c0d004e439c35b93e5032a083c14f917c807f000401d803e806b00040068daa802b000401a80151b5900ee05b8020806b00040108035007604ea01ac0010082321c01a8da9004218446c4805f0275010605a8020806b000401080b71abe00d4308828d091e025441488550076362420381011a9602f46b981d904ae0d449a88042807700047478042806b000402c812480430084014c001000d008605680090042058402d402180ca01245ea8029170209d404580a9089e0024010803501820514876835102ea021a01ac06500ee053c022804100b20272010c009004200a45c0804904ea022c174844f01522f5416a808100aa145c04680c1042e43b435b8c0d032a01e42b3901701ba2e94926802b80ea0ed2014c167001100860a7807e803f146c42d400fa462214ca0e4001809a0084017803b00b60004015800f00fe309c01981590016470c034933d0095003e010804d001e00ec02d8861001200bc03c807b000200ac613803302ca002c23b801f167a299a010c03b004202dc0148e5d02ca38aa014c035000202dc014802b091e0a346138c1504c214ac0b282371d6500d601a80010d4a00a4010846d0056316c62f8ea3184e017479281031ed100d60ac8021016e052c76e4029809a02dc65d80f50043013400780cf000301340078021000201dc2358583006a1aac01440358002008401d8378804300ac03880b7004200aa000c001005700ec032802b001a001405b80511dc200d485580d480a300ac026800f00ca0434026800f00ca00ac06f80b726ed00ae028804d001e01943558b45005501460338064809b013405a8064809b02cc05a8009009a02d4034803b00b6000403b91370066014c5d9816500ae05dc00580eb00fd013601d80b500b600045c8933d00ee00cc025c237170100d6731800d1cc1003e025800f1a0a01346818165006a32ea026c073009a33945aa803b194e00bc0288829103a4b9c12c80610d3e171415792c280c309645aa8b530076329c082933d19b50146017846b16aa2d4c01d8ca7091e01440308cef092203c465a814b016e32ea028c093230a05d48748cb4809b00ec097404b80964414007404b80a2003c025804d001e014403888d106090146007804b00a23a3c0348c27017a3c0a028c03b00b639140288e5d02ca0262028c03b1cbe016c0288e6100d6234471b406b8076016c02c89291036209c05b91d11c55014601d805b175a1a940358c271c6d012e025800f00a201b403e8c27267a3c9c1998f4880fb3ea40ac8ea480db012c2038059001e01f403693f51d4501f6028804b001e0174036c48f0c2202bc8b9405d984e4cf479283331e8d014602881ef016e01da028c00f0096008600080208097105c01d808d0096397c036805d00a210ec76f8f850922507c0a58ea480bb012c0368c630076397c05b86a51dbe0d6c0b18f488097012c0ba81830302017406190e9016e01fa02ec03b0132016a025c00f0076012c02d805d1c7a058c04c405d8076309c0008e3716923982025c00f03d20234025852b00ba01f4004814b00fe2fd410c8351010f025c019407d810e07a412c807d0d4a0aba043c08d06462f8c5ca814b179501f6046843b000207ac7c38b950922031202ec259016e01e40f780770d420aba025d33d001f003c027804b1e9a02dc0b18ee28097003c0258ea902960172025c04b001e01f47d9803b1cc6013c04690e902ea07a412e8f2b016e086203ec04f0056019e05b8ee280bb3b8c05b804e801f003c05b8054801f0034007801d0041003e02a8005092a017400e80db001e14ac0b78be880bb00749bb404b9a12012c00e81128097012c68381191a1100ee01d815d00f900ee01d801d001a008402e803b00ce001400e8469001a008407086130b360dc41e8407d807601f475980f31dc501f601d8ee300fa0004770407d817a019a039c0011a0d019e01d811c80a7123c1468fff233900ee05b8073016e01e403d805300ce00ec0008c2700ee061c019405380ce02dc01d80c900fa01a40f7807703a2014a03ec0b700e705ac0054071800201da033c0b700cb013c02ac00d00cd014e613803280a3)) (q (ReplayFast.packedGroup 4 0x23a00bc001000a005c03440198002005e051803a80270014003801181420002007c00106220c740c990fc801b00040538001093e0664007800d013d003e000829900390036000801b273d001605380008007020c000c0050006003c74780010092007a000c035000600043098013022e229400c80168003009c0258013016e193c00180010069000e00680410006003c8948012801b0014020800d0042010c01580130006003c00f81ef005a10ec01a86ab09222d14a0f814b00710006021802b002602d4000400f801e00a4021815d0055003e022802c800b02d400940018d4a000409b8bc70b860042000c49108da007c018804d004e00b484d80bd001e122c01080050066101c3c4861104ba022440d885d00720214a0f817d000204840148aa102d209dc012404d8026010405d800280970104001404988760082020c04300560114020402f92b61d9409380c709ee40aa00fc02f014e007a022c0a5016e004a021c0b1002501060b2802c807f0364238861901f900ee12390d8800300041be40398002372201ac0011be900ce0008ddc805b00046e8402b80023482014c0011b81009e0008e06804b00046f14021800237aa00fc001193500760008024802b1dc44ad8ee50349004e000802c801f0004701400d80023812002c0011c11) (q (ReplayFast.packedGroup 3 0x5433886750bc6186c00b801b0022065c898801907ee44cc222401b8002005c34b8299000e002c284800d0006005400290870033167c1a08046802f000434b82990942001c0058509001a000c00a867508a219c40e48005007a0b5437785f52206031c938943715020b0a00aca8b01de0042001c0010d2e0a64003800d001600140e4859f0002000c2508509000a0b54886801900d100465ed80008017000400280090016059401b40078022001400a80450046001a00ac005003a000c00084a10a12005c951861908e2011400290ab05aa1a6414c81c9007e003c0068013002a00bc0474015800201bc806829d002a) (ReplayFast.packedGroup 1 0x8a001400480130296001403f8001014a001400e8001000a0b5414c869703921284007800b007a1424003800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34824 : (runProg 6 (evenMask 217) (s34824,get4 s34824 0) p34824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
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
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h14 h21 h24 h36 h38 h44 h72 h85 h88 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s34824 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3316,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z927,Z4486,Z927,Z927⟩,⟨(R u88 Z1652 88),Z6390,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u116 Z2695 116),(R (R Z7152 u44 44) u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3603,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1141,Z4714,Z1141,Z1141⟩,⟨(R u37 Z1961 37),Z6721,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2867,(R (R Z7313 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨(R u91 Z555 91),Z3854,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1369 27),Z5736,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u37 Z2291 37),Z6861,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2982 121),Z7523,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z733,Z4250,Z733,Z733⟩,⟨Z1511,Z6078,Z1511,Z1511⟩,⟨(R Z2458 u44 44),Z6986,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3208,Z7773,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3376,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z980 91),Z4536,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1761 u100 100),Z6561,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2754,Z7183,Z2754,Z2754⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3656,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u88 Z1228 88),Z4965,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u101 Z2000 101),Z6754,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u116 (R u88 Z2898 88) 116),Z7375,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R Z613 u108 108),Z3881,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1390 91),Z5869,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u14 Z2342 14),(R (R Z6894 u44 44) u108 108),(R u14 Z2342 14),(R u14 Z2342 14)⟩,⟨(R Z3101 u108 108),Z7543,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z771,Z4322,Z771,Z771⟩,⟨Z1535,Z6196,Z1535,Z1535⟩,⟨(R Z2487 u108 108),Z7010,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3259,Z7805,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1031 116),Z4614,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z6601 u44 44) u108 108),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2798,Z7248,Z2798,Z2798⟩⟩,⟨⟨(R u65 Z437 65),Z3722,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z5402,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z2135,Z6790,Z2135,Z2135⟩,⟨(R u121 Z2933 121),Z7441,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z666 u78 78),Z4079,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u91 Z1424 91),Z5974,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2388,Z6918,Z2388,Z2388⟩,⟨Z3160,(R (R Z7698 u44 44) u108 108),Z3160,Z3160⟩⟩,⟨⟨(R u72 Z808 72),Z4362,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u27 Z1564 27),Z6257,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2578 116),(R (R Z7046 u44 44) u108 108),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3276,Z7840,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3564,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1103 21),Z4664,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1901 101),(R (R Z6634 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2829,(R (R Z7275 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨(R Z506 u78 78),Z3789,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1344,Z5505,Z1344,Z1344⟩,⟨(R Z2169 u108 108),Z6839,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2950 57),(R (R Z7471 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z684 14),Z4198,(R u14 Z684 14),(R u14 Z684 14)⟩,⟨(R Z1494 u85 85),Z6030,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2430,Z6940,Z2430,Z2430⟩,⟨Z3192,Z7742,Z3192,Z3192⟩⟩,⟨⟨(R Z878 u85 85),Z4416,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1606,(R (R Z6322 u44 44) u108 108),Z1606,Z1606⟩,⟨(R u116 Z2626 116),Z7118,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3322,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z932,Z4500,Z932,Z932⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6506 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 (R Z2699 u100 100) 116),(R (R Z7157 u44 44) u108 108),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3616,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1161 21),Z4720,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1971 37),Z6725,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2885 u24 24) u52 52),(R (R Z7346 u44 44) u108 108),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨Z586,Z3861,Z586,Z586⟩,⟨(R u27 Z1377 27),Z5749,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2311 101),(R (R Z6867 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7528,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z751,Z4264,Z751,Z751⟩,⟨Z1515,Z6094,Z1515,Z1515⟩,⟨Z2469,(R (R Z6994 u44 44) u108 108),Z2469,Z2469⟩,⟨Z3219,(R (R Z7780 u44 44) u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1013 u52 52),Z4544,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u36 Z1773 36),Z6569,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2771,Z7194,Z2771,Z2771⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3666,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z5003,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u72 Z2046 72),Z6758,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R u116 (R u88 Z2903 88) 116),(R (R Z7381 u44 44) u108 108),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R Z617 u108 108),Z3885,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1396 27),Z5898,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2356,Z6900,Z2356,Z2356⟩,⟨(R u57 Z3118 57),(R (R Z7549 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z775,Z4328,Z775,Z775⟩,⟨Z1544,(R (R Z6205 u44 44) u108 108),Z1544,Z1544⟩,⟨(R u121 Z2529 121),(R (R Z7017 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3264,(R (R Z7818 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3508,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1044 21),Z4624,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6606,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2803,Z7252,Z2803,Z2803⟩⟩,⟨⟨Z459,Z3750,Z459,Z459⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5441,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2148,Z6796,Z2148,Z2148⟩,⟨(R u121 Z2937 121),Z7448,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u14 Z672 14),Z4094,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u91 Z1428 91),Z5993,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2403,Z6924,Z2403,Z2403⟩,⟨Z3173,(R (R Z7713 u44 44) u108 108),Z3173,Z3173⟩⟩,⟨⟨(R u72 Z812 72),Z4368,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u27 Z1571 27),(R (R Z6267 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2582 116),(R (R Z7061 u44 44) u108 108),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3570,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1113,Z4672,Z1113,Z1113⟩,⟨(R u101 Z1932 101),(R (R Z6645 u44 44) u108 108),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2839,Z7280,Z2839,Z2839⟩⟩,⟨⟨(R Z510 u78 78),Z3813,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1350,Z5587,Z1350,Z1350⟩,⟨(R Z2195 u44 44),Z6845,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2954 57),Z7476,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z688 14),Z4212,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R Z1499 u85 85),Z6046,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2434,Z6945,Z2434,Z2434⟩,⟨Z3196,(R (R Z7748 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z898,Z4440,Z898,Z898⟩,⟨(R Z1628 u24 24),Z6328,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2646,Z7129,Z2646,Z2646⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,Z4508,Z936,Z936⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6525,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7165,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z320,Z3620,Z320,Z320⟩,⟨(R Z1173 u24 24),Z4728,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z1985 101),Z6734,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u88 Z2889 88),(R (R Z7355 u44 44) u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z590 u44 44),Z3866,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1381 91),Z5819,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),Z6873,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7533,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z760,Z4280,Z760,Z760⟩,⟨(R u14 Z1519 14),Z6138,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2476,Z6999,Z2476,Z2476⟩,⟨Z3240,Z7788,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3390,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1019 116),Z4552,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1813 u100 100),(R (R Z6574 u44 44) u108 108),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2778 u38 38),Z7205,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3691,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z5041,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u57 Z2067 57),Z6770,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2923 57),Z7403,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u14 Z624 14),Z3959,(R u14 Z624 14),(R u14 Z624 14)⟩,⟨(R u27 Z1400 27),Z5958,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2369,Z6907,Z2369,Z2369⟩,⟨(R u121 Z3138 121),Z7554,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u14 Z780 14),Z4342,(R u14 Z780 14),(R u14 Z780 14)⟩,⟨(R Z1550 u78 78),Z6210,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R Z2563 u52 52),Z7022,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3268,(R (R Z7824 u44 44) u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3515,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4640,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1892 101),Z6620,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2808,Z7259,Z2808,Z2808⟩⟩,⟨⟨Z475,Z3757,Z475,Z475⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5460,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2161,Z6800,Z2161,Z2161⟩,⟨(R u121 Z2942 121),Z7453,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z676 14),Z4108,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1447,(R (R Z6001 u44 44) u108 108),Z1447,Z1447⟩,⟨Z2414,Z6929,Z2414,Z2414⟩,⟨Z3180,Z7720,Z3180,Z3180⟩⟩,⟨⟨Z822,Z4380,Z822,Z822⟩,⟨(R u91 Z1585 91),Z6293,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2586,(R (R Z7075 u44 44) u108 108),Z2586,Z2586⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3577,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1133 88),Z4688,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u101 Z1936 101),(R (R Z6650 u44 44) u108 108),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2854,Z7297,Z2854,Z2854⟩⟩,⟨⟨(R u27 Z518 27),Z3823,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1355,Z5604,Z1355,Z1355⟩,⟨(R Z2217 u108 108),Z6850,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2974 121),Z7482,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z694 14),Z4228,(R u14 Z694 14),(R u14 Z694 14)⟩,⟨(R u14 Z1503 14),Z6063,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨Z2439,Z6951,Z2439,Z2439⟩,⟨Z3200,(R (R Z7753 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z908,Z4456,Z908,Z908⟩,⟨(R u88 Z1634 88),Z6362,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u116 Z2678 116),Z7135,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z971 91),Z4526,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u36 Z1726 36),(R (R Z6542 u44 44) u108 108),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u101 Z2738 101),Z7179,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z326 u5 5),Z3637,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u88 Z1184 88),Z4955,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u101 Z1996 101),Z6740,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u88 Z2894 88),Z7360,(R u88 Z2894 88),(R u88 Z2894 88)⟩⟩,⟨⟨Z602,Z3875,Z602,Z602⟩,⟨(R u91 Z1385 91),Z5849,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2332,Z6886,Z2332,Z2332⟩,⟨(R (R Z3077 u44 44) u52 52),Z7538,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z765,Z4304,Z765,Z765⟩,⟨Z1528,Z6170,Z1528,Z1528⟩,⟨(R Z2483 u108 108),Z7004,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3247,(R (R Z7800 u44 44) u108 108),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3437,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1027 88),Z4600,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u36 Z1819 36),Z6590,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2790,Z7238,Z2790,Z2790⟩⟩,⟨⟨(R u72 Z401 72),Z3712,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5297,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u121 Z2102 121),Z6784,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2929 57),Z7409,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z637,Z4072,Z637,Z637⟩,⟨(R u27 Z1404 27),Z5966,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2379 u78 78),Z6912,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u121 Z3149 121),Z7691,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u14 Z789 14),Z4354,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R u27 Z1554 27),Z6237,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2571 116),Z7035,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3272,(R (R Z7832 u44 44) u108 108),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3524,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,Z4658,Z1095,Z1095⟩,⟨(R u101 Z1896 101),(R (R Z6629 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2815,Z7269,Z2815,Z2815⟩⟩,⟨⟨Z495,Z3763,Z495,Z495⟩,⟨Z1324,Z5491,Z1324,Z1324⟩,⟨(R Z2165 u108 108),Z6830,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2946,Z7463,Z2946,Z2946⟩⟩,⟨⟨(R u14 Z680 14),Z4116,(R u14 Z680 14),(R u14 Z680 14)⟩,⟨Z1476,Z6006,Z1476,Z1476⟩,⟨Z2420,Z6936,Z2420,Z2420⟩,⟨Z3184,Z7738,Z3184,Z3184⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4400,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1592 91),Z6313,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2616 u52 52),Z7085,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3293⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3591,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1137 88),Z4704,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u101 Z1940 101),Z6667,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2858,Z7304,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z544 91),Z3830,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1363 27),Z5661,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2222,Z6855,Z2222,Z2222⟩,⟨(R u121 Z2978 121),(R (R Z7515 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z728,Z4242,Z728,Z728⟩,⟨Z1507,(R (R Z6073 u44 44) u108 108),Z1507,Z1507⟩,⟨Z2449,Z6958,Z2449,Z2449⟩,⟨Z3204,Z7761,Z3204,Z3204⟩⟩,⟨⟨Z920,Z4470,Z920,Z920⟩,⟨(R u88 Z1646 88),Z6369,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u116 Z2686 116),(R (R Z7145 u44 44) u108 108),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z929,Z4488,Z929,Z929⟩,⟨Z1655,Z6393,Z1655,Z1655⟩,⟨(R u116 (R Z2696 u100 100) 116),(R (R Z7153 u44 44) u108 108),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3613,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1146 u85 85),Z4715,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1962 37),Z6722,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2873,Z7314,Z2873,Z2873⟩⟩,⟨⟨(R u91 Z557 91),Z3858,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1371 27),Z5737,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2304 101),(R (R Z6863 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7524 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z739,Z4252,Z739,Z739⟩,⟨(R u14 Z1512 14),Z6080,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨Z2463,Z6990,Z2463,Z2463⟩,⟨Z3209,(R (R Z7776 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3378,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z985,Z4538,Z985,Z985⟩,⟨(R Z1762 u100 100),Z6563,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2764,Z7188,Z2764,Z2764⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3661,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u88 Z1229 88),Z4980,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2011,Z6755,Z2011,Z2011⟩,⟨(R u88 Z2900 88),(R (R Z7377 u44 44) u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z614 u108 108),Z3882,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1392 91),Z5870,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u14 Z2345 14),Z6895,(R u14 Z2345 14),(R u14 Z2345 14)⟩,⟨Z3105,Z7544,Z3105,Z3105⟩⟩,⟨⟨Z772,Z4324,Z772,Z772⟩,⟨Z1537,Z6197,Z1537,Z1537⟩,⟨(R u57 Z2490 57),Z7011,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3260,Z7806,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u88 Z1033 88) 116),Z4616,(R u116 (R u88 Z1033 88) 116),(R u116 (R u88 Z1033 88) 116)⟩,⟨(R u37 Z1880 37),(R (R Z6602 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2800,Z7249,Z2800,Z2800⟩⟩,⟨⟨(R u65 Z441 65),Z3724,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 Z1249 88),Z5431,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R Z2138 u44 44),Z6791,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2934 121),Z7445,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z668 u78 78),Z4080,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u91 Z1425 91),Z5986,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2389,Z6921,Z2389,Z2389⟩,⟨Z3166,Z7699,Z3166,Z3166⟩⟩,⟨⟨Z809,Z4364,Z809,Z809⟩,⟨(R u27 Z1565 27),Z6261,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2579 116),Z7047,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3277⟩⟩,⟨⟨⟨Z113,Z3566,Z113,Z113⟩,⟨(R u21 Z1104 21),Z4666,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1902 101),(R (R Z6636 u44 44) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2830,(R (R Z7276 u44 44) u108 108),Z2830,Z2830⟩⟩,⟨⟨(R Z507 u78 78),Z3792,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1345,Z5507,Z1345,Z1345⟩,⟨Z2170,Z6840,Z2170,Z2170⟩,⟨(R u57 Z2951 57),(R (R Z7472 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z685 14),Z4204,(R u14 Z685 14),(R u14 Z685 14)⟩,⟨(R Z1495 u85 85),Z6038,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2431,Z6941,Z2431,Z2431⟩,⟨Z3193,Z7743,Z3193,Z3193⟩⟩,⟨⟨Z883,Z4424,Z883,Z883⟩,⟨Z1622,(R (R Z6324 u44 44) u108 108),Z1622,Z1622⟩,⟨(R u116 Z2627 116),(R (R Z7121 u44 44) u108 108),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3326,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z933,Z4502,Z933,Z933⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6508 u44 44) u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2700,Z7158,Z2700,Z2700⟩⟩,⟨⟨(R Z298 u78 78),Z3617,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u21 Z1162 21),Z4722,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1972 37),Z6726,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u116 Z2886 116),Z7347,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R Z587 u44 44),Z3862,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1378 91),Z5750,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2313 101),(R (R Z6868 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7529,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z753,Z4266,Z753,Z753⟩,⟨(R u14 Z1516 14),Z6100,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨Z2470,Z6995,Z2470,Z2470⟩,⟨Z3233,(R (R Z7781 u44 44) u108 108),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1014 u24 24) u52 52),Z4546,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u36 Z1775 36),Z6570,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨(R Z2774 u38 38),(R (R Z7195 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u72 Z392 72),Z3670,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u88 Z1234 88),Z5008,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u72 Z2052 72),Z6759,(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R u116 (R u88 Z2904 88) 116),(R (R Z7382 u44 44) u108 108),(R u116 (R u88 Z2904 88) 116),(R u116 (R u88 Z2904 88) 116)⟩⟩,⟨⟨(R u14 Z619 14),Z3891,(R u14 Z619 14),(R u14 Z619 14)⟩,⟨(R u27 Z1397 27),(R (R Z5926 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2358,Z6901,Z2358,Z2358⟩,⟨(R u121 Z3132 121),(R (R Z7550 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z776,Z4334,Z776,Z776⟩,⟨(R Z1547 u78 78),(R (R Z6206 u44 44) u108 108),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2537,(R (R Z7019 u44 44) u108 108),Z2537,Z2537⟩,⟨Z3265,(R (R Z7820 u44 44) u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3509,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1046 21),Z4628,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1889 101),Z6610,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2804,Z7254,Z2804,Z2804⟩⟩,⟨⟨Z462,Z3752,Z462,Z462⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5443,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2150,Z6797,Z2150,Z2150⟩,⟨(R u121 Z2939 121),Z7450,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u14 Z673 14),Z4096,(R u14 Z673 14),(R u14 Z673 14)⟩,⟨(R u91 Z1429 91),Z5996,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2404,(R (R Z6925 u44 44) u108 108),Z2404,Z2404⟩,⟨Z3174,(R (R Z7715 u44 44) u108 108),Z3174,Z3174⟩⟩,⟨⟨Z813,Z4372,Z813,Z813⟩,⟨(R u27 Z1572 27),(R (R Z6268 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2583 116),Z7068,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3281⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,Z4676,Z1114,Z1114⟩,⟨(R u101 Z1933 101),(R (R Z6646 u44 44) u108 108),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2841,Z7281,Z2841,Z2841⟩⟩,⟨⟨(R Z511 u78 78),Z3814,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1351,Z5594,Z1351,Z1351⟩,⟨Z2207,Z6846,Z2207,Z2207⟩,⟨(R u57 Z2955 57),Z7477,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z689 14),Z4220,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1500,Z6060,Z1500,Z1500⟩,⟨Z2435,Z6948,Z2435,Z2435⟩,⟨Z3197,(R (R Z7749 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z901,Z4444,Z901,Z901⟩,⟨Z1629,Z6341,Z1629,Z1629⟩,⟨(R u116 Z2674 116),(R (R Z7130 u44 44) u108 108),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z941 27),Z4512,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6536,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2729 101),Z7173,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3632,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u88 Z1181 88),Z4730,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u101 Z1986 101),Z6737,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u116 Z2890 116),Z7356,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R Z591 u44 44),Z3868,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1382 91),Z5843,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),Z6876,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7534,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z761,Z4288,Z761,Z761⟩,⟨(R u14 Z1520 14),(R (R Z6141 u44 44) u108 108),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2477,Z7001,Z2477,Z2477⟩,⟨Z3241,Z7789,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3432,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1021 88),Z4592,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1814 u100 100),(R (R Z6576 u44 44) u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2781,Z7206,Z2781,Z2781⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z3694,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u88 Z1238 88),Z5053,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u121 Z2093 121),Z6771,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2924 57),(R (R Z7404 u44 44) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u14 Z628 14),Z4054,(R u14 Z628 14),(R u14 Z628 14)⟩,⟨(R u27 Z1401 27),Z5961,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2376,Z6909,Z2376,Z2376⟩,⟨(R u121 Z3142 121),Z7555,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u14 Z781 14),Z4344,(R u14 Z781 14),(R u14 Z781 14)⟩,⟨(R Z1551 u78 78),Z6226,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2565 u52 52),Z7024,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3269,(R (R Z7825 u44 44) u108 108),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3517,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4644,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1893 101),Z6622,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2810,(R (R Z7265 u44 44) u108 108),Z2810,Z2810⟩⟩,⟨⟨(R u14 Z478 14),Z3758,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5462,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2162,Z6801,Z2162,Z2162⟩,⟨(R u121 Z2943 121),(R (R Z7454 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z677 14),Z4110,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u21 Z1455 21),(R (R Z6002 u44 44) u108 108),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2415,Z6930,Z2415,Z2415⟩,⟨Z3181,Z7721,Z3181,Z3181⟩⟩,⟨⟨(R u72 Z823 72),Z4388,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u91 Z1586 91),Z6305,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2587,Z7076,Z2587,Z2587⟩,Z3285⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1134 88),Z4692,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u101 Z1937 101),Z6653,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2855,Z7299,Z2855,Z2855⟩⟩,⟨⟨(R u27 Z522 27),Z3824,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1356,Z5606,Z1356,Z1356⟩,⟨(R Z2219 u108 108),Z6851,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2975 121),Z7486,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u14 Z695 14),Z4232,(R u14 Z695 14),(R u14 Z695 14)⟩,⟨Z1504,Z6064,Z1504,Z1504⟩,⟨Z2443,(R (R Z6952 u44 44) u108 108),Z2443,Z2443⟩,⟨Z3201,Z7754,Z3201,Z3201⟩⟩,⟨⟨Z914,Z4460,Z914,Z914⟩,⟨(R u88 Z1640 88),Z6364,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u116 Z2680 116),Z7136,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z973 91),Z4527,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1737 u38 38),(R (R Z6544 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2740 101),Z7180,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u72 Z334 72),Z3639,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1193,Z4959,Z1193,Z1193⟩,⟨(R u101 Z1997 101),(R (R Z6741 u44 44) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u88 Z2895 88),(R (R Z7363 u44 44) u108 108),(R u88 Z2895 88),(R u88 Z2895 88)⟩⟩,⟨⟨Z603,Z3876,Z603,Z603⟩,⟨(R u91 Z1387 91),Z5850,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2335,Z6890,Z2335,Z2335⟩,⟨(R u116 Z3089 116),(R (R Z7539 u44 44) u108 108),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z766,Z4308,Z766,Z766⟩,⟨Z1530,Z6174,Z1530,Z1530⟩,⟨(R Z2484 u108 108),Z7006,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3251,(R (R Z7801 u44 44) u108 108),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u88 Z1028 88) 116),Z4604,(R u116 (R u88 Z1028 88) 116),(R u116 (R u88 Z1028 88) 116)⟩,⟨(R u36 Z1822 36),Z6594,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2794,Z7239,Z2794,Z2794⟩⟩,⟨⟨Z406,Z3713,Z406,Z406⟩,⟨(R u88 (R u72 Z1243 72) 88),Z5309,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u121 Z2106 121),(R (R Z6786 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2930 121),Z7434,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z656,Z4074,Z656,Z656⟩,⟨(R u91 Z1421 91),Z5969,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2380 u78 78),Z6914,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u121 Z3150 121),Z7694,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u14 Z793 14),Z4356,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R u27 Z1558 27),Z6249,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2573,Z7043,Z2573,Z2573⟩,⟨Z3273,Z7834,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3525,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1100 21),Z4659,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1897 101),(R (R Z6630 u44 44) u108 108),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2821,Z7270,Z2821,Z2821⟩⟩,⟨⟨Z499,Z3764,Z499,Z499⟩,⟨Z1329,Z5492,Z1329,Z1329⟩,⟨(R Z2166 u108 108),(R (R Z6832 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2947 57),Z7467,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z681 14),Z4118,(R u14 Z681 14),(R u14 Z681 14)⟩,⟨Z1477,Z6010,Z1477,Z1477⟩,⟨Z2424,Z6937,Z2424,Z2424⟩,⟨Z3186,Z7739,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z859 65),Z4404,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1596 91),Z6317,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2618 u52 52),Z7087,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3294⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3593,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1138,Z4708,Z1138,Z1138⟩,⟨(R u101 Z1941 101),Z6669,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2859,Z7310,Z2859,Z2859⟩⟩,⟨⟨(R u91 Z548 91),Z3837,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1365 27),Z5689,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2276,(R (R Z6856 u44 44) u108 108),Z2276,Z2276⟩,⟨(R u121 Z2979 121),Z7519,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z729,Z4244,Z729,Z729⟩,⟨(R u14 Z1508 14),(R (R Z6074 u44 44) u108 108),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2450,Z6982,Z2450,Z2450⟩,⟨Z3205,Z7766,Z3205,Z3205⟩⟩,⟨⟨Z922,Z4472,Z922,Z922⟩,⟨(R u88 Z1647 88),Z6370,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u116 Z2688 116),Z7146,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3319,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z930,Z4492,Z930,Z930⟩,⟨Z1659,Z6494,Z1659,Z1659⟩,⟨(R u116 (R Z2697 u100 100) 116),(R (R Z7155 u44 44) u108 108),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3614,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1148,Z4716,Z1148,Z1148⟩,⟨(R u37 Z1969 37),Z6723,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2880 u52 52),Z7343,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z565,Z3859,Z565,Z565⟩,⟨(R u27 Z1372 27),Z5747,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2307 101),(R (R Z6864 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7525,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z742,Z4256,Z742,Z742⟩,⟨Z1513,Z6082,Z1513,Z1513⟩,⟨Z2464,Z6992,Z2464,Z2464⟩,⟨Z3210,(R (R Z7777 u44 44) u108 108),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3380,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,Z4540,Z989,Z989⟩,⟨Z1763,Z6564,Z1763,Z1763⟩,⟨Z2766,Z7191,Z2766,Z2766⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z3663,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4984,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u36 Z2028 36),Z6756,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨(R u88 Z2901 88),(R (R Z7378 u44 44) u108 108),(R u88 Z2901 88),(R u88 Z2901 88)⟩⟩,⟨⟨(R Z615 u108 108),Z3883,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1393 91),Z5871,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u14 Z2348 14),Z6898,(R u14 Z2348 14),(R u14 Z2348 14)⟩,⟨(R u57 Z3106 57),(R (R Z7546 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z773,Z4326,Z773,Z773⟩,⟨Z1539,Z6198,Z1539,Z1539⟩,⟨(R u121 Z2516 121),Z7014,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3262,Z7807,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u88 Z1034 88) 116),Z4620,(R u116 (R u88 Z1034 88) 116),(R u116 (R u88 Z1034 88) 116)⟩,⟨(R u37 Z1883 37),(R (R Z6604 u44 44) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2801,(R (R Z7250 u44 44) u108 108),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z443 65),Z3743,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1254,Z5432,Z1254,Z1254⟩,⟨(R Z2140 u44 44),Z6792,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2935 121),(R (R Z7446 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z669 u78 78),Z4088,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u91 Z1426 91),Z5990,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2392,Z6922,Z2392,Z2392⟩,⟨Z3170,(R (R Z7705 u44 44) u108 108),Z3170,Z3170⟩⟩,⟨⟨Z810,Z4366,Z810,Z810⟩,⟨(R u27 Z1566 27),(R (R Z6265 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2580 116),Z7051,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3278⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3568,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1105 21),Z4668,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1903 101),(R (R Z6642 u44 44) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2831,(R (R Z7277 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R Z508 u78 78),Z3810,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1347,Z5568,Z1347,Z1347⟩,⟨(R Z2193 u44 44),(R (R Z6841 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2952 57),(R (R Z7473 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u14 Z686 14),Z4206,(R u14 Z686 14),(R u14 Z686 14)⟩,⟨Z1496,Z6042,Z1496,Z1496⟩,⟨Z2432,Z6943,Z2432,Z2432⟩,⟨Z3194,Z7745,Z3194,Z3194⟩⟩,⟨⟨Z894,Z4428,Z894,Z894⟩,⟨Z1625,Z6325,Z1625,Z1625⟩,⟨(R u116 Z2630 116),Z7126,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3327,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z934,Z4504,Z934,Z934⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6509,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2703 37),Z7160,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z300,Z3618,Z300,Z300⟩,⟨(R u21 Z1164 21),Z4724,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1973 37),Z6729,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2887,Z7353,Z2887,Z2887⟩⟩,⟨⟨(R Z588 u44 44),Z3863,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1379 91),Z5751,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),Z6869,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7530,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z754,Z4268,Z754,Z754⟩,⟨(R u14 Z1517 14),Z6132,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2471,Z6996,Z2471,Z2471⟩,⟨Z3234,Z7784,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3386,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1015 u24 24) u52 52),Z4548,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨Z1791,Z6572,Z1791,Z1791⟩,⟨(R Z2776 u38 38),Z7196,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z3689,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5022,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u72 Z2057 72),Z6762,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u88 Z2905 88),Z7385,(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨(R u14 Z621 14),Z3915,(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R u27 Z1398 27),Z5930,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2366,Z6902,Z2366,Z2366⟩,⟨(R u121 Z3136 121),(R (R Z7551 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z777,Z4336,Z777,Z777⟩,⟨Z1548,(R (R Z6208 u44 44) u108 108),Z1548,Z1548⟩,⟨Z2541,(R (R Z7020 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3266,(R (R Z7821 u44 44) u108 108),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3510,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1055 21),Z4632,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 Z1890 101),Z6611,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2805,Z7255,Z2805,Z2805⟩⟩,⟨⟨(R u14 Z471 14),Z3754,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5450,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2152,Z6798,Z2152,Z2152⟩,⟨(R u121 Z2940 121),Z7451,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u14 Z674 14),Z4100,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u91 Z1430 91),Z5998,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2406,Z6926,Z2406,Z2406⟩,⟨Z3175,(R (R Z7716 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u72 Z820 72),Z4374,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u91 Z1580 91),Z6269,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2584,Z7071,Z2584,Z2584⟩,Z3282⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1115,Z4680,Z1115,Z1115⟩,⟨(R u101 Z1934 101),(R (R Z6647 u44 44) u108 108),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2850,Z7293,Z2850,Z2850⟩⟩,⟨⟨Z512,Z3816,Z512,Z512⟩,⟨Z1352,Z5596,Z1352,Z1352⟩,⟨Z2211,Z6848,Z2211,Z2211⟩,⟨(R u57 Z2956 57),Z7478,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z690 14),Z4224,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨Z1501,Z6061,Z1501,Z1501⟩,⟨Z2437,Z6949,Z2437,Z2437⟩,⟨Z3198,(R (R Z7751 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z904,Z4448,Z904,Z904⟩,⟨(R Z1630 u24 24),Z6343,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u116 Z2675 116),Z7132,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),Z4520,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6538,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2732 101),Z7177,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3633,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u88 Z1182 88),Z4732,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u101 Z1987 101),Z6738,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u116 Z2891 116),Z7357,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z592,Z3873,Z592,Z592⟩,⟨(R u91 Z1383 91),Z5847,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2325,Z6877,Z2325,Z2325⟩,⟨(R Z3074 u52 52),Z7536,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z763,Z4292,Z763,Z763⟩,⟨Z1522,(R (R Z6142 u44 44) u108 108),Z1522,Z1522⟩,⟨Z2481,(R (R Z7002 u44 44) u108 108),Z2481,Z2481⟩,⟨Z3245,(R (R Z7797 u44 44) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u88 Z1022 88) 116),Z4594,(R u116 (R u88 Z1022 88) 116),(R u116 (R u88 Z1022 88) 116)⟩,⟨(R Z1815 u100 100),Z6577,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2784,Z7207,Z2784,Z2784⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3696,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z5264,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u121 Z2096 121),(R (R Z6772 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2926 57),Z7405,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z630,Z4062,Z630,Z630⟩,⟨(R u27 Z1402 27),Z5962,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2377 u78 78),(R (R Z6910 u44 44) u108 108),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u121 Z3143 121),Z7688,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z783,Z4348,Z783,Z783⟩,⟨(R Z1552 u78 78),Z6233,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u116 Z2568 116),Z7025,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3270,(R (R Z7830 u44 44) u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z87,Z3519,Z87,Z87⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4648,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1894 101),Z6623,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2811,Z7266,Z2811,Z2811⟩⟩,⟨⟨Z488,Z3760,Z488,Z488⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5463,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2163,Z6803,Z2163,Z2163⟩,⟨(R u121 Z2944 121),(R (R Z7461 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z678 14),Z4112,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u21 Z1461 21),(R (R Z6004 u44 44) u108 108),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2417,Z6932,Z2417,Z2417⟩,⟨Z3182,(R (R Z7734 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R Z826 u78 78),Z4394,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u91 Z1590 91),Z6306,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2592,Z7079,Z2592,Z2592⟩,Z3288⟩⟩,⟨⟨⟨Z141,Z3579,Z141,Z141⟩,⟨(R u88 Z1135 88),Z4696,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u101 Z1938 101),Z6664,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2856,(R (R Z7300 u44 44) u108 108),Z2856,Z2856⟩⟩,⟨⟨(R u27 Z531 27),Z3828,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1357,Z5607,Z1357,Z1357⟩,⟨(R Z2220 u108 108),Z6853,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2976 121),Z7512,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z724,Z4236,Z724,Z724⟩,⟨Z1505,Z6066,Z1505,Z1505⟩,⟨Z2444,Z6953,Z2444,Z2444⟩,⟨Z3202,Z7756,Z3202,Z3202⟩⟩,⟨⟨Z916,Z4464,Z916,Z916⟩,⟨(R u88 Z1641 88),Z6365,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u116 Z2682 116),(R (R Z7138 u44 44) u108 108),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z4528,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1759 u100 100),Z6548,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2748 u85 85),(R (R Z7181 u44 44) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u72 Z335 72),Z3641,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1194,Z4962,Z1194,Z1194⟩,⟨(R u101 Z1998 101),Z6743,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u116 Z2896 116),(R (R Z7370 u44 44) u108 108),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z605,Z3879,Z605,Z605⟩,⟨(R u91 Z1388 91),Z5851,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u14 Z2339 14),Z6891,(R u14 Z2339 14),(R u14 Z2339 14)⟩,⟨(R u116 Z3093 116),Z7540,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z768,Z4312,Z768,Z768⟩,⟨Z1531,Z6190,Z1531,Z1531⟩,⟨Z2485,Z7007,Z2485,Z2485⟩,⟨Z3257,(R (R Z7802 u44 44) u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3472,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1029,Z4608,Z1029,Z1029⟩,⟨(R u36 Z1825 36),Z6596,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2796,(R (R Z7241 u44 44) u108 108),Z2796,Z2796⟩⟩,⟨⟨(R u1 Z411 1),Z3716,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5366,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2112,Z6787,Z2112,Z2112⟩,⟨(R u121 Z2931 121),(R (R Z7437 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z660,Z4076,Z660,Z660⟩,⟨(R u91 Z1422 91),Z5970,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2381 u78 78),Z6915,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3155,Z7695,Z3155,Z3155⟩⟩,⟨⟨Z796,Z4358,Z796,Z796⟩,⟨(R u27 Z1559 27),Z6254,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2574,Z7044,Z2574,Z2574⟩,⟨Z3274,Z7835,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3539,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1101 21),Z4660,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1898 101),(R (R Z6631 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2824,(R (R Z7272 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨Z500,Z3780,Z500,Z500⟩,⟨Z1330,Z5493,Z1330,Z1330⟩,⟨(R Z2167 u108 108),Z6833,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z2948 57),(R (R Z7468 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z682 14),Z4120,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨Z1483,Z6018,Z1483,Z1483⟩,⟨Z2427,Z6938,Z2427,Z2427⟩,⟨Z3187,Z7740,Z3187,Z3187⟩⟩,⟨⟨(R u65 Z866 65),Z4408,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1597 91),Z6318,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2621 116),(R (R Z7088 u44 44) u108 108),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3295⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3595,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1139,Z4710,Z1139,Z1139⟩,⟨(R u37 Z1959 37),Z6702,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2861,Z7311,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z550 91),Z3839,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1367 27),Z5734,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u37 Z2278 37),Z6857,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2980 121),Z7520,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z731,Z4246,Z731,Z731⟩,⟨Z1509,(R (R Z6075 u44 44) u108 108),Z1509,Z1509⟩,⟨Z2451,Z6983,Z2451,Z2451⟩,⟨Z3206,(R (R Z7769 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨Z924,Z4480,Z924,Z924⟩,⟨Z1648,(R (R Z6374 u44 44) u108 108),Z1648,Z1648⟩,⟨(R u116 Z2691 116),Z7147,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3321,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z931,Z4498,Z931,Z931⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6505 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R (R Z7156 u44 44) u108 108),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨Z247,Z3615,Z247,Z247⟩,⟨(R u21 Z1160 21),Z4718,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1970 37),(R (R Z6724 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2884 u24 24) u52 52),Z7344,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨Z576,Z3860,Z576,Z576⟩,⟨(R u27 Z1374 27),Z5748,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2310 101),(R (R Z6866 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7526,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z744,Z4260,Z744,Z744⟩,⟨(R u14 Z1514 14),Z6084,(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨Z2465,Z6993,Z2465,Z2465⟩,⟨Z3211,(R (R Z7779 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1011 u24 24) u52 52),Z4542,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1765,Z6566,Z1765,Z1765⟩,⟨Z2768,Z7192,Z2768,Z2768⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3665,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u88 Z1231 88),Z4995,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6757 u44 44) u108 108),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u116 Z2902 116),(R (R Z7380 u44 44) u108 108),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R Z616 u108 108),Z3884,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1395 27),Z5872,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2350 u38 38),Z6899,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3112 57),(R (R Z7547 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z774,Z4327,Z774,Z774⟩,⟨Z1541,Z6199,Z1541,Z1541⟩,⟨(R u121 Z2523 121),(R (R Z7016 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3263,Z7811,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1035 116),Z4622,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1885 37),Z6605,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2802,Z7251,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z450 65),Z3746,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5439,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2141 u44 44),Z6795,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2936 121),Z7447,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z670,Z4092,Z670,Z670⟩,⟨(R u91 Z1427 91),Z5992,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2401,Z6923,Z2401,Z2401⟩,⟨Z3172,(R (R Z7712 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨(R u72 Z811 72),Z4367,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u27 Z1570 27),(R (R Z6266 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2581 116),Z7058,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3279⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3569,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1112,Z4670,Z1112,Z1112⟩,⟨(R u101 Z1904 101),(R (R Z6644 u44 44) u108 108),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2837,Z7278,Z2837,Z2837⟩⟩,⟨⟨Z509,Z3811,Z509,Z509⟩,⟨Z1348,Z5571,Z1348,Z1348⟩,⟨(R Z2194 u44 44),Z6843,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2953 57),Z7474,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z687 14),Z4210,(R u14 Z687 14),(R u14 Z687 14)⟩,⟨(R Z1498 u85 85),Z6044,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2433,Z6944,Z2433,Z2433⟩,⟨Z3195,Z7746,Z3195,Z3195⟩⟩,⟨⟨Z896,Z4436,Z896,Z896⟩,⟨(R Z1627 u24 24),Z6326,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2632,Z7128,Z2632,Z2632⟩,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3331,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,Z4506,Z935,Z935⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6512,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7161,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z317,Z3619,Z317,Z317⟩,⟨Z1167,Z4726,Z1167,Z1167⟩,⟨(R u37 Z1974 37),Z6733,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2888,Z7354,Z2888,Z2888⟩⟩,⟨⟨(R Z589 u44 44),Z3864,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1380 91),Z5752,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),Z6872,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7532 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z757,Z4272,Z757,Z757⟩,⟨Z1518,Z6134,Z1518,Z1518⟩,⟨Z2475,Z6998,Z2475,Z2475⟩,⟨Z3239,Z7785,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z35,Z3388,Z35,Z35⟩,⟨Z1018,Z4550,Z1018,Z1018⟩,⟨(R Z1812 u100 100),(R (R Z6573 u44 44) u108 108),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2777 u38 38),Z7197,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u72 Z394 72),Z3690,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u88 Z1236 88),Z5038,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R Z2058 u100 100),Z6769,(R Z2058 u100 100),(R Z2058 u100 100)⟩,⟨(R u57 Z2915 57),Z7401,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u14 Z622 14),Z3931,(R u14 Z622 14),(R u14 Z622 14)⟩,⟨(R u27 Z1399 27),Z5954,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2367,Z6906,Z2367,Z2367⟩,⟨(R u121 Z3137 121),Z7552,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u14 Z778 14),Z4338,(R u14 Z778 14),(R u14 Z778 14)⟩,⟨(R Z1549 u78 78),Z6209,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2560,(R (R Z7021 u44 44) u108 108),Z2560,Z2560⟩,⟨Z3267,(R (R Z7822 u44 44) u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3512,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4636,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1891 101),Z6618,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2806,(R (R Z7258 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u14 Z472 14),Z3756,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5452,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2160,(R (R Z6799 u44 44) u108 108),Z2160,Z2160⟩,⟨(R u121 Z2941 121),Z7452,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u14 Z675 14),Z4104,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1446,Z6000,Z1446,Z1446⟩,⟨Z2407,Z6927,Z2407,Z2407⟩,⟨Z3178,(R (R Z7717 u44 44) u108 108),Z3178,Z3178⟩⟩,⟨⟨(R u72 Z821 72),Z4376,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u91 Z1584 91),Z6270,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2585,Z7072,Z2585,Z2585⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1132 88),Z4684,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u101 Z1935 101),(R (R Z6648 u44 44) u108 108),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2853,Z7296,Z2853,Z2853⟩⟩,⟨⟨(R u27 Z515 27),Z3817,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1354,Z5599,Z1354,Z1354⟩,⟨Z2214,(R (R Z6849 u44 44) u108 108),Z2214,Z2214⟩,⟨(R u121 Z2973 121),Z7481,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u14 Z691 14),Z4226,(R u14 Z691 14),(R u14 Z691 14)⟩,⟨Z1502,Z6062,Z1502,Z1502⟩,⟨Z2438,Z6950,Z2438,Z2438⟩,⟨Z3199,(R (R Z7752 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z906,Z4452,Z906,Z906⟩,⟨(R Z1631 u24 24),Z6357,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 Z2677 116),Z7134,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3343,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z954 27),Z4524,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1712,Z6540,Z1712,Z1712⟩,⟨(R u101 Z2734 101),Z7178,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3635,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u88 Z1183 88),Z4933,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u101 Z1995 101),Z6739,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u116 (R u88 Z2892 88) 116),Z7359,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨Z593,Z3874,Z593,Z593⟩,⟨(R u91 Z1384 91),Z5848,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2329,Z6885,Z2329,Z2329⟩,⟨(R (R Z3076 u44 44) u52 52),Z7537,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z764,Z4300,Z764,Z764⟩,⟨Z1527,(R (R Z6144 u44 44) u108 108),Z1527,Z1527⟩,⟨(R Z2482 u108 108),Z7003,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3246,(R (R Z7798 u44 44) u108 108),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1026 88),Z4596,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1817,Z6581,Z1817,Z1817⟩,⟨Z2788,(R (R Z7208 u44 44) u108 108),Z2788,Z2788⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z3708,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u88 Z1240 88),Z5294,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u121 Z2100 121),Z6783,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2928 57),Z7408,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z634,Z4064,Z634,Z634⟩,⟨(R u27 Z1403 27),Z5965,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2378 u78 78),Z6911,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u121 Z3144 121),(R (R Z7690 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z784,Z4352,Z784,Z784⟩,⟨Z1553,Z6234,Z1553,Z1553⟩,⟨(R u116 Z2570 116),Z7028,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3271,(R (R Z7831 u44 44) u108 108),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z88,Z3521,Z88,Z88⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4652,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1895 101),Z6624,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2813,Z7267,Z2813,Z2813⟩⟩,⟨⟨Z489,Z3762,Z489,Z489⟩,⟨Z1307,Z5490,Z1307,Z1307⟩,⟨(R Z2164 u108 108),Z6829,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2945 121),Z7462,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u14 Z679 14),Z4114,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨Z1470,Z6005,Z1470,Z1470⟩,⟨Z2418,Z6935,Z2418,Z2418⟩,⟨Z3183,Z7735,Z3183,Z3183⟩⟩,⟨⟨Z830,Z4396,Z830,Z830⟩,⟨(R u91 Z1591 91),Z6308,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2594,Z7080,Z2594,Z2594⟩,Z3291⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3589,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u88 Z1136 88),Z4700,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u101 Z1939 101),Z6665,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2857,Z7301,Z2857,Z2857⟩⟩,⟨⟨(R u91 Z541 91),Z3829,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1358,Z5634,Z1358,Z1358⟩,⟨(R Z2221 u108 108),Z6854,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2977 121),Z7513,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z726,Z4240,Z726,Z726⟩,⟨(R u14 Z1506 14),Z6070,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2445,Z6957,Z2445,Z2445⟩,⟨Z3203,Z7757,Z3203,Z3203⟩⟩,⟨⟨Z918,Z4468,Z918,Z918⟩,⟨(R u88 Z1643 88),Z6366,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u116 Z2684 116),Z7139,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z979 91),Z4532,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1760 u100 100),Z6552,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2753,Z7182,Z2753,Z2753⟩⟩,⟨⟨Z352,Z3642,Z352,Z352⟩,⟨(R Z1200 u85 85),Z4964,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1999 101),Z6745,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u116 Z2897 116),Z7371,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z612,Z3880,Z612,Z612⟩,⟨(R u91 Z1389 91),Z5852,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2341,Z6893,Z2341,Z2341⟩,⟨(R u116 Z3096 116),Z7541,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z770,Z4320,Z770,Z770⟩,⟨Z1533,Z6194,Z1533,Z1533⟩,⟨(R Z2486 u108 108),(R (R Z7009 u44 44) u108 108),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3258,Z7803,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3475,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1030 116),Z4612,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u36 Z1831 36),Z6597,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2797,Z7242,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z434 65),Z3719,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z5399,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2117,Z6788,Z2117,Z2117⟩,⟨(R u121 Z2932 121),Z7438,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z665 u78 78),Z4078,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u91 Z1423 91),Z5973,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2382,Z6917,Z2382,Z2382⟩,⟨Z3158,Z7696,Z3158,Z3158⟩⟩,⟨⟨(R Z802 u8 8),Z4360,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1560 27),Z6256,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2577,Z7045,Z2577,Z2577⟩,⟨Z3275,Z7836,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3563,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1102 21),Z4662,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1899 101),(R (R Z6632 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2827,(R (R Z7273 u44 44) u108 108),Z2827,Z2827⟩⟩,⟨⟨Z501,Z3784,Z501,Z501⟩,⟨Z1331,Z5503,Z1331,Z1331⟩,⟨Z2168,Z6837,Z2168,Z2168⟩,⟨(R u57 Z2949 57),(R (R Z7469 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u14 Z683 14),Z4194,(R u14 Z683 14),(R u14 Z683 14)⟩,⟨Z1489,Z6025,Z1489,Z1489⟩,⟨Z2429,(R (R Z6939 u44 44) u108 108),Z2429,Z2429⟩,⟨Z3188,(R (R Z7741 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z872 65),Z4412,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1598 91),(R (R Z6321 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2623 116),Z7089,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3296⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3596,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1140,Z4712,Z1140,Z1140⟩,⟨(R u37 Z1960 37),Z6720,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2862,Z7312,Z2862,Z2862⟩⟩,⟨⟨(R u91 Z554 91),Z3841,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1368 27),Z5735,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2285 37),Z6860,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2981 121),Z7522,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z732,Z4248,Z732,Z732⟩,⟨(R u14 Z1510 14),(R (R Z6076 u44 44) u108 108),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2455,(R (R Z6985 u44 44) u108 108),Z2455,Z2455⟩,⟨Z3207,Z7770,Z3207,Z3207⟩⟩,⟨⟨Z926,Z4484,Z926,Z926⟩,⟨(R u88 Z1650 88),Z6377,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z7150,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3315⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34824 ok34824)
