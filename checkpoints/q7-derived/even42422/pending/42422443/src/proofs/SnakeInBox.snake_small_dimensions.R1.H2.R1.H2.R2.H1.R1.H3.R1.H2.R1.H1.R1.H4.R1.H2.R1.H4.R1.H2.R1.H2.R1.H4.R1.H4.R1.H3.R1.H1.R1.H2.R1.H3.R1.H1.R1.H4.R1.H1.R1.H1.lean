import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s39108 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023611969) (lf 6272586616372495335436) (lf 57349)) (node (lf 123708011454617) (lf 1135023663659057236) (lf 738678305724858400) (lf 123708011454617)) (node (lf 94905178124558541550665754) (lf 8265042150715703230492) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010313305) (lf 846775145632071692) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 3020136461) (lf 3424537) (lf 8707863078881247084556) (lf 3020136461)) (node (lf 97318121824393) (lf 95668786282536) (lf 140748495257636) (lf 97318121824393)) (node (lf 1564735) (lf 8855337967672552390696) (lf 1564735) (lf 1564735)) (node (lf 15906726115) (lf 1112518861070893088) (lf 15906726115) (lf 15906726115))) (node (node (lf 48929945329673) (lf 3178861) (lf 15838576654) (lf 48929945329673)) (node (lf 103915728511117) (lf 123158724870216) (lf 8707854091473201627184) (lf 103915728511117)) (node (lf 1695883) (lf 8412616113201252728878) (lf 1695883) (lf 1695883)) (node (lf 16175194289) (lf 1153043562411065438) (lf 16175194289) (lf 16175194289))) (node (node (lf 103914386186381) (lf 864776899690758172) (lf 8707854076080038838292) (lf 103914386186381)) (node (lf 1080969475564880040) (lf 9150359763266782461976) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 53332287234073) (lf 8265105231896812109908) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980598971) (lf 8191093033839028895752) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1335443) (lf 141304358969569) (lf 8117288045344570212364) (lf 1335443)) (node (lf 1351717) (lf 86871619387416) (lf 8707655924293503942688) (lf 1351717)) (node (lf 35738222026805) (lf 9298194926834138529820) (lf 35738222026805) (lf 35738222026805)) (node (lf 17248821409) (lf 1153057303689166860) (lf 17248821409) (lf 17248821409))) (node (node (lf 14161191059) (lf 3309861) (lf 765696601867108366) (lf 14161191059)) (node (lf 1342104577880981547) (lf 102266124582956) (lf 8117360119431282688042) (lf 1342104577880981547)) (node (lf 17114325179) (lf 8855473075661373751336) (lf 17114325179) (lf 17114325179)) (node (lf 132507057873069) (lf 1112511165160472618) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1269787) (lf 3219847) (lf 693635712381304852) (lf 1269787)) (node (lf 61026184060943) (lf 136353804124246) (lf 8707854098070271393852) (lf 61026184060943)) (node (lf 15034073288) (lf 9298023803242437673012) (lf 15034073288) (lf 15034073288)) (node (lf 2056419) (lf 8707493781512778776584) (lf 2056419) (lf 2056419))) (node (node (lf 8117414157133615939724) (lf 900806796221415454) (lf 9445453626350655242266) (lf 8117414157133615939724)) (node (lf 134702859460757) (lf 8855401009271242670104) (lf 134702859460757) (lf 134702859460757)) (node (lf 68725987057749) (lf 9372063005305799114848) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768237) (lf 8191147077034557440008) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1220741) (lf 9482770506747171569856) (lf 8117333081340843999244) (lf 1220741)) (node (lf 125905692598437) (lf 139648178307096) (lf 1062937480238137376) (lf 125905692598437)) (node (lf 33538661785629) (lf 8855220868584682405918) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906676901) (lf 129754385448974) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516339626131) (lf 3424567) (lf 1062937480237678606) (lf 99516339626131)) (node (lf 33538393350187) (lf 123156980039726) (lf 999892582073565226) (lf 33538393350187)) (node (lf 106115691421857) (lf 8264952087519248678956) (lf 106115691421857) (lf 106115691421857)) (node (lf 69826572574767) (lf 1153018270221000752) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 8043618172539944263818) (lf 11543863340) (lf 738671708655091732) (lf 8043618172539944263818)) (node (lf 1071961176664260774) (lf 138554572243056) (lf 140753461313646) (lf 1071961176664260774)) (node (lf 121510330785941) (lf 8265042170506912530496) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114389) (lf 81372987424776) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365609119) (lf 900814492802809900) (lf 8191147086930162090010) (lf 122608365609119)) (node (lf 1466519) (lf 7379454319987958022172) (lf 1466519) (lf 1466519)) (node (lf 1135030266232520860) (lf 806229004821676040) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513899808129212) (lf 1071931485487562760) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 9740205152083657170948) (lf 3178765) (lf 8781496932788888633356) (lf 9740205152083657170948)) (node (lf 11745435815) (lf 92369580261406) (lf 96768029491236) (lf 11745435815)) (node (lf 139100906021021) (lf 9150368779262130241576) (lf 139100906021021) (lf 139100906021021)) (node (lf 7584145449) (lf 1112492472388780058) (lf 7584145449) (lf 7584145449))) (node (node (lf 1237015) (lf 3408215) (lf 1153014971685486606) (lf 1237015)) (node (lf 59927477723173) (lf 123157785346106) (lf 8117414165925346115632) (lf 59927477723173)) (node (lf 9445602264933595480224) (lf 9150539918246993887276) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9372022478413690945710) (lf 16577839214) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 51129505521685) (lf 711652313336627224) (lf 103364025614356) (lf 51129505521685)) (node (lf 11216124835161333678120) (lf 6346391613663047041048) (lf 9445795937305731367006) (lf 11216124835161333678120)) (node (lf 53332287348821) (lf 8265105225299742343240) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121131097) (lf 8781343808202534502408) (lf 8121131097) (lf 8121131097))) (node (node (lf 53330676293661) (lf 1080959577409585198) (lf 1062934181703254042) (lf 53330676293661)) (node (lf 8120639513) (lf 6641611578635998052380) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862815) (lf 1153057303420731400) (lf 140202833862815) (lf 140202833862815)) (node (lf 140203773386943) (lf 76971719639052) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 286727) (lf 70926889525345) (lf 693631314334793740) (lf 286727)) (node (lf 1008911880453079196) (lf 1144031962425442390) (lf 6936741471616401489952) (lf 1008911880453079196)) (node (lf 138001394393259) (lf 9150539909450900865052) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095537184) (lf 76971719942156) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 94567463469188) (lf 3244315) (lf 9445795892225754628108) (lf 94567463469188)) (node (lf 101716705222793) (lf 109962437656616) (lf 1071946878650351652) (lf 101716705222793)) (node (lf 8523358271) (lf 9150539916047970631720) (lf 8523358271) (lf 8523358271)) (node (lf 16846282987) (lf 806241101328810020) (lf 16846282987) (lf 16846282987))) (node (node (lf 84122774184073) (lf 3342701) (lf 122052099637262) (lf 84122774184073)) (node (lf 130304812884133) (lf 138551887888456) (lf 8781650074967428808752) (lf 130304812884133)) (node (lf 128657491869834) (lf 8486529190285791756334) (lf 128657491869834) (lf 128657491869834)) (node (lf 17248952497) (lf 1153051258992459884) (lf 17248952497) (lf 17248952497))) (node (node (lf 103914654638229) (lf 1008892087766876188) (lf 8781650059574266019860) (lf 103914654638229)) (node (lf 1482931) (lf 8855247886883911794712) (lf 1482931) (lf 1482931)) (node (lf 103972048137830297449857048) (lf 9298194957620464107604) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16846250171) (lf 6494019600652427411464) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483101701) (lf 141304358772929) (lf 6272631652368769122316) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 98966247473176) (lf 846764696781946912) (lf 88253503491431971867082756)) (node (lf 33539064504365) (lf 9298275991627431346204) (lf 33539064504365) (lf 33539064504365)) (node (lf 15369789603) (lf 98417699536910) (lf 15369789603) (lf 15369789603))) (node (node (lf 7748434236364146507923) (lf 3260715) (lf 84668301131790) (lf 7748434236364146507923)) (node (lf 102815948431523) (lf 117659287601196) (lf 103365502009386) (lf 102815948431523)) (node (lf 1581121) (lf 9298275998224501112872) (lf 1581121) (lf 1581121)) (node (lf 139104396091621) (lf 846775148047990832) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10404224882845128286226) (lf 3441021) (lf 8781343814799604269076) (lf 10404224882845128286226)) (node (lf 97318524510375) (lf 136354475212896) (lf 15838576728) (lf 97318524510375)) (node (lf 5839167571) (lf 8855301948771138011194) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 720650709317566472) (lf 1859763) (lf 1859763))) (node (node (lf 18144022454287) (lf 1026907585788018718) (lf 8117306067439661121562) (lf 18144022454287)) (node (lf 9002857885867424759956) (lf 9150593950447406153752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12839492374438441811996) (lf 9150666049822886068324) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067049149) (lf 846751502642413576) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1543626759) (lf 3162371) (lf 6936768482219049484300) (lf 1543626759)) (node (lf 99517413499013) (lf 95667980976156) (lf 8707854082677108604960) (lf 99517413499013)) (node (lf 95507501207548606221221916) (lf 8412724190796216795166) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7449927719) (lf 806237801720135700) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339658901) (lf 3178813) (lf 846766893925957646) (lf 99516339658901)) (node (lf 24741897609229) (lf 136351119769646) (lf 8191345254109859774506) (lf 24741897609229)) (node (lf 141300197744801) (lf 8855274919476792344620) (lf 141300197744801) (lf 141300197744801)) (node (lf 140203907735787) (lf 990895284127760444) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 18143888236565) (lf 12886040640) (lf 765693306419363860) (lf 18143888236565)) (node (lf 62125695688749) (lf 139654889193596) (lf 1153042459476590680) (lf 62125695688749)) (node (lf 134705007206549) (lf 9150548936441364922432) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549813) (lf 8707529810309797806088) (lf 16980549813) (lf 16980549813))) (node (node (lf 999887088878043286) (lf 1035922481624170540) (lf 103364428267546) (lf 999887088878043286)) (node (lf 1368215) (lf 8486258964412544385052) (lf 1368215) (lf 1368215)) (node (lf 69825498701911) (lf 1112482575576023048) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023726687) (lf 8781641045777941495816) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 110511187370117) (lf 3293453) (lf 129751768203276) (lf 110511187370117)) (node (lf 15503515811) (lf 102265185058846) (lf 8707655926492527198244) (lf 15503515811)) (node (lf 106115557073053) (lf 9297969753449839362088) (lf 106115557073053) (lf 106115557073053)) (node (lf 8121098341) (lf 135800021516314) (lf 8121098341) (lf 8121098341))) (node (node (lf 10671562903) (lf 3195229) (lf 990888681219162126) (lf 10671562903)) (node (lf 103915728511147) (lf 136351925076026) (lf 11811881008) (lf 103915728511147)) (node (lf 14295834757) (lf 9150593961442522431532) (lf 14295834757) (lf 14295834757)) (node (lf 8657969263) (lf 122057803939928) (lf 8657969263) (lf 8657969263))) (node (node (lf 33537050976269) (lf 900803497686532120) (lf 8781496937186935144468) (lf 33537050976269)) (node (lf 132503030849709) (lf 7822131139562495524888) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769431) (lf 8855446071655795523656) (lf 66526963769431) (lf 66526963769431)) (node (lf 140754200477940) (lf 87970057289736) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10625756967207516225564) (lf 954865384912748602) (lf 8707854079378573721626) (lf 10625756967207516225564)) (node (lf 16711622837) (lf 7084360458003596869660) (lf 16711622837) (lf 16711622837)) (node (lf 8265145767599913156766) (lf 1112470481216372748) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445881518900173848766) (lf 5903624713299868942348) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1138821) (lf 70926621089857) (lf 8781343810401557757964) (lf 1138821)) (node (lf 2885984291) (lf 1144037459983581280) (lf 8191120068630932701216) (lf 2885984291)) (node (lf 138001528610971) (lf 8486511165991677591580) (lf 138001528610971) (lf 138001528610971)) (node (lf 141302345490653) (lf 1112510063635562508) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 148436083138566) (lf 3178785) (lf 792714901499052046) (lf 148436083138566)) (node (lf 828755251310133384) (lf 125355600674856) (lf 8781641061171104284708) (lf 828755251310133384)) (node (lf 8523341871) (lf 8412724196293774934056) (lf 8523341871) (lf 8523341871)) (node (lf 9224444023324234498218) (lf 1112510065246175268) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 101715094446217) (lf 3342703) (lf 1062971565098647566) (lf 101715094446217)) (node (lf 8707709976289488486564) (lf 125358553464916) (lf 120958896275516) (lf 8707709976289488486564)) (node (lf 1827023) (lf 9150666020136072118318) (lf 1827023) (lf 1827023)) (node (lf 2056437) (lf 5903588682303826657288) (lf 2056437) (lf 2056437))) (node (node (lf 121508719763613) (lf 1134992877333479452) (lf 6493974574551758274586) (lf 121508719763613)) (node (lf 1482805) (lf 8265042148516679974936) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 9150666042126304673878) (lf 14832853147) (lf 14832853147)) (node (lf 70926889558109) (lf 8117333079141820743688) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 9463472261) (lf 141304224686273) (lf 738667310608580620) (lf 9463472261)) (node (lf 88255274414894044227608580) (lf 116558433779736) (lf 8781496943784004911136) (lf 88255274414894044227608580)) (node (lf 68723570860077) (lf 7084306415907579953182) (lf 68723570860077) (lf 68723570860077)) (node (lf 1053968771944571042) (lf 135802302988302) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 83417800140907063963435012) (lf 3211569) (lf 1153006175592333326) (lf 83417800140907063963435012)) (node (lf 129205167022243) (lf 136350985551916) (lf 8781496949281563050026) (lf 129205167022243)) (node (lf 70922862567457) (lf 8264925065921484406828) (lf 70922862567457) (lf 70922862567457)) (node (lf 1135039063399416036) (lf 135801497911344) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1270046982769172498) (lf 3408255) (lf 87970862596116) (lf 1270046982769172498)) (node (lf 131404458762415) (lf 136354743648356) (lf 129757136912476) (lf 131404458762415)) (node (lf 14698602707) (lf 9150539925943575281722) (lf 14698602707) (lf 14698602707)) (node (lf 8389599349) (lf 846751500762988552) (lf 8389599349) (lf 8389599349))) (node (node (lf 52231030448159) (lf 1144001176099864606) (lf 6936741468317866606618) (lf 52231030448159)) (node (lf 93696104730989123072213014) (lf 7895918118056491204636) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053766869) (lf 9372081023002843512934) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224522429) (lf 120955406614536) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 91269532549255) (lf 3293443) (lf 8191147079233580695564) (lf 91269532549255)) (node (lf 8412526040113757855906) (lf 116558702215196) (lf 9445732852826087604256) (lf 8412526040113757855906)) (node (lf 106115557187765) (lf 6641602578033813061672) (lf 106115557187765) (lf 106115557187765)) (node (lf 135255904018598) (lf 135799618863124) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 117110136316053) (lf 3350935) (lf 1062939679260966926) (lf 117110136316053)) (node (lf 59926403964941) (lf 105565196386356) (lf 8707863095373921501226) (lf 59926403964941)) (node (lf 141300197728433) (lf 8855301941074556616748) (lf 141300197728433) (lf 141300197728433)) (node (lf 140203907735759) (lf 2023512) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 15944730714125) (lf 15033524320) (lf 9445498659048394145812) (lf 15944730714125)) (node (lf 35737416605737) (lf 7084252369413516525592) (lf 1153051255569743960) (lf 35737416605737)) (node (lf 52232775721043) (lf 9298167925027583557696) (lf 52232775721043) (lf 52232775721043)) (node (lf 991351) (lf 6051225685288554807304) (lf 991351) (lf 991351))) (node (node (lf 1318945) (lf 1144008872681259052) (lf 8781496940485470027802) (lf 1318945)) (node (lf 1515577) (lf 6420241642551826022428) (lf 1515577) (lf 1515577)) (node (lf 1576312652513853470) (lf 16577003528) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 115457138711701987074490430) (lf 9445732839631948070920) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 900812293645844612) (lf 3260687) (lf 999876089399148556) (lf 900812293645844612)) (node (lf 8486285992611741450374) (lf 117658348077086) (lf 8117414159328276348964) (lf 8486285992611741450374)) (node (lf 139100905971885) (lf 9297996775047603634216) (lf 139100905971885) (lf 139100905971885)) (node (lf 8120999977) (lf 806237802525442080) (lf 8120999977) (lf 8120999977))) (node (node (lf 14429642899) (lf 3318163) (lf 1153018270220419086) (lf 14429642899)) (node (lf 95119232770189) (lf 123158187999296) (lf 130853695766576) (lf 95119232770189)) (node (lf 15302459524) (lf 9150666019036560490540) (lf 15302459524) (lf 15302459524)) (node (lf 7584194609) (lf 130849266401331) (lf 7584194609) (lf 7584194609))) (node (node (lf 85837127663781805736280084) (lf 1080947482781679640) (lf 129752305074196) (lf 85837127663781805736280084)) (node (lf 106114751766697) (lf 9150296712871999160344) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526426882073) (lf 8486529204579442917448) (lf 66526426882073) (lf 66526426882073)) (node (lf 140754200477880) (lf 8707583853505326350344) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 106113677910173) (lf 1135009370007896122) (lf 8781650062872800903194) (lf 106113677910173)) (node (lf 12416524441) (lf 9297969746852769595420) (lf 12416524441) (lf 12416524441)) (node (lf 9371950412022486253726) (lf 1112477078286237708) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023841393) (lf 81373255860236) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1204359) (lf 141304359002361) (lf 6493974566855176880140) (lf 1204359)) (node (lf 11476983971) (lf 1135043454868357240) (lf 96767761055776) (lf 11476983971)) (node (lf 9224227824150620029082) (lf 8486529180390187106332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490593) (lf 1112518859728715788) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1204243) (lf 3178789) (lf 990873288056143886) (lf 1204243)) (node (lf 25841543503907) (lf 138549740404776) (lf 9445804912619148918820) (lf 25841543503907)) (node (lf 12953575583) (lf 9298167911833444024360) (lf 12953575583) (lf 12953575583)) (node (lf 68726792429613) (lf 1153019921904435236) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 828750302635278484) (lf 3424633) (lf 1153052355081388046) (lf 828750302635278484)) (node (lf 8707709976289488437388) (lf 139652204838996) (lf 140750105870396) (lf 8707709976289488437388)) (node (lf 16174932169) (lf 8855274923874838855732) (lf 16174932169) (lf 16174932169)) (node (lf 2056439) (lf 6936606350433440595976) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730829) (lf 783713205909569566) (lf 8117288053041151606810) (lf 121508719730829)) (node (lf 103916265447573) (lf 8412670144302153367576) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569883) (lf 9150666047623862812768) (lf 14698569883) (lf 14698569883)) (node (lf 68726792364093) (lf 9445498652451324379144) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 10000375941) (lf 141303956119745) (lf 6494019602851450667020) (lf 10000375941)) (node (lf 99517413499043) (lf 126454038577176) (lf 129753110380576) (lf 99517413499043)) (node (lf 68723839311925) (lf 7895981169550786134046) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307497681061) (lf 5905997838) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 83418980840616371656237060) (lf 3391797) (lf 846764694902669326) (lf 83418980840616371656237060)) (node (lf 8633913990596238000266) (lf 102266258800686) (lf 129753781469226) (lf 8633913990596238000266)) (node (lf 96718788228421268288176160) (lf 9297942734051098345516) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1135039063399366828) (lf 1112511165563125808) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 120409073885339) (lf 10201686040) (lf 8707583860102396117012) (lf 120409073885339)) (node (lf 8781505959783715651750) (lf 136354877866086) (lf 130856782774366) (lf 8781505959783715651750)) (node (lf 1744981) (lf 9298194943326812946490) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 6051198663690790535176) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521357615255) (lf 1080956278874701864) (lf 6936768489915630878746) (lf 88521357615255)) (node (lf 1515671) (lf 9371657643955939688476) (lf 1515671) (lf 1515671)) (node (lf 139103322218653) (lf 9372081032898448162936) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104127525053) (lf 140746616209416) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 9740205143286557491204) (lf 3211529) (lf 103363488743436) (lf 9740205143286557491204)) (node (lf 8412526040113757855876) (lf 126454307012636) (lf 765702102512386084) (lf 8412526040113757855876)) (node (lf 103916399665325) (lf 6641611585233067819048) (lf 103916399665325) (lf 103916399665325)) (node (lf 6913040457) (lf 806232304564568090) (lf 6913040457) (lf 6913040457))) (node (node (lf 7822230220957885309074) (lf 3506497) (lf 11408850958) (lf 7822230220957885309074)) (node (lf 33538393350157) (lf 136351522422836) (lf 9445795908718429044778) (lf 33538393350157)) (node (lf 141300197630113) (lf 8265042159511796252716) (lf 141300197630113) (lf 141300197630113)) (node (lf 9372026984762366017710) (lf 16577708126) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 51129237069837) (lf 16644137080) (lf 8117360107336654782484) (lf 51129237069837)) (node (lf 11215908654132681343016) (lf 8486204919017992585240) (lf 9445732885811436437596) (lf 11215908654132681343016)) (node (lf 135254830145746) (lf 9372026958916594040896) (lf 135254830145746) (lf 135254830145746)) (node (lf 2089207) (lf 693629115311538184) (lf 2089207) (lf 2089207))) (node (node (lf 35736342749209) (lf 900815592314437678) (lf 129752707727386) (lf 35736342749209)) (node (lf 4362543129) (lf 7822194192156302082076) (lf 4362543129) (lf 4362543129)) (node (lf 123710025195679) (lf 1062947927477813256) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358887647) (lf 693631310173945868) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1155211) (lf 3195157) (lf 8191345237617185357836) (lf 1155211)) (node (lf 2751766537) (lf 136350046027806) (lf 120957285662756) (lf 2751766537)) (node (lf 9298023808194401697964) (lf 9371810772940340330536) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7583899689) (lf 135800424169504) (lf 7583899689) (lf 7583899689))) (node (node (lf 7895918115861830975622) (lf 3490145) (lf 1071960072789655566) (lf 7895918115861830975622)) (node (lf 130303739125901) (lf 136352327729216) (lf 1062946276331159600) (lf 130303739125901)) (node (lf 5973286921) (lf 8855301942174068244526) (lf 5973286921) (lf 5973286921)) (node (lf 16175194349) (lf 1112511168515915868) (lf 16175194349) (lf 16175194349))) (node (node (lf 121506840682651) (lf 756690508633669660) (lf 999880487445659668) (lf 121506840682651)) (node (lf 864788446912544936) (lf 6641602569237720039448) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 66526426865737) (lf 9150620998433449492552) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523833403) (lf 6936714436824497684488) (lf 8523833403) (lf 8523833403))) (node (node (lf 123708011454623) (lf 1116998270033264704) (lf 6272631663363885400096) (lf 123708011454623)) (node (lf 1531963) (lf 9150422815860589019164) (lf 1531963) (lf 1531963)) (node (lf 53332690051105) (lf 792710503654096908) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023808609) (lf 8707529812508821061644) (lf 70927023808609) (lf 70927023808609)))))) (node (node (node (node (node (lf 155653) (lf 70926889590897) (lf 6493947545257412608012) (lf 155653)) (node (lf 864779649745649816) (lf 1008923973604081750) (lf 8117306070738196004896) (lf 864779649745649816)) (node (lf 105016045559979) (lf 8486403079600620503068) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332555800609) (lf 1112492471449255948) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1206988891270258692) (lf 3490073) (lf 8781650055176219508748) (lf 1206988891270258692)) (node (lf 101716705222821) (lf 98967321215016) (lf 990882084149723172) (lf 101716705222821)) (node (lf 4362592315) (lf 9150485872852442087464) (lf 4362592315) (lf 4362592315)) (node (lf 16846266603) (lf 1153019921635999776) (lf 16846266603) (lf 16846266603))) (node (node (lf 48930482233353) (lf 3195245) (lf 15972810766) (lf 48930482233353)) (node (lf 130304812916909) (lf 126457259802696) (lf 8781641067768174051376) (lf 130304812916909)) (node (lf 1925339) (lf 8486403089496225153070) (lf 1925339) (lf 1925339)) (node (lf 17248952557) (lf 1153057309192093790) (lf 17248952557) (lf 17248952557))) (node (node (lf 121506572230797) (lf 900805696709787676) (lf 8781641052375011262484) (lf 121506572230797)) (node (lf 1080969475564863656) (lf 9297933715856727310360) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 66526963769369) (lf 8412679184486756958292) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114816747) (lf 8707601867903835865096) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 729663413244969092) (lf 141304358969537) (lf 8191075021639542636556) (lf 729663413244969092)) (node (lf 29140078370853) (lf 92369177608216) (lf 8781442900588476366880) (lf 29140078370853)) (node (lf 35738222026797) (lf 9150666010240467468316) (lf 35738222026797) (lf 35738222026797)) (node (lf 1153045214564941984) (lf 98416625664014) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 10403111059) (lf 3162411) (lf 792718200033984526) (lf 10403111059)) (node (lf 1342104577746755618) (lf 105564659515436) (lf 8191147095726255112234) (lf 1342104577746755618)) (node (lf 12819226783) (lf 9150620980841263448104) (lf 12819226783) (lf 12819226783)) (node (lf 139104127639781) (lf 1062947929759514666) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 32437673631771) (lf 3375485) (lf 8117261028144852451348) (lf 32437673631771)) (node (lf 25841409253391) (lf 139652339056726) (lf 8781641074365243818044) (lf 25841409253391)) (node (lf 16107815112) (lf 9298167918430513791028) (lf 16107815112) (lf 16107815112)) (node (lf 2056403) (lf 8781280757807751200776) (lf 2056403) (lf 2056403))) (node (node (lf 8117414155484147122316) (lf 954849991749959710) (lf 6493992588950267789338) (lf 8117414155484147122316)) (node (lf 134702322458773) (lf 9150548914451132366872) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332555767837) (lf 9372081019704308629600) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224768221) (lf 8707655911099364409352) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1351813) (lf 9482770506746634698944) (lf 8707628891700623392780) (lf 1351813)) (node (lf 99517145063557) (lf 86871887822876) (lf 1071944679627096096) (lf 99517145063557)) (node (lf 68723570810925) (lf 9371729702649489375262) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443547813) (lf 135805524606990) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108525670547) (lf 3359035) (lf 1153009474127265806) (lf 117108525670547)) (node (lf 26941055131661) (lf 125356003328046) (lf 1062942977796276266) (lf 26941055131661)) (node (lf 141300197744829) (lf 9297969755648862617644) (lf 141300197744829) (lf 141300197744829)) (node (lf 69826438291503) (lf 1153057306105086000) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8043618171440365453450) (lf 11678081070) (lf 8117306064141126238228) (lf 8043618171440365453450)) (node (lf 1450033) (lf 139654083887216) (lf 999920069864292440) (lf 1450033)) (node (lf 14295916693) (lf 9150485886046581620800) (lf 14295916693) (lf 14295916693)) (node (lf 16712114357) (lf 666607517547266056) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606218076311) (lf 954857688331354156) (lf 8707655920994969059354) (lf 122606218076311)) (node (lf 1564839) (lf 7822176177757792567324) (lf 1564839) (lf 1564839)) (node (lf 1135028616763703452) (lf 1112473779482869768) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9335178535360133824700) (lf 1152996279988191240) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 92919001325703) (lf 3195149) (lf 9395961868) (lf 92919001325703)) (node (lf 11342766215) (lf 94568603549726) (lf 792723700276658212) (lf 11342766215)) (node (lf 106115557138605) (lf 9297942731852075089960) (lf 106115557138605) (lf 106115557138605)) (node (lf 8121016393) (lf 84668301336602) (lf 8121016393) (lf 8121016393))) (node (node (lf 2080579607) (lf 3227993) (lf 846773490995822606) (lf 2080579607)) (node (lf 59926403915789) (lf 125356808634426) (lf 8191201142220318539824) (lf 59926403915789)) (node (lf 9445602264933327044768) (lf 8265105209906579554348) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1974385) (lf 120958292295768) (lf 1974385) (lf 1974385))) (node (node (lf 33537319477261) (lf 774702708119928856) (lf 846758099712180244) (lf 33537319477261)) (node (lf 11216124835161333661736) (lf 6420178589958019465240) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 66526426882133) (lf 8855401035659521736776) (lf 66526426882133) (lf 66526426882133)) (node (lf 8658034777) (lf 9445426594857286320136) (lf 8658034777) (lf 8658034777))) (node (node (lf 53330676293657) (lf 1116988374428614702) (lf 1071941381092212762) (lf 53330676293657)) (node (lf 12953526453) (lf 6862972507520915324956) (lf 12953526453) (lf 12953526453)) (node (lf 122610245099679) (lf 98415686041612) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881521099734106334) (lf 1062926485121253388) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 286739) (lf 70926889525313) (lf 8117261023746805940236) (lf 286739)) (node (lf 1008911880453079192) (lf 1080987065200279648) (lf 93469226123296) (lf 1008911880453079192)) (node (lf 138001394393243) (lf 8265105201110486532124) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084341976450662432) (lf 98415686647820) (lf 12987084341976450662432) (lf 12987084341976450662432))) (node (node (lf 94568470126730) (lf 3277083) (lf 9445804899425009385484) (lf 94568470126730)) (node (lf 6789194545579406164104) (lf 116559507521576) (lf 1153011673150980132) (lf 6789194545579406164104)) (node (lf 4228341807) (lf 8265105207707556298792) (lf 4228341807) (lf 4228341807)) (node (lf 16040943787) (lf 846775147242684452) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520954929289) (lf 3211631) (lf 129749620555790) (lf 88520954929289)) (node (lf 130303739076749) (lf 139651399532616) (lf 9445732861622180626480) (lf 130303739076749)) (node (lf 893021) (lf 9150611976940543574062) (lf 893021) (lf 893021)) (node (lf 1153054011731837104) (lf 1153052358504087662) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 121506840682645) (lf 1035913685531148316) (lf 8781713109969049321492) (lf 121506840682645)) (node (lf 1532083) (lf 8265006119719660945432) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 8486511197877514797142) (lf 14967087323) (lf 14967087323)) (node (lf 16846119099) (lf 6936741458422261956616) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1409392645) (lf 141304224751841) (lf 6493992581253686394892) (lf 1409392645)) (node (lf 88255274414894044227608610) (lf 102264782405656) (lf 8117414157129253093408) (lf 88255274414894044227608610)) (node (lf 33539064504349) (lf 9372062967922403770396) (lf 33539064504349) (lf 33539064504349)) (node (lf 15772475619) (lf 98418102239246) (lf 15772475619) (lf 15772475619))) (node (node (lf 1220629) (lf 3309867) (lf 990876586591076366) (lf 1220629)) (node (lf 129205167038635) (lf 123156845821996) (lf 846770194340085802) (lf 129205167038635)) (node (lf 35738356162593) (lf 9372080988917983051816) (lf 35738356162593) (lf 35738356162593)) (node (lf 132507057823917) (lf 1112492473865175088) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1270031589472165906) (lf 3539325) (lf 9445426601454356086804) (lf 1270031589472165906)) (node (lf 105015240155307) (lf 138553498501216) (lf 15972810840) (lf 105015240155307)) (node (lf 14430150867) (lf 9298023806540972556346) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 738665108095483912) (lf 1728691) (lf 1728691))) (node (node (lf 52229017165851) (lf 1080950781316562974) (lf 8707601877799440515098) (lf 52229017165851)) (node (lf 9002839869819446395028) (lf 9150666008041444212760) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709890978005) (lf 9298276031209849946212) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224719085) (lf 8117414143935113560072) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617368583) (lf 3195139) (lf 96766418878476) (lf 2617368583)) (node (lf 125906229502117) (lf 98966515908636) (lf 9445723845626832846880) (lf 125906229502117)) (node (lf 95509714830349899919622172) (lf 8855446048566051340318) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 135255904018658) (lf 1112485874916261908) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 117108525703317) (lf 3277117) (lf 11006148622) (lf 117108525703317)) (node (lf 59926403964965) (lf 138550143057966) (lf 8707854088174666743850) (lf 59926403964965)) (node (lf 106115557171377) (lf 9297996777246626889772) (lf 106115557171377) (lf 106115557171377)) (node (lf 132507192090799) (lf 1112510066856788028) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 18143888236557) (lf 13422911560) (lf 8191120062033862934548) (lf 18143888236557)) (node (lf 35737416622121) (lf 5829873772398985314328) (lf 1062971565098647640) (lf 35737416622121)) (node (lf 16443416725) (lf 9371909865326282195008) (lf 16443416725) (lf 16443416725)) (node (lf 16443547861) (lf 8781316786604770230280) (lf 16443547861) (lf 16443547861))) (node (node (lf 999903581619609754) (lf 1080958477897957420) (lf 846761398247063578) (lf 999903581619609754)) (node (lf 2023591) (lf 8855193845887406506012) (lf 2023591) (lf 2023591)) (node (lf 53332690001951) (lf 806241099449761800) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457138711704186634747998) (lf 9445723832432693313544) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 110512261243017) (lf 3162383) (lf 130851279847436) (lf 110512261243017)) (node (lf 11745419399) (lf 105563719991326) (lf 8781442902787499622436) (lf 11745419399)) (node (lf 139101174472877) (lf 7084387486198430908456) (lf 139101174472877) (lf 139101174472877)) (node (lf 7584129097) (lf 1112510064575086618) (lf 7584129097) (lf 7584129097))) (node (node (lf 10268893319) (lf 3244381) (lf 999895880608120846) (lf 10268893319)) (node (lf 97318390292621) (lf 138550948364346) (lf 120958090969136) (lf 97318390292621)) (node (lf 15369576581) (lf 9298167914032467279916) (lf 15369576581) (lf 15369576581)) (node (lf 7584210993) (lf 135804584968280) (lf 7584210993) (lf 7584210993))) (node (node (lf 51129237020685) (lf 954846693215076376) (lf 9932832788) (lf 51129237020685)) (node (lf 106114751783081) (lf 7895918115857467949080) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332287348761) (lf 9150593976835685220424) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153058410315284664) (lf 720650713075810312) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10625756967207516225560) (lf 1008908580441292858) (lf 8781641055673546145818) (lf 10625756967207516225560)) (node (lf 12953526441) (lf 7379508363183486566428) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194654) (lf 806229005090111500) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9408965512754617893054) (lf 6272559594774731063308) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204357) (lf 70926620958785) (lf 9445426597056309575692) (lf 1204357)) (node (lf 11208532131) (lf 1117024658312331376) (lf 8707628902695739670560) (lf 11208532131)) (node (lf 138001260044443) (lf 9150593952646429409308) (lf 138001260044443) (lf 138001260044443)) (node (lf 123710025212065) (lf 999897532962947084) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 148437156880390) (lf 3211553) (lf 846758097832804366) (lf 148437156880390)) (node (lf 828759099802173576) (lf 126455112319016) (lf 8707863092075386617892) (lf 828759099802173576)) (node (lf 8523341855) (lf 8486511172588747358248) (lf 8523341855) (lf 8523341855)) (node (lf 1941613) (lf 999897534573559844) (lf 1941613) (lf 1941613))) (node (node (lf 101715631349897) (lf 3391859) (lf 1071978764487606286) (lf 101715631349897)) (node (lf 8707655931444491223180) (lf 131955623329876) (lf 122058407919676) (lf 8707655931444491223180)) (node (lf 1958095) (lf 9298276001523035996206) (lf 1958095) (lf 1958095)) (node (lf 2007267) (lf 6051162634893771505672) (lf 2007267) (lf 2007267))) (node (node (lf 103914386137229) (lf 1144000076588236828) (lf 6936696432321592819738) (lf 103914386137229)) (node (lf 33538661720085) (lf 9150485864056349065240) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967070931) (lf 9372081014206750490710) (lf 14967070931) (lf 14967070931)) (node (lf 70926889492573) (lf 8191120055436793167880) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 10000343173) (lf 141304224555201) (lf 8117306059743079727116) (lf 10000343173)) (node (lf 95119098552483) (lf 117657945423896) (lf 10738139168) (lf 95119098552483)) (node (lf 68723570860061) (lf 7822176178857304195102) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 417806) (lf 1876069) (lf 1876069))) (node (node (lf 83418980732527781374738436) (lf 3244337) (lf 738678302235164686) (lf 83418980732527781374738436)) (node (lf 6862972516324592599178) (lf 138550008840236) (lf 11409227818) (lf 6862972516324592599178)) (node (lf 70922862469153) (lf 8486285994806401679404) (lf 70922862469153) (lf 70922862469153)) (node (lf 1080994218402152620) (lf 990888681219186736) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 87421711769747) (lf 3441023) (lf 720657310145576980) (lf 87421711769747)) (node (lf 131403384971431) (lf 138553766936676) (lf 130856648556636) (lf 131403384971431)) (node (lf 14430134419) (lf 8486511182484352008250) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 9126920200) (lf 8121131093) (lf 8121131093))) (node (node (lf 17044242358287) (lf 774711504212951080) (lf 93468823470106) (lf 17044242358287)) (node (lf 1515699) (lf 8264852999531353325596) (lf 1515699) (lf 1515699)) (node (lf 121510733455517) (lf 9298276037806919712880) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664527069) (lf 122054918258696) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1122313) (lf 3318163) (lf 8707655913298387664908) (lf 1122313)) (node (lf 8412490009117514285188) (lf 117658213859356) (lf 9445795903220870905888) (lf 8412490009117514285188)) (node (lf 106115557187757) (lf 8264916056523206393896) (lf 106115557187757) (lf 106115557187757)) (node (lf 1108016365720846502) (lf 990890334245060628) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 117110136348821) (lf 3375425) (lf 1071946878649925646) (lf 117110136348821)) (node (lf 33538393350181) (lf 125356405981236) (lf 8781650071668893925418) (lf 33538393350181)) (node (lf 141300197728417) (lf 9150449846254446313516) (lf 141300197728417) (lf 141300197728417)) (node (lf 140203907735727) (lf 14765416540) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 33537051025429) (lf 15301959780) (lf 6936768486617095995412) (lf 33537051025429)) (node (lf 62125695672361) (lf 7379400274593406222360) (lf 1153052355081388120) (lf 62125695672361)) (node (lf 52232775720983) (lf 9371954901322555981888) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040503) (lf 6493947543058389352456) (lf 1040503) (lf 1040503))) (node (node (lf 18144022470681) (lf 810743599766863918) (lf 10335485978) (lf 18144022470681)) (node (lf 4362543157) (lf 6641602571436743295004) (lf 4362543157) (lf 4362543157)) (node (lf 1576329145255452702) (lf 98415418212360) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 141304358985967) (lf 8781713103371979554824) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 7379454317793297612932) (lf 3293455) (lf 1062926485121859596) (lf 7379454317793297612932)) (node (lf 1384489) (lf 123155906297886) (lf 8707709969688055742500) (lf 1384489)) (node (lf 139100905971869) (lf 8265006128515753967656) (lf 139100905971869) (lf 139100905971869)) (node (lf 6778593321) (lf 1112482577186635808) (lf 6778593321) (lf 6778593321))) (node (node (lf 10671546503) (lf 3342687) (lf 12616957966) (lf 10671546503)) (node (lf 130303739125925) (lf 125357211287616) (lf 140749300564016) (lf 130303739125925)) (node (lf 125358554284164) (lf 9372026947921477763116) (lf 125358554284164) (lf 125358554284164)) (node (lf 70926084186161) (lf 140746079010867) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 88521223397525) (lf 1116976279800709144) (lf 130851816718356) (lf 88521223397525)) (node (lf 132503030833321) (lf 8264898033328603856920) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332287332425) (lf 8855464086054305038408) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056315) (lf 9445453616455050592264) (lf 2056315) (lf 2056315))) (node (node (lf 123705863954589) (lf 963875882702389312) (lf 9445732849527552720922) (lf 123705863954589)) (node (lf 16711622825) (lf 7084387479601361141788) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 806234502648332300) (lf 1843297) (lf 1843297)) (node (lf 70927023841377) (lf 666609716570521612) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1335431) (lf 141304359002353) (lf 6936696424625011425292) (lf 1335431)) (node (lf 15235080355) (lf 1144050654123114616) (lf 792721501253402656) (lf 15235080355)) (node (lf 9224218816401005428890) (lf 9150611967044938924060) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17248821469) (lf 1071955127001006092) (lf 17248821469) (lf 17248821469))) (node (node (lf 1812111379) (lf 3195173) (lf 1062930883167813646) (lf 1812111379)) (node (lf 32438747504683) (lf 139649252048936) (lf 6936768498711723900970) (lf 32438747504683)) (node (lf 17114341567) (lf 8486529186987256873000) (lf 17114341567) (lf 17114341567)) (node (lf 13429788193594314358828) (lf 806241101731463210) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 828746454143238280) (lf 3449251) (lf 5903651739295679725588) (lf 828746454143238280)) (node (lf 1433647) (lf 123159664394326) (lf 990895278289256508) (lf 1433647)) (node (lf 16175079631) (lf 9297996781644673400884) (lf 16175079631) (lf 16175079631)) (node (lf 2023651) (lf 76974940848136) (lf 2023651) (lf 2023651))) (node (node (lf 6936696433977169445004) (lf 810734803673841694) (lf 8191075029336124031002) (lf 6936696433977169445004)) (node (lf 101716973625493) (lf 8855392002071987912728) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846119067) (lf 9298240000213807661152) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672658419772) (lf 96766150443016) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11074117765) (lf 141303419248833) (lf 6936741460621285212172) (lf 11074117765)) (node (lf 125905692565667) (lf 131951596797976) (lf 130852622024736) (lf 125905692565667)) (node (lf 35738221912093) (lf 8264916051025648255006) (lf 35738221912093) (lf 35738221912093)) (node (lf 15369789605) (lf 12013207566) (lf 15369789605) (lf 15369789605))) (node (node (lf 86321931657363) (lf 3424565) (lf 10737680398) (lf 86321931657363)) (node (lf 8633913991695749628042) (lf 105564793733166) (lf 130853293113386) (lf 8633913991695749628042)) (node (lf 96718788228421268019740704) (lf 9371729710346070769708) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1957999) (lf 1062947930162167856) (lf 1957999) (lf 1957999))) (node (node (lf 120409073901723) (lf 10470121500) (lf 8781370836397368541204) (lf 120409073901723)) (node (lf 1071953480082866342) (lf 138553901154406) (lf 140752387571806) (lf 1071953480082866342)) (node (lf 51133264076821) (lf 9298239979323086733370) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852564533) (lf 6272559592575707807752) (lf 7852564533) (lf 7852564533))) (node (node (lf 105014166282395) (lf 783720902490964012) (lf 96767358402586) (lf 105014166282395)) (node (lf 2023609) (lf 6346436651858344083484) (lf 2023609) (lf 2023609)) (node (lf 139103053717661) (lf 806221308240166920) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131228) (lf 990866690986934280) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9740205152082650513412) (lf 3227913) (lf 846753701665669132) (lf 9740205152082650513412)) (node (lf 1368103) (lf 131951865233436) (lf 8117333094534983532580) (lf 1368103)) (node (lf 103916399665309) (lf 7084333443002902364200) (lf 103916399665309) (lf 103916399665309)) (node (lf 6913040425) (lf 806234503587856410) (lf 6913040425) (lf 6913040425))) (node (node (lf 7822230218758660702340) (lf 3522881) (lf 93464394285070) (lf 7822230218758660702340)) (node (lf 59927477755949) (lf 138550545711156) (lf 9445804915917683802154) (lf 59927477755949)) (node (lf 7121298999747529801888) (lf 9150485875051465343020) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8855513644349823500462) (lf 15839158380) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 51131384569883) (lf 16912572540) (lf 8191147083631627206676) (lf 51131384569883)) (node (lf 91882494649641645491191848) (lf 8855139800492854706200) (lf 8781713149551467921500) (lf 91882494649641645491191848)) (node (lf 1108007568553951382) (lf 9298276011418640646208) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023655) (lf 8117261021547782684680) (lf 2023655) (lf 2023655))) (node (node (lf 53328528793625) (lf 963865987097739310) (lf 130852219371546) (lf 53328528793625)) (node (lf 8120705081) (lf 8264916049926136627228) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862871) (lf 1071955126732570632) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358887615) (lf 720652908340822028) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1269899) (lf 3227925) (lf 8707854071681992327180) (lf 1269899)) (node (lf 3288670217) (lf 138549069316126) (lf 122056797306916) (lf 3288670217)) (node (lf 9298023808194401697948) (lf 8265042157312772997160) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8120770601) (lf 990890335050367008) (lf 8120770601) (lf 8120770601))) (node (node (lf 1253401) (lf 3514795) (lf 720910) (lf 1253401)) (node (lf 103915728511141) (lf 138551351017536) (lf 1071953475720118320) (lf 103915728511141)) (node (lf 1646729) (lf 9150449847353957941294) (lf 1646729) (lf 1646729)) (node (lf 132507192107185) (lf 1112518865097424988) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86322065875085) (lf 774704907143184412) (lf 1062930883168370708) (lf 86322065875085)) (node (lf 8855301943827497320616) (lf 7084324427007554584600) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 48933972287513) (lf 9150666034429723279432) (lf 48933972287513) (lf 48933972287513)) (node (lf 17114833147) (lf 90169080578056) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677893785) (lf 1135012668542779456) (lf 6493992592248802672672) (lf 106113677893785)) (node (lf 33539064422427) (lf 9371783744745506291740) (lf 33539064422427) (lf 33539064422427)) (node (lf 70925010329689) (lf 806241099718197260) (lf 70925010329689) (lf 70925010329689)) (node (lf 70927023808577) (lf 8781316788803793485836) (lf 70927023808577) (lf 70927023808577)))))) (node (node (node (node (node (lf 286725) (lf 70926889590881) (lf 6936669403027247153164) (lf 286725)) (node (lf 1008894837821505688) (lf 1117010364661170262) (lf 8707601881097975398432) (lf 1008894837821505688)) (node (lf 105016045559963) (lf 9150485866255372320796) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010313249) (lf 12013633548) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 774704907278172292) (lf 3162395) (lf 9445732841830971326476) (lf 774704907278172292)) (node (lf 97318121808009) (lf 102265856147496) (lf 999889283538681892) (lf 97318121808009)) (node (lf 4362592303) (lf 7896161319033439420456) (lf 4362592303) (lf 4362592303)) (node (lf 15906726059) (lf 1153057305031344160) (lf 15906726059) (lf 15906726059))) (node (node (lf 84628054252200188107210772) (lf 3244397) (lf 17180917774) (lf 84628054252200188107210772)) (node (lf 130304007577741) (lf 131954818023496) (lf 9445723854422925869104) (lf 130304007577741)) (node (lf 1794187) (lf 9150485876150976970798) (lf 1794187) (lf 1794187)) (node (lf 141303419347121) (lf 1071986465699643500) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 121508719730843) (lf 954848892238331932) (lf 9445723839029763080212) (lf 121508719730843)) (node (lf 434227) (lf 9371720692151699734552) (lf 434227) (lf 434227)) (node (lf 66526426767385) (lf 9150548947436481200212) (lf 66526426767385) (lf 66526426767385)) (node (lf 17114816731) (lf 8781388844198808289288) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 872488965) (lf 141304358904033) (lf 8707583855704349605900) (lf 872488965)) (node (lf 55528357437477) (lf 94568200896536) (lf 9445525687243228184608) (lf 55528357437477)) (node (lf 35738222026781) (lf 9298239962830412316700) (lf 35738222026781) (lf 35738222026781)) (node (lf 15504023779) (lf 98417028366350) (lf 15504023779) (lf 15504023779))) (node (node (lf 14161207443) (lf 3195179) (lf 846761396367736846) (lf 14161207443)) (node (lf 102816082665643) (lf 109962706092076) (lf 8707655929791062081578) (lf 102816082665643)) (node (lf 17114325167) (lf 9150666016837537234984) (lf 17114325167) (lf 17114325167)) (node (lf 130307900350637) (lf 1071955129014272042) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 32437539397651) (lf 3391869) (lf 8191048004439824875540) (lf 32437539397651)) (node (lf 34637770743823) (lf 125359358771296) (lf 14764703832) (lf 34637770743823)) (node (lf 16107962574) (lf 9298239976024551850036) (lf 16107962574) (lf 16107962574)) (node (lf 2056371) (lf 666607512983814152) (lf 2056371) (lf 2056371))) (node (node (lf 8117414157133615890572) (lf 963857191004717086) (lf 90170288537626) (lf 8117414157133615890572)) (node (lf 6936804533563976614036) (lf 8412724187497681911832) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 68725987057693) (lf 8855473108646722584676) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180253) (lf 8781442887394336833544) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1105927) (lf 9482770504547611443392) (lf 8781415867995595816972) (lf 1105927)) (node (lf 125906229469349) (lf 92369446043676) (lf 1153009474127724576) (lf 125906229469349)) (node (lf 68723570810909) (lf 8265042151815214858270) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008066820260004) (lf 130853897093134) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 117110136283283) (lf 3391803) (lf 765702099425329166) (lf 117110136283283)) (node (lf 59926672416811) (lf 126455514972206) (lf 1071950177185234986) (lf 59926672416811)) (node (lf 106115691323553) (lf 7084387488397454164012) (lf 106115691323553) (lf 106115691323553)) (node (lf 1648379043718676526) (lf 16577429564) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 8043618172539877081226) (lf 12080734260) (lf 8707601874500905631764) (lf 8043618172539877081226)) (node (lf 26941189365801) (lf 138555109113976) (lf 1062970465587003480) (lf 26941189365801)) (node (lf 16443482325) (lf 9371846814931498893376) (lf 16443482325) (lf 16443482325)) (node (lf 16980549861) (lf 8117233999950018412552) (lf 16980549861) (lf 16980549861))) (node (node (lf 122608365592731) (lf 963864887586111532) (lf 8781442897289941483546) (lf 122608365592731)) (node (lf 1564823) (lf 8264898035527627112476) (lf 1564823) (lf 1564823)) (node (lf 1135030266232471708) (lf 806234502379896840) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445872510601273245884) (lf 8191345235418162102280) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 110511187370119) (lf 3244301) (lf 120955675049996) (lf 110511187370119)) (node (lf 15503532199) (lf 95668115193886) (lf 8117360116132747804708) (lf 15503532199)) (node (lf 106115557138589) (lf 9371729708147047514152) (lf 106115557138589) (lf 106115557138589)) (node (lf 8121016361) (lf 98416626171930) (lf 8121016361) (lf 8121016361))) (node (node (lf 5838675991) (lf 3277145) (lf 11811553294) (lf 5838675991)) (node (lf 59927477723149) (lf 126456320278586) (lf 8707709976285125509168) (lf 59927477723149)) (node (lf 9445602263833815416992) (lf 9371909854331165917228) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7584211053) (lf 135804450734168) (lf 7584211053) (lf 7584211053))) (node (node (lf 51129505521677) (lf 783709907374686232) (lf 8117414150532183326740) (lf 51129505521677)) (node (lf 97318524526761) (lf 6641539518842936737816) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106603545) (lf 9150548940839411433544) (lf 48934106603545) (lf 48934106603545)) (node (lf 8120901689) (lf 6051252706886319079432) (lf 8120901689) (lf 8120901689))) (node (node (lf 10625612834976808796184) (lf 1135002772938129454) (lf 1153006175592841242) (lf 10625612834976808796184)) (node (lf 12416622761) (lf 7822203199355556839452) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579551) (lf 135799081385996) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881521099734106302) (lf 1152998479010840588) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1161947396767268868) (lf 70926889394241) (lf 8191048000041778364428) (lf 1161947396767268868)) (node (lf 1008911880453062808) (lf 1117015862219309152) (lf 765699903489130528) (lf 1008911880453062808)) (node (lf 105015911211163) (lf 9150548916650155622428) (lf 105015911211163) (lf 105015911211163)) (node (lf 12987084341976316444704) (lf 76973800620044) (lf 12987084341976316444704) (lf 12987084341976316444704))) (node (node (lf 774704907278172292) (lf 3293467) (lf 693635708220506126) (lf 774704907278172292)) (node (lf 828759099802173604) (lf 117659019165736) (lf 8191345250811324891172) (lf 828759099802173604)) (node (lf 4228341791) (lf 8855401018067335692328) (lf 4228341791) (lf 4228341791)) (node (lf 15772442795) (lf 98417297260580) (lf 15772442795) (lf 15772442795))) (node (node (lf 88520954912905) (lf 3285391) (lf 140746079010830) (lf 88520954912905)) (node (lf 130304812884109) (lf 117661971955796) (lf 9445795912016963928112) (lf 130304812884109)) (node (lf 761869) (lf 9150620984139798331438) (lf 761869) (lf 761869)) (node (lf 111830139851395718072385586) (lf 5460866824533992112136) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914654638221) (lf 1080949681804935196) (lf 9445795896623801139220) (lf 103914654638221)) (node (lf 1466531) (lf 9150449835259330035736) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 9150593984532266614870) (lf 14832853203) (lf 14832853203)) (node (lf 9372081034554964132026) (lf 93467615510536) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 2483134469) (lf 141304224751809) (lf 6936714439023520940044) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 105563317338136) (lf 8191201133424225517600) (lf 88255274378863047984037892)) (node (lf 68723570860085) (lf 9372080982320913285148) (lf 68723570860085) (lf 68723570860085)) (node (lf 15504007331) (lf 135801497583630) (lf 15504007331) (lf 15504007331))) (node (node (lf 29138736029715) (lf 3326251) (lf 1062934181702746126) (lf 29138736029715)) (node (lf 102816082649251) (lf 125355869110316) (lf 8117414162626811232298) (lf 102816082649251)) (node (lf 35738221944865) (lf 7084333445201925619756) (lf 35738221944865) (lf 35738221944865)) (node (lf 139104396091565) (lf 12013928496) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1270046982769180699) (lf 3359103) (lf 6493974571253223391252) (lf 1270046982769180699)) (node (lf 131403519221931) (lf 139653010145376) (lf 17180917848) (lf 131403519221931)) (node (lf 14698586323) (lf 8412670162993851039802) (lf 14698586323) (lf 14698586323)) (node (lf 9224480056518695862450) (lf 765686706262360072) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 34636831121423) (lf 1116979578335592478) (lf 9445471640749164757018) (lf 34636831121423)) (node (lf 9002857884217955877012) (lf 6198817663272125448220) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103322218715) (lf 9150666050922397696102) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224653533) (lf 8781496930589865377800) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 10134560903) (lf 3227907) (lf 792710506137124876) (lf 10134560903)) (node (lf 125906229436549) (lf 105563585773596) (lf 8707863089876363362336) (lf 125906229436549)) (node (lf 95509714816837451367415836) (lf 9150593953745941037086) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1108016365720846502) (lf 16577101844) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 99516071190661) (lf 3309885) (lf 90165859352590) (lf 99516071190661)) (node (lf 33538124898317) (lf 139649654702126) (lf 8781641064469639168042) (lf 33538124898317)) (node (lf 106115557171361) (lf 7896071249239915102252) (lf 106115557171361) (lf 106115557171361)) (node (lf 140203907735783) (lf 1071960077420576828) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 33537319477275) (lf 14228217940) (lf 8707628896098669903892) (lf 33537319477275)) (node (lf 62125695688745) (lf 6420169582758764707864) (lf 1071978764487606360) (lf 62125695688745)) (node (lf 1098999269653364884) (lf 8855446067257749012544) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443547829) (lf 9445399573259522048008) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581619609750) (lf 1116987274916986924) (lf 8117414153830718210074) (lf 999903581619609750)) (node (lf 2023575) (lf 9150341751067296202780) (lf 2023575) (lf 2023575)) (node (lf 69825498701855) (lf 1112485874110955528) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634747966) (lf 8707863076682223829000) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 756688309476966532) (lf 3211535) (lf 140746884644876) (lf 756688309476966532)) (node (lf 15503581351) (lf 109961766567966) (lf 103365099356196) (lf 15503581351)) (node (lf 139101174472861) (lf 7822257249148155150376) (lf 139101174472861) (lf 139101174472861)) (node (lf 7584129065) (lf 1112511164086730778) (lf 7584129065) (lf 7584129065))) (node (node (lf 14429659287) (lf 3293533) (lf 1062946276330831886) (lf 14429659287)) (node (lf 130304007577771) (lf 139650460008506) (lf 122057602613296) (lf 130304007577771)) (node (lf 15302557896) (lf 9371954890327439704108) (lf 15302557896) (lf 15302557896)) (node (lf 70926084202545) (lf 129754385449048) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 51131384569877) (lf 963853892469833752) (lf 120956211920916) (lf 51131384569877)) (node (lf 132503030849705) (lf 8264852997332330070040) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526426882121) (lf 9298167929425630068808) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315284664) (lf 8117288043145546956808) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10625756967207516209176) (lf 1080966174479351866) (lf 9445723842328297963546) (lf 10625756967207516209176)) (node (lf 12953526425) (lf 8855247889082935050268) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 1112473779751305228) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2105473) (lf 6493920523659648335884) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1335429) (lf 70926084087873) (lf 6051252709085342334988) (lf 1335429)) (node (lf 11476967587) (lf 1135039056821846128) (lf 9445498665645463912480) (lf 11476967587)) (node (lf 7010609527555859234970) (lf 9298167905236374257692) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 17248821471) (lf 1112511163147206668) (lf 17248821471) (lf 17248821471))) (node (node (lf 148437157003279) (lf 3244321) (lf 9932275726) (lf 148437157003279)) (node (lf 828759099802157192) (lf 131952670539816) (lf 8781650068370359042084) (lf 828759099802157192)) (node (lf 12953575611) (lf 8855446054063609479208) (lf 12953575611) (lf 12953575611)) (node (lf 68727060930661) (lf 1062947929356861476) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 6789122479188201341064) (lf 3252619) (lf 1153043558988234766) (lf 6789122479188201341064)) (node (lf 8707709976289488486540) (lf 136353669906516) (lf 129754989428796) (lf 8707709976289488486540)) (node (lf 16040845519) (lf 7084387492795500675124) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 6272523563778688778248) (lf 2007251) (lf 2007251))) (node (node (lf 121506572181645) (lf 756691608145297438) (lf 87971265249306) (lf 121506572181645)) (node (lf 93091568025198314593337364) (lf 7896161310237346398232) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16846151899) (lf 9150621011627589025888) (lf 16846151899) (lf 16846151899)) (node (lf 70926889492541) (lf 8707628889501600137224) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 11074084997) (lf 141303956250849) (lf 8707601870102859120652) (lf 11074084997)) (node (lf 99517145063587) (lf 123155503644696) (lf 120957017227296) (lf 99517145063587)) (node (lf 35738221977645) (lf 8264898036627138740254) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315693605) (lf 1466382) (lf 7315693605) (lf 7315693605))) (node (node (lf 83418980840616371656237074) (lf 3260721) (lf 765699900402040846) (lf 83418980840616371656237074)) (node (lf 8633859947400709554314) (lf 139649520484396) (lf 120957688315946) (lf 8633859947400709554314)) (node (lf 96718788228421268288241712) (lf 8855220876281263800364) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1135039063399415980) (lf 990888683031461936) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 102815008792731) (lf 3539327) (lf 8117288049742616723476) (lf 102815008792731)) (node (lf 131404458746027) (lf 139653278580836) (lf 140752253354076) (lf 131404458746027)) (node (lf 14698569875) (lf 9298167921729048674362) (lf 14698569875) (lf 14698569875)) (node (lf 8121131061) (lf 999873890375286792) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636696870927) (lf 783718703467708456) (lf 765696604954247194) (lf 34636696870927)) (node (lf 1564857) (lf 8855148809891132719132) (lf 1564857) (lf 1564857)) (node (lf 139103322218709) (lf 9372063014101892137072) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664527037) (lf 129751499767816) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 22541666164743) (lf 3547567) (lf 8781442889593360089100) (lf 22541666164743)) (node (lf 8412526037914533249156) (lf 123155772080156) (lf 6494019616045590200356) (lf 8412526037914533249156)) (node (lf 106115557187741) (lf 9150359772062875484200) (lf 106115557187741) (lf 106115557187741)) (node (lf 7584145509) (lf 1062947928283119636) (lf 7584145509) (lf 7584145509))) (node (node (lf 6641530511650192507012) (lf 3408193) (lf 792726996127137806) (lf 6641530511650192507012)) (node (lf 26941055082509) (lf 126455917625396) (lf 9445732858323645743146) (lf 26941055082509)) (node (lf 106115288670369) (lf 9298023798844391161900) (lf 106115288670369) (lf 106115288670369)) (node (lf 140203773485231) (lf 16577691740) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 51129237069845) (lf 15436177510) (lf 96766955749396) (lf 51129237069845)) (node (lf 62126769446957) (lf 7895909108658213191704) (lf 8707863122861712195676) (lf 62126769446957)) (node (lf 103367511432038939215151126) (lf 9150666030031676768320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974935) (lf 6936669400828223897608) (lf 974935) (lf 974935))) (node (node (lf 35736342749213) (lf 837765197531136046) (lf 120956614574106) (lf 35736342749213)) (node (lf 3825639465) (lf 6862963500321660567580) (lf 3825639465) (lf 3825639465)) (node (lf 123710025195735) (lf 135798813556744) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304358985951) (lf 9445795890026731372552) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 900812294652502150) (lf 3326223) (lf 1071933684510818316) (lf 900812294652502150)) (node (lf 26940786647049) (lf 126454441230366) (lf 8781496945983028166692) (lf 26940786647049)) (node (lf 139100905906333) (lf 8855301938875533361192) (lf 139100905906333) (lf 139100905906333)) (node (lf 8121098313) (lf 1112492472791433248) (lf 8121098313) (lf 8121098313))) (node (node (lf 14429708439) (lf 3375457) (lf 103359999082510) (lf 14429708439)) (node (lf 103915460059277) (lf 126456722931776) (lf 990888681219489840) (lf 103915460059277)) (node (lf 15302557828) (lf 9372062976718496792620) (lf 15302557828) (lf 15302557828)) (node (lf 8657969201) (lf 140749501890648) (lf 8657969201) (lf 8657969201))) (node (node (lf 88521223397517) (lf 1134990678310223896) (lf 140747421515796) (lf 88521223397517)) (node (lf 132504104607917) (lf 8855193843688383250456) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769429) (lf 9150611991234194735176) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523849851) (lf 6272631650169745866760) (lf 8523849851) (lf 8523849851))) (node (node (lf 106113677910169) (lf 1008911878976176192) (lf 8781713113267584204826) (lf 106113677910169)) (node (lf 16711622809) (lf 7822257242551085383708) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051161) (lf 806237801183264780) (lf 53332690051161) (lf 53332690051161)) (node (lf 70927023841345) (lf 8117234002149041668108) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1204363) (lf 141304359002337) (lf 87970325725196) (lf 1204363)) (node (lf 15235113123) (lf 1144052853146370172) (lf 8117360113933724549152) (lf 15235113123)) (node (lf 9224227823600260169882) (lf 8855473069064303984668) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304993) (lf 1112519959240359948) (lf 15101304993) (lf 15101304993))) (node (node (lf 10134659219) (lf 3227941) (lf 1153002877057400846) (lf 10134659219)) (node (lf 10994520702001000833058) (lf 95669054717996) (lf 96768432144426) (lf 10994520702001000833058)) (node (lf 12819325103) (lf 8855464068462118993960) (lf 12819325103) (lf 12819325103)) (node (lf 132507057873125) (lf 846775147645337642) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 828750302635278472) (lf 3506553) (lf 6936669407425293664276) (lf 828750302635278472)) (node (lf 26941189349391) (lf 126458199326806) (lf 1062952873400926268) (lf 26941189349391)) (node (lf 16175079625) (lf 8265006135112823734324) (lf 16175079625) (lf 16175079625)) (node (lf 2023635) (lf 630578720528236552) (lf 2023635) (lf 2023635))) (node (node (lf 8117288054694580748428) (lf 837756401438113822) (lf 8707583863400931000346) (lf 8117288054694580748428)) (node (lf 103915996881045) (lf 9150539907251877609496) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956933029675162) (lf 9372026976508780085344) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 792708307113869320) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1155205) (lf 9482770506747171700960) (lf 93467883945996) (lf 1155205)) (node (lf 125906229436579) (lf 136349643374616) (lf 990879885126467616) (lf 125906229436579)) (node (lf 68723839311917) (lf 9371720695450234617886) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443613413) (lf 7986675726) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516071190675) (lf 3359031) (lf 87966836064270) (lf 99516071190675)) (node (lf 1417261) (lf 109962840309806) (lf 140748897910826) (lf 1417261)) (node (lf 96718788228420168508112928) (lf 6862999537914772619308) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 69826572574823) (lf 1071955129416925232) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 6862900449933387776138) (lf 10604339230) (lf 6493992585651732906004) (lf 6862900449933387776138)) (node (lf 1071961176731410602) (lf 139653412798566) (lf 130857722298476) (lf 1071961176731410602)) (node (lf 102762974726248130400632852) (lf 9298276008120105762874) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980582645) (lf 6493920521460625080328) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606352326811) (lf 837764098019508268) (lf 792718202718519322) (lf 122606352326811)) (node (lf 1564851) (lf 6420223628153316507676) (lf 1564851) (lf 1564851)) (node (lf 1135030266232520916) (lf 1112466082901360648) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445872513900345131196) (lf 999873890375893000) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 79791760605869319544422404) (lf 3260681) (lf 8117414146134136815628) (lf 79791760605869319544422404)) (node (lf 3154452519) (lf 136349911810076) (lf 8707628904894762926116) (lf 3154452519)) (node (lf 139100906021045) (lf 8264925063722461151272) (lf 139100906021045) (lf 139100906021045)) (node (lf 8121098343) (lf 1112482576783982618) (lf 8121098343) (lf 8121098343))) (node (node (lf 7822230220957683957892) (lf 3547567) (lf 990885382684229646) (lf 7822230220957683957892)) (node (lf 59926672416781) (lf 105565599039546) (lf 103365904662576) (lf 59926672416781)) (node (lf 9445602264933595545776) (lf 8265096202707324796972) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9372026984762365821102) (lf 16577822828) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 18143888187405) (lf 17046790270) (lf 8707655917696434176020) (lf 18143888187405)) (node (lf 11216124826914795126824) (lf 9150287705672744402968) (lf 9445795936206219739228) (lf 11216124826914795126824)) (node (lf 135254360342678) (lf 9372062987713613070400) (lf 135254360342678) (lf 135254360342678)) (node (lf 2023639) (lf 8191047997842755108872) (lf 2023639) (lf 2023639))) (node (node (lf 53330676293663) (lf 1008901983371526190) (lf 990876586591584282) (lf 53330676293663)) (node (lf 3825541145) (lf 9150359765465805717532) (lf 3825541145) (lf 3825541145)) (node (lf 123710025162911) (lf 1112519958971924488) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358756543) (lf 792710503452491788) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1400971) (lf 3277077) (lf 8781641047976964751372) (lf 1400971)) (node (lf 97318121824421) (lf 139648580960286) (lf 129753378816036) (lf 97318121824421)) (node (lf 9298023808194401632412) (lf 8412616109902717845544) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13282196226605524254760) (lf 1112510064977739808) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 18143619751945) (lf 3539297) (lf 14764703758) (lf 18143619751945)) (node (lf 97318390243469) (lf 139650862661696) (lf 1153018270220746800) (lf 97318390243469)) (node (lf 1794255) (lf 7896107279136445759534) (lf 1794255) (lf 1794255)) (node (lf 17248952559) (lf 1153057309057876060) (lf 17248952559) (lf 17248952559))) (node (node (lf 103914386186389) (lf 783712106397941788) (lf 1071938082557329428) (lf 103914386186389)) (node (lf 1080961229026328744) (lf 7822194189957278826520) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 66526426865689) (lf 9372026963314640552008) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980599019) (lf 738665111585325064) (lf 16980599019) (lf 16980599019))) (node (node (lf 123705863938201) (lf 1144019867797536832) (lf 6936714450018637217824) (lf 123705863938201)) (node (lf 67623924883483) (lf 8265006121918684200988) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332690018337) (lf 792710508217499660) (lf 53332690018337) (lf 53332690018337)) (node (lf 70927023743073) (lf 9445399575458545303564) (lf 70927023743073) (lf 70927023743073)))))) (node (node (node (node (node (lf 155655) (lf 70926889590849) (lf 84671790792716) (lf 155655)) (node (lf 8265006124671624773784) (lf 1135024763170685014) (lf 6494019613846566944800) (lf 8265006124671624773784)) (node (lf 103916399583387) (lf 8486457122796149047324) (lf 103916399583387) (lf 103916399583387)) (node (lf 70925010280481) (lf 16577036300) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 85771370446980) (lf 3195163) (lf 8781713105571002810380) (lf 85771370446980)) (node (lf 101716168319113) (lf 105564391079976) (lf 1062939679261392932) (lf 101716168319113)) (node (lf 4362592287) (lf 8265096200508301541416) (lf 4362592287) (lf 4362592287)) (node (lf 16040943843) (lf 806237802793877540) (lf 16040943843) (lf 16040943843))) (node (node (lf 88520954929301) (lf 3309933) (lf 120952453791758) (lf 88520954929301)) (node (lf 103915460010125) (lf 136352864600136) (lf 8707863098672456384560) (lf 103915460010125)) (node (lf 1925259) (lf 9150593962542034059310) (lf 1925259) (lf 1925259)) (node (lf 16175177905) (lf 1112519965682810988) (lf 16175177905) (lf 16175177905))) (node (node (lf 88521223348365) (lf 963856091493089308) (lf 8707863083279293595668) (lf 88521223348365)) (node (lf 483379) (lf 7084333434206809341976) (lf 483379) (lf 483379)) (node (lf 103971162662587912732344344) (lf 9150593983432754987092) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114816699) (lf 9445471630853560107016) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1409359877) (lf 141304358904001) (lf 8781370831999322030092) (lf 1409359877)) (node (lf 55528894341157) (lf 95667712540696) (lf 103364830920736) (lf 55528894341157)) (node (lf 68723839311931) (lf 9372026939125384740892) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772459235) (lf 98417296834574) (lf 15772459235) (lf 15772459235))) (node (node (lf 14161240211) (lf 3244331) (lf 10334978062) (lf 14161240211)) (node (lf 129204361732267) (lf 116559775957036) (lf 9445525692740786323498) (lf 129204361732267)) (node (lf 17114325151) (lf 9372026945722454507560) (lf 17114325151) (lf 17114325151)) (node (lf 139104127639725) (lf 1153019922307088426) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 32437673615379) (lf 3416479) (lf 8707556838504631844884) (lf 32437673615379)) (node (lf 61026049810447) (lf 131956428636256) (lf 14898937944) (lf 61026049810447)) (node (lf 16107962568) (lf 8265006138411358617658) (lf 16107962568) (lf 16107962568)) (node (lf 1859795) (lf 693629111150690312) (lf 1859795) (lf 1859795))) (node (node (lf 1302559) (lf 1008893187278503966) (lf 738675007189975066) (lf 1302559)) (node (lf 9002857885867424759972) (lf 8486511163792654336024) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725718556701) (lf 9150621013826612281444) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180221) (lf 103363220307976) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1006706695) (lf 9482761497348356702400) (lf 9445498654650347634700) (lf 1006706695)) (node (lf 125905424130181) (lf 94568469331996) (lf 8191345248612301635616) (lf 125905424130181)) (node (lf 68723570745373) (lf 9150539910550412492830) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449927779) (lf 140749501890574) (lf 7449927779) (lf 7449927779))) (node (node (lf 86321931657349) (lf 3522875) (lf 792723697592205326) (lf 86321931657349)) (node (lf 33538124898341) (lf 131953073193006) (lf 1153014971685863466) (lf 33538124898341)) (node (lf 141300197744817) (lf 8264979109117012951084) (lf 141300197744817) (lf 141300197744817)) (node (lf 1648386740367253550) (lf 135802303217724) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1286173) (lf 12483387450) (lf 8781388850795878055956) (lf 1286173)) (node (lf 35737416622125) (lf 139654620758136) (lf 1071977664975962200) (lf 35737416622125)) (node (lf 14832803989) (lf 8265105220901695832128) (lf 14832803989) (lf 14832803989)) (node (lf 16980549845) (lf 8191020976244990836744) (lf 16980549845) (lf 16980549845))) (node (node (lf 855771900802187414) (lf 1008900883859898412) (lf 9445525683944693301274) (lf 855771900802187414)) (node (lf 2023615) (lf 8412471988117571960860) (lf 2023615) (lf 2023615)) (node (lf 1826911) (lf 806237800914829320) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 8707854069482969071624) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92919001325701) (lf 3260685) (lf 122055186694156) (lf 92919001325701)) (node (lf 11745419427) (lf 98966650126366) (lf 8191147092427720228900) (lf 11745419427)) (node (lf 139101174472885) (lf 8855247895680004816936) (lf 139101174472885) (lf 139101174472885)) (node (lf 6912811049) (lf 84670382014490) (lf 6912811049) (lf 6912811049))) (node (node (lf 10268893331) (lf 3178845) (lf 96762929217550) (lf 10268893331)) (node (lf 97318390292645) (lf 131953878499386) (lf 9445579739234849751088) (lf 97318390292645)) (node (lf 15369674953) (lf 8855446056262632734764) (lf 15369674953) (lf 15369674953)) (node (lf 62129856946225) (lf 122052099637299) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 51131384602653) (lf 864774700667502616) (lf 8707709960891962720276) (lf 51131384602653)) (node (lf 106114751783085) (lf 7084261376612771282968) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348809) (lf 8486511190180933402696) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445950812216) (lf 6493974564656153624584) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10625756950164884652056) (lf 864793392365174842) (lf 8191345245313766752282) (lf 10625756950164884652056)) (node (lf 12416622745) (lf 6862999529118679597084) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194702) (lf 806225706555179020) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445881521099733975230) (lf 5682263784414951669772) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1106053) (lf 70926621089889) (lf 8707556834106585333772) (lf 1106053)) (node (lf 1335331) (lf 1135030260728823904) (lf 8117333092335960277024) (lf 1335331)) (node (lf 138001528610987) (lf 9371909845535072895004) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101321437) (lf 135799081992204) (lf 15101321437) (lf 15101321437))) (node (node (lf 1215997190170861574) (lf 3522845) (lf 720657306387382286) (lf 1215997190170861574)) (node (lf 792726454291169416) (lf 123156577386536) (lf 8707854084876131860516) (lf 792726454291169416)) (node (lf 8523341883) (lf 9150548923247225389096) (lf 8523341883) (lf 8523341883)) (node (lf 16846250155) (lf 135800692604964) (lf 16846250155) (lf 16846250155))) (node (node (lf 101715631349909) (lf 3309935) (lf 1062970465587003406) (lf 101715631349909)) (node (lf 6936768500368374268044) (lf 123159530176596) (lf 12617187388) (lf 6936768500368374268044)) (node (lf 892941) (lf 9371981913024715604014) (lf 892941) (lf 892941)) (node (lf 2023669) (lf 5682227753418909384712) (lf 2023669) (lf 2023669))) (node (node (lf 121506840682637) (lf 1116978478823964700) (lf 6272613645666841002010) (lf 121506840682637)) (node (lf 1466515) (lf 7896107267041817853976) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 9298194958719975735382) (lf 16846135515) (lf 16846135515)) (node (lf 2072701) (lf 765686709349597192) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483200005) (lf 141304224686305) (lf 90169349013516) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 109961363914776) (lf 8707709967489032486944) (lf 88255274414894044026257412)) (node (lf 33539064438813) (lf 6346436652957855711262) (lf 33539064438813) (lf 33539064438813)) (node (lf 15772442787) (lf 103366105989134) (lf 15772442787) (lf 15772442787))) (node (node (lf 29139004497941) (lf 3178801) (lf 1071941381091704846) (lf 29139004497941)) (node (lf 129205167055019) (lf 131952938975276) (lf 8707709972986590625834) (lf 129205167055019)) (node (lf 70922862567473) (lf 7379481350381815316524) (lf 70922862567473) (lf 70922862567473)) (node (lf 139104127590573) (lf 16577331248) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1270046982634954770) (lf 3383707) (lf 6936696429023057936404) (lf 1270046982634954770)) (node (lf 131403519221927) (lf 131956697071716) (lf 122060555403356) (lf 131403519221927)) (node (lf 14295916691) (lf 8486457139288823463994) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 792708304429236232) (lf 2007157) (lf 2007157))) (node (node (lf 52229017165839) (lf 1134993976845107230) (lf 6494019610548032061466) (lf 52229017165839)) (node (lf 516153) (lf 6641539521041959993372) (lf 516153) (lf 516153)) (node (lf 123709890977949) (lf 9372026979807314968678) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224653501) (lf 9127526408) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11208302727) (lf 3260675) (lf 8117360102938608271372) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 109961632350236) (lf 8781650066171335786528) (lf 6641602578041397330052)) (node (lf 95509714830349899516968988) (lf 9371954882630858309662) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 135255434215590) (lf 98416223518740) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 117108257235077) (lf 3326269) (lf 999889283538255886) (lf 117108257235077)) (node (lf 59927477723179) (lf 102266661453876) (lf 9445723851124390985770) (lf 59927477723179)) (node (lf 106115557105825) (lf 8265006130714777223212) (lf 106115557105825) (lf 106115557105825)) (node (lf 132507192058031) (lf 1466456) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 51129505521691) (lf 14362435670) (lf 8781415872393642328084) (lf 51129505521691)) (node (lf 62126769446959) (lf 6641530511643681980440) (lf 1071986461069115480) (lf 62126769446959)) (node (lf 1761367) (lf 9150593972437638709312) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 5903651732698609958920) (lf 16443416757) (lf 16443416757))) (node (node (lf 999903581552459926) (lf 1135001673426501676) (lf 8707709964190497603610) (lf 999903581552459926)) (node (lf 9076653869361316282518) (lf 9297915703657241051164) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364418591) (lf 846775145363636232) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634616894) (lf 8781650052977196253192) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 900803497552822404) (lf 3244303) (lf 990868890010189836) (lf 900803497552822404)) (node (lf 15503515783) (lf 116558836432926) (lf 846766895805202468) (lf 15503515783)) (node (lf 103915996946589) (lf 8855274917277769089064) (lf 103915996946589) (lf 103915996946589)) (node (lf 8121000009) (lf 806234503990509600) (lf 8121000009) (lf 8121000009))) (node (node (lf 10671546515) (lf 3277151) (lf 1071953475719790606) (lf 10671546515)) (node (lf 103915460059301) (lf 109964048269376) (lf 129754184122416) (lf 103915460059301)) (node (lf 14228717700) (lf 9298194935630231552044) (lf 14228717700) (lf 14228717700)) (node (lf 8657969261) (lf 135805524607064) (lf 8657969261) (lf 8657969261))) (node (node (lf 51131384569869) (lf 1008889888743620632) (lf 122055723565076) (lf 51131384569869)) (node (lf 132504104607919) (lf 8855148807692109463576) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106505241) (lf 9371954905720602493000) (lf 48934106505241) (lf 48934106505241)) (node (lf 136905708437688) (lf 8191075019440519381000) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88521357631641) (lf 1116994971498381370) (lf 8707863086577828479002) (lf 88521357631641)) (node (lf 16711688377) (lf 9150395794262824747036) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918370892693662) (lf 806232303625043980) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023841401) (lf 6936642381429482881036) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1138823) (lf 116061638510494949099438144) (lf 6272613637970259607564) (lf 1138823)) (node (lf 15235063971) (lf 1144046256076603504) (lf 6936768493214165762080) (lf 15235063971)) (node (lf 9224227824150620029098) (lf 9371954881531346681884) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101321377) (lf 1062947927746248716) (lf 15101321377) (lf 15101321377))) (node (node (lf 1215997190170861574) (lf 3277089) (lf 81369766199310) (lf 1215997190170861574)) (node (lf 1400875) (lf 136350717116456) (lf 9445795905419894161444) (lf 1400875)) (node (lf 12953575599) (lf 9150593959243499175976) (lf 12953575599) (lf 12953575599)) (node (lf 68727060930605) (lf 1071955128611618852) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 720660063086346376) (lf 3408249) (lf 1153051255569743886) (lf 720660063086346376)) (node (lf 8707709974640019669132) (lf 138552693194836) (lf 130854501072956) (lf 8707709974640019669132)) (node (lf 15101190345) (lf 8264979113515059462196) (lf 15101190345) (lf 15101190345)) (node (lf 2007219) (lf 6493884492663606050824) (lf 2007219) (lf 2007219))) (node (node (lf 121508719730837) (lf 774706006654812190) (lf 720660608680460314) (lf 121508719730837)) (node (lf 103916265447589) (lf 8265096191712208519192) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070875) (lf 9298194964217533874272) (lf 14967070875) (lf 14967070875)) (node (lf 70926889361469) (lf 8781415865796572561416) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1122437) (lf 141303956250817) (lf 8781388846397831544844) (lf 1122437)) (node (lf 125905424130211) (lf 125354526933016) (lf 122056528871456) (lf 125905424130211)) (node (lf 35738221977629) (lf 8855193846986918133790) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906676963) (lf 2023438) (lf 15906676963) (lf 15906676963))) (node (node (lf 83418980840616371454885892) (lf 3309873) (lf 792721498568917006) (lf 83418980840616371454885892)) (node (lf 8633913991695816810634) (lf 98967723868206) (lf 122057199960106) (lf 8633913991695816810634)) (node (lf 96718788228421268288241696) (lf 9150368781461153497132) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135037413930598572) (lf 1112510066051481648) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 120407060603027) (lf 3309953) (lf 8191075026037589147668) (lf 120407060603027)) (node (lf 855780697969082534) (lf 131956831289446) (lf 129757271130206) (lf 855780697969082534)) (node (lf 981902380739747986) (lf 9150611983537613340730) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8389566549) (lf 5682263782215928414216) (lf 8389566549) (lf 8389566549))) (node (node (lf 52228882915343) (lf 837761898996252712) (lf 8117333089037425393690) (lf 52228882915343)) (node (lf 1515687) (lf 9297870667660967264284) (lf 1515687) (lf 1515687)) (node (lf 123709890928797) (lf 9372081028500401651824) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104664395965) (lf 130851011411976) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9740061028098481635332) (lf 3178761) (lf 9445525676248111906828) (lf 9740061028098481635332)) (node (lf 8412526040113556504708) (lf 125354795368476) (lf 93469494558756) (lf 8412526040113556504708)) (node (lf 139101174472891) (lf 9371720700947792756776) (lf 139101174472891) (lf 139101174472891)) (node (lf 8121016421) (lf 1153019920830693396) (lf 8121016421) (lf 8121016421))) (node (node (lf 7822122132367603810436) (lf 3440961) (lf 846770192460890126) (lf 7822122132367603810436)) (node (lf 59926672416805) (lf 131953475846196) (lf 8781713122063677227050) (lf 59926672416805)) (node (lf 141300197695649) (lf 7896107278036934131756) (lf 141300197695649) (lf 141300197695649)) (node (lf 9372026984762366017742) (lf 14899634270) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 33537051025421) (lf 16107266160) (lf 792714904183635988) (lf 33537051025421)) (node (lf 62126769446953) (lf 8264843990133075312664) (lf 8781650099156684619868) (lf 62126769446953)) (node (lf 122609976631447) (lf 9298239982621621616704) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040055) (lf 84671522357256) (lf 2040055) (lf 2040055))) (node (node (lf 53328528793629) (lf 864786795295408174) (lf 122056126218266) (lf 53328528793629)) (node (lf 3825639449) (lf 7084324429206577840156) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862875) (lf 1112510063367127048) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358985919) (lf 9445804897225986129928) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 900812294652502148) (lf 3178773) (lf 1152998479011446796) (lf 900812294652502148)) (node (lf 3288670245) (lf 131951999451166) (lf 11006574628) (lf 3288670245)) (node (lf 7084401006900703232156) (lf 9150449844055423057960) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8121098281) (lf 87966836219936) (lf 8121098281) (lf 8121098281))) (node (node (lf 14429642887) (lf 3440993) (lf 990895278289027086) (lf 14429642887)) (node (lf 130304812884139) (lf 131954281152576) (lf 999895880608448560) (lf 130304812884139)) (node (lf 1646665) (lf 7084360467899201519662) (lf 1646665) (lf 1646665)) (node (lf 141303419363565) (lf 140754065293400) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 103914654638235) (lf 711654512359882780) (lf 990873288056700948) (lf 103914654638235)) (node (lf 132504104607913) (lf 6420241640352802766872) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332287332377) (lf 8855473093253559795784) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389615675) (lf 6493992579054663139336) (lf 8389615675) (lf 8389615675))) (node (node (lf 123705863954585) (lf 1080969473014235200) (lf 9445795899922336022554) (lf 123705863954585)) (node (lf 9150449853405299277976) (lf 8264979100320919928860) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010329693) (lf 1112482575844458508) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023808625) (lf 8191020978444014092300) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 1335435) (lf 141304359002305) (lf 720652912099065868) (lf 1335435)) (node (lf 8338730055520019054755) (lf 85772107743256) (lf 8191147090228696973344) (lf 8338730055520019054755)) (node (lf 1548349) (lf 9150620974244193681436) (lf 1548349) (lf 1548349)) (node (lf 141302345474209) (lf 1153019920293822476) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10403094675) (lf 3260709) (lf 738675003700232206) (lf 10403094675)) (node (lf 1342097980676988962) (lf 98967589650476) (lf 792726998811541546) (lf 1342097980676988962)) (node (lf 12819325087) (lf 9150611973642008690728) (lf 12819325087) (lf 12819325087)) (node (lf 139104396091627) (lf 98417699913770) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 828750302635262088) (lf 3187075) (lf 84672327663636) (lf 828750302635262088)) (node (lf 61026184060971) (lf 131955757547606) (lf 1071960072789884988) (lf 61026184060971)) (node (lf 131956429406408) (lf 8855301945472603127860) (lf 131956429406408) (lf 131956429406408)) (node (lf 2023603) (lf 8117197971152999383048) (lf 2023603) (lf 2023603))) (node (node (lf 8117414157133615939732) (lf 864777999202385950) (lf 8781370839695903424538) (lf 8117414157133615939732)) (node (lf 134702859460773) (lf 8265105198911463276568) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810525) (lf 9298276029010826690656) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 8117360100739585015816) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11074183301) (lf 9482770506747171700928) (lf 765688908372852748) (lf 11074183301)) (node (lf 99517413531813) (lf 138548666662936) (lf 999887084515426336) (lf 99517413531813)) (node (lf 68723839311901) (lf 8486285987109820284958) (lf 68723839311901) (lf 68723839311901)) (node (lf 134706081079461) (lf 135804450734094) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 117108257235091) (lf 3408183) (lf 990879885126008846) (lf 117108257235091)) (node (lf 26941055131685) (lf 117659421818926) (lf 990885382684606506) (lf 26941055131685)) (node (lf 106115691421873) (lf 7084360466799689891884) (lf 106115691421873) (lf 106115691421873)) (node (lf 62129856897071) (lf 1153018270220443696) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 8043492070650799079562) (lf 11275427880) (lf 90169885884436) (lf 8043492070650799079562)) (node (lf 1071961176731410598) (lf 136355548954736) (lf 140753327095916) (lf 1071961176731410598)) (node (lf 14832804051) (lf 7896107289032050409536) (lf 14832804051) (lf 14832804051)) (node (lf 16712114405) (lf 6936642379230459625480) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606352326807) (lf 864785695783780396) (lf 8117360110635189665818) (lf 122606352326807)) (node (lf 1466535) (lf 6862945485923151052828) (lf 1466535) (lf 1466535)) (node (lf 1008927827197329564) (lf 98415417606152) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445872513900345000124) (lf 1062924286098604040) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9740205152083657170950) (lf 3293449) (lf 8707709956493916209164) (lf 9740205152083657170950)) (node (lf 11342766243) (lf 138548935098396) (lf 8781415881189735350308) (lf 11342766243)) (node (lf 139100906021037) (lf 8412499016312405999656) (lf 139100906021037) (lf 139100906021037)) (node (lf 7584145481) (lf 1112485875318915098) (lf 7584145481) (lf 7584145481))) (node (node (lf 7822230220957885309060) (lf 3391829) (lf 1071950177184858126) (lf 7822230220957885309060)) (node (lf 33538124849165) (lf 116560715481146) (lf 846773492874969136) (lf 33538124849165)) (node (lf 9445602264933595545760) (lf 8486457131592242069548) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9372026984762097385646) (lf 15973376110) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 33537319477269) (lf 702645114081869848) (lf 8781442893991406600212) (lf 33537319477269)) (node (lf 11216124835161333678124) (lf 9371648634557661675544) (lf 8781713150650979549278) (lf 11216124835161333678124)) (node (lf 135254830145686) (lf 9372081002112122585152) (lf 135254830145686) (lf 135254830145686)) (node (lf 2039929) (lf 8707556831907562078216) (lf 2039929) (lf 2039929))) (node (node (lf 35736342732825) (lf 1035923581135798318) (lf 999883785980543002) (lf 35736342732825)) (node (lf 8120639529) (lf 9297933718055750565916) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862863) (lf 1153019920025387016) (lf 140202833862863) (lf 140202833862863)) (node (lf 140204578824415) (lf 9395355660) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1155085) (lf 3293461) (lf 9445723834631716569100) (lf 1155085)) (node (lf 92919941079177) (lf 94569274638376) (lf 130852890460196) (lf 92919941079177)) (node (lf 9298023808193998979228) (lf 8486403086197690269736) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16040960235) (lf 1062947929088426016) (lf 16040960235) (lf 16040960235))) (node (node (lf 48930482233365) (lf 3309929) (lf 14898937870) (lf 48930482233365)) (node (lf 130304007577765) (lf 117661166649416) (lf 8191345257408394657840) (lf 130304007577765)) (node (lf 1925327) (lf 8265042160611307880494) (lf 1925327) (lf 1925327)) (node (lf 141303419363505) (lf 1062971569863491678) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 121506572230805) (lf 837755301926486044) (lf 1153002877057957908) (lf 121506572230805)) (node (lf 1080969475564880044) (lf 8264916047727113371672) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526963769417) (lf 9372062992111659581512) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980599003) (lf 8117306057544056471560) (lf 16980599003) (lf 16980599003))) (node (node (lf 123708011454621) (lf 1008922874092453972) (lf 90170691190816) (lf 123708011454621)) (node (lf 94905178124558541550665770) (lf 7896107269240841109532) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 70925010329633) (lf 1112485874379390988) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023743041) (lf 5903651734897633214476) (lf 70927023743041) (lf 70927023743041)))))))
set_option maxRecDepth 524288 in
private def p39108 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x128c4a3894307fa0fec193829b0f964b9c4a0892d08de24bc4a288d326c5525ea4a81ef25fa3b0c4a889390b0615dc4ac93bb12995256986893aa91714ac2ae530d80f6471c03c905702ae0564a4592e7260a1ee4986549380220074106846701a952462518337291f0f240e3548b80f6471c03c90570a0a051ca45548d8122001c095548b8b8252260ac9304a90f1434982530d8a1e4c32a1fc07d287d52160e8807b003e004400b8501290607242f284a7038e4ef44a881e31271520e49e81dd12a1520649e81d91271230e49788c2a8ff07744b0547d83b2078c4d3547b941e078c4ba547589460cda846d47513a1408e49d908d12793f6e03d807920463ffc0db8fdaa8f301f403d845d27e93d3e0ac8f4e868f0d1c4a15477929225643fd895ca8eb26fc3fd89cc84cb09943275473848a1acaa38cffb029644a2a37c26106d60cdaa36c7570ed551ae3ab9388a897126427154418e461efaa09c4a50db5282ea098a0b1426204c4fb5413a826510440789f4a88320444098a0aa86f1d14a1b543980fa01e4a1c53c5a78a5104a25546982da402aa28c80313950e562509450870b0e141ca5467929220444ab511b8eb21dec3f1508d83aa25227fbc07b00f2446c8468ff702964492846c07b035e06ac84648df924e237aa32c98110222632a31c07b00f207fc232819aa83b16e40ff941ca8c302bc4cd545f8712119c1f187490751507603d8079283951764cf8811135544de35487c0a23701ec8479137036e446a50aca15100e200c4fb4a15942a20444fd545b83a20764a2989aea8b3256c4038948a8af200c4ad545589c60edc19b545380f617840e4545180fa01ec1c587870839513e03e807906ea0c5403e8079003e00441ba86ab04aa0c3aa26c6ad0f81281e07280e3140e50344d7544b93fa204c508544991ae511e48d8918a88b1d143df544383b6267a1d6c389075951063fc87fb13e950fe369833aa85301f403d838b285150f63bd87bca8770e241f183a8a8731ab418a511d82964472a1bc6a90f7950d6a1a8a0f100e27d2a1ac805102627eaa19c9c7100a273aa18c0e9285f129c0e341cb81d212640e341c983920f140e5542d82aa3ffaa06c4a72819484688e815922c9466e916919b07f6484242ac85511b550ae27b84ee9103246c4405429892a1052a06c07b01ea5032a13c7570e860fa43b554258a0a06442df54238c4a193a45cc8d5124e22e2a10c7870fcd507e0b2911aa83b11b40d0541b8e4a0f3aa0cc77b0e59505e3a683aaa82b01ec03c801d0022119406d819ca82727e440a8a0ca823504440587f113f950464fd87ff1439503e0ac814b226950362f281cea8170e241d343ab87120eaa7c4c07d1e5e3e241938fa4a80701f403c94032813501c95282e32071501e16482cb20a5501650c8a1b0fea27e294dc2e525350ffe1c383fea80701f403c902ba4d240aca00c2d124a94ffe4068a18867b1dec3f2433b86760f0c19e53fd8d0a4fee03e821505692df65c0857516f94fe6109827090fb243443e53f78b2204fa3e2c38b082e1c641e743a587120e923e0c7c50e221f029fac38b0f02106a9f9c75d01da14ac2ad53f18eae1cfc9df53ef8e8a1f0c9f5c7210c89322e1c5841498f31d5c9f548bd8e8e1f0a242c48509760ec445e88d298ef1d5c64544e58eb609a4316864c823f1c44391854c822f047c1dc811689c313941da84e098e731e463987f918ed4fb63d688470b7a4fae1f993e98e821dba9f3cd531b3a20446d053e5876a0f0c1484db39aaa36cc3fa8db4a7c7062c2a385bea7c3063c01e8086a7bf20a424d87e6a7bb0fc414953db80764ec29ecc11d0236061e0c393d4a7af032c9eac0790072021a9e9c11d03820f3a47fc3ed03ea0472429c85311fd022603c830b007602229e8c039032a021a9e7c3ef0ee14f3664b875716e6323c64b53cb807a13c29e3c757278d4f2603c803d01114f1e1f98770a78b286c506880113f14f0e1f880ed02394f063ec86150dba140c2f3429584ca1942147c28f076e0a529dfc3f30edd4ef607480e70bd22e762828022972f2e5c5ce8ba30ac22ea29ddc7410ed1323e1fa877099170fd43b74c89990a323c64b8561191132166428c8b0ac6321a642c5690aea32125cbcb95173e158c5cb4b958ad215d45ca53b984da189432653b78e7e1da29dac35d2767218c49088b0a76301e404453af923e228a9d6c32d0db54eae1f184dea7530bf404453a78a1e41da9d2c50d26914e8e014827900b522ae42988aaa743007c289867f0a114e7e3838524914323c4450539d8b261cb29cdc51306814e6637c867f0d654e5e9b8829e914b24844525395808e024a9c9c32101254e460499371a6e222929c7c5970a114e3600f801505d602229c5c31f053d4e2639e876ca70f007c00a82f901114e161f8828c9227249c48948bd925e22f29c1c28500e14e0607e81e6a6ff1be49bec5130a45031e253877b018d4dee4309379923e21aa9bbc10b079d4dd648f8884a6e7221c9b8c92110d9227648a889ca6df13fc29048f991f623e2063c7590bc220743f340bb8176031c011536d89421e1c20c4247846e091c011536b87da4da60fd81188ca709b43295367a6ce36b43368ca2a6cf195432d8ca49b07195432c8d7a973315d42c185691732360c9b2c0ed0ab54d8e1e984210969) (ReplayFast.packedGroup 6 0x1ec4b3881b104a27ec50781dd28f650c44d7496792ce4ef40e8945324ab52044a4496783a2259ca298759039624f44ad8ec124aa176c11189590a3a253c4b9c56d1295259e0d987c703a2259c303897327d2510a4b9c1b30c0e18142ff81d100f607740f084b110264bdc97a92df0af225cc08c8197285e25da4b9c3f51d7e26b24b3d48513e9088e1fa93888397088c4b981cb13ea52144b98223039627d40e889670f1e141403d8501142252543fa81c91d7e03a40e381b30bce0f1c97e41cb83a2088c4b3948700f64c1441381cb292b25cc11185050a02269c2f68ec0a90f1404292530592ce0fb40e8930492e7259c0e88973290e0fb4982c4e309364c12a43c1d112ce25cc0d9880d0fe64fa43039443a4aa267a9f4c07b01d21f2c0e384a713f925ce4b382230f1e0744282807b0a0225cc0e48ebf01d2071c1e387dd0932179c97ec8410ede1c542ae4973927a088c282850103ba3b042f689490a024bf24b3c2230a02510c4b3940d282a25cc97ec8270a4927ce2c1947e92e725cca21822312ce5034a0a849b03a206cc27188050c0e0fbc92a89ac92e7088c4a84967a886088c3c781d100f601f497e84a7038e0f2419b896712de280c4ee897313ea52543e5882328fe15c4506497384465214a21496b8ae2159450693e913fd259e03e944325fa129c0e8807b038e0f2419b8ebf03921d64111878f13e625944b68967101a06cc3ec947f0ad215844b993e912d5259e03e84a700f6071c1e4833712ca259ca4a87cb10462816a3f856912e527ce97e944304461e3c0e881e3290e5254a3f86070b0615ac0d98a05104627caa3fc07d28fd525675f807b03921d643ec81b30f961dc425d548780fa129c03d81c707920cdc4a152fd8446141428085e925f9510e11181d10a0a01ec28094430bce072476089a5134e25844d8856b0b924bdaa21d44304460744282850128fa17b497e547fa53e439c19392faa8fb01ec24c80f5038d510e111878f03a2141403d80790022140400e941503923afc2f3875d288621043b787410e8616f406d90f1033a24eaa21c75d03661dc49e25415a82a27d4a3e896ea82b5054a3f8966a82b078ca2153bda90a252297ec1d100f6072497e530584460744282850103661f2c2f68ec1134e1fcc4d852a78b8243c22bcc01f0022005c28080ed2779088e11185791291495603d90e7035246f2111d2a71d824c140d981d109c2088c27183c709364954a43860f282952263f78803142d286e50d87f1142550564ae893b0fde50544ac87410ed9521ea438ec0a4ab4a9c7609255290f183c878545592b21fbc4ae525584464a9c760930503a2138c24d83c502320f1c270807b0c1e49540d491bf00f201ec2869002a777190435b525583661e3c874879321da49544c987ef279e263a92ac507002211a406586b50a3a13ba111d30503a24c3427092a71d820fac1f1801f002201f430790f1127e250c4a2893b08d211544a0824f128e088c14d9254a54f4a9c49e530d80fa125ca2a530b933e18547605305a54e185497ecec1127943c603d807921e2400c0b291be88030e1c0918400a5cf0e1c20052a783a201ec0e4861503a23afca29857903661f2c4fe87ef13f248963ab87709d7f01ec3e8c3b9076a071a3e5c07b0f9515e62bc81b30fea1f440e8945312b91f4675f893c8af33afc3e881d100f601e43f686150392471c4ca89b10af226a425a841f087e06844bb49a980f618540e483d307b60f644cd89ad12c21d0c63b45798eea1d4c03d81d10c2a07248e387ed095201e403e88d711a6246c4978919125a1f3435d833b13321b044d588350a3a26b4a40902313420f6c3988767033a15e406589a2932b471c3f6807900fa0e544128821133a26ac4d68777084e0f6c39884b511b62374495879b0cee19a43498697132a26a44cb82410625471e2418489133a0e544d850f18296053c82750eb91a63b0e497892c9d7f3b0430a81b30fea201c0d38ebf29011f4630787d09d7f25744ac8759191d1f463e88ec10c363afa760c07b1d8247040d490ea9d8301ec0d581af21453afe0d987f5100e26c44d68759191e52023e8c1d100f6183c0e4476b8eae4eea25dd43513f10ff63ab83f30ed50f5e0db812a864b0f1427141b583fe13820d9d0f11d8201f49538ebf00f601e40d9893d07fa06d44a1832506460c9c25d893b03e6514c0e4895d0b8e17743e8894f125a24cc497891b11a62304761819d20ae24e407283b107c20f5c4ac94271289415e03d80e90192071c4a2849f0932251c9b189489d8706cc49e83fd00f612ec49d81f3039217744a78ec30b6e253497e85630aca25646478938897706cc49e83fd00f6471c03c905702960564912861d260906d60d9893d07fa01ec8e3807920ae01f425183370792071c0e781f30c26522449d41b380f6471c87881b7261606a491281b3036a3b0403e92a700f2415c75f92e70c264c140ac893b03fa07fc49c894907b212ec46b88d3123624bc460892d0762096c191894306760cdc35d84a50fa22572973c07b238e43c40db930b035248940d3807d254e01e482b85050a0252542f68395128e0fec9738191290d0ff603d949707fa25243e5c49909c60ee40e343fda61a43c4a4b9225127601ec0e485c71d8201f495391c70a0a1404a42895d0bce122407a81c7093e)) (q (ReplayFast.packedGroup 6 0x481c8a981b2a40f01f403c90391fba088c30c8847108250fc3ec920720a947ee03c81cb1232438c111807d02b243a495091fb036618644238841287e1f649819207864e250a25dc4bb286a4ffc50651fb8446454a871d01902b24872755c1470a0a17043078505028e170c4f985490b82088c03d81c90c3e06cc87181cf078e129c75550e38366088c1e6876d22a527ce48c81470446072c282807921c640646ff8fdd1fda055482785c10b86184c30f9051036606dc4f99152a3730ee41da81ce93e701ec3a0876d07720ed41f481cf07ea27ca8a9d45912b143c64cf89af100e26b2871c919028e072c282815902a245644fa912ca093184c2e04eab8eda51da48cc14700f601e480189190a1a46fa48cc07b0396464428289f4887f051c0e5850500f610fc8c8891913eb18742e0443f839601e421f901902ae485a21fc505028e01e482485c30b8227d41118011003a184c30f81b3087e438c75592e322a606dc2a49459127a25640fb876d07d2035221fc22300f601e403e81571bf63f7481c905107f606dc878843f135e415c4f850f180f601f44cf89e720af127c20a5049a0ae056c0ac9048a0af413c0ab92e0923301ec03c89189f13126c26e4ec1937a048c4cb4a0587f6055c4bf49f582a2054c82449f3a8c22582481c9031331251602d8883922a216a111c22312b6220c0d984cd0f9725644028950899b1d5c9e742238446220c4ad8617128a07fc30e820103f227cc0d987cb12ae13343f8880312ba25643ac93df0e221db24f9c07b0a3a27cc87491bf25fe06dc49e49f38022005c03781b30f2627cc4fa86f91286252c7c484f928fd27d603d91c302b224ea4f9c1b300fa0cec24b83370df20f2c97c93cf13531d8c4ac494592b6220c0d982230a0e01ec03c801100fa00748018fdd207225140ff86170c3a08040fc9051209e06dc3cb879312ee412482981551fda03542288463133a265c35a829b0df225ae19d8998928b01f403c903900f6400c4ad88830366088c2808525128a25ac8278191285241241fd894692d701f403c90391fba1e4c82986f90676415419389dd0c0241324a2c07d00f240e47ee85050b82413c3c990530df20cec82a832713ba16944be4919a372400c0b791be91f723ec4bf843112f523ee21984471379220e11184d32852141c03c807d12b6251c3e588fb03e224f448c842d086225144a0830f062a092c358883712b2220c4b54919927a134c3e5850500f614048dc90e3110606dc4ac92e3104617b247dc95112b614142e0893b0b4a10cc97048838e621d4426987cb12a250a44a387770fda072c03d807900fa048c49d81fb1272038c2c183e10ece245c48c891d124e246c47d892511ee220c08280ab0346167c3ce860907f606dc86a496b92b601ec03c807d237210b4218894512820c3c11f824b105f24fc33889528f9750a44a3807b03fe07e449d893d0866048c8dc42238a0e140403e882f12d61f2c41d82230676125c4d1c33704da1b5a111c1cb216e01f490385070a021b7411147cb839601f4903807b232206cc3e584e1261a268c2718495127a250c4a38123053624ec2348940934720bc4b583ef28aa256a4b5c3950936514c4b5893c905f072c85b807b232220bc0db921f0ee20e5424d896b839601f4903807b232201e480c801f0022251c1fd8123242e24ec234846512820a6c164894323f651bc127482f839642dc03e920700f624f40e487cb12da1dc43ec822392860c9c91141cb8396256c417822303a211b44d184e0905f20bc11181d1135225ac4d1c9a30446140441885249353268c0e58505254e26424d1c1cb12b620bc11181d1106625ae3e5893c9207265c14d899c905f088c0e581d100220074760882f1276075c0e990f112b6254449c86110b6a0fb427084e308ce0f1406e8118905f3b0411181cb105e07443b8895b08da207c270482f8446072ca0e895a8ee3141428085ed28fa179a111c1cb0446256a2eec9211205088e3b881d112d63afc11185dd03a201ec28281c90a02179c07a81c7093e12042e38ebf12a225244ae894703c2078c3a98779127624e43e78119126a215482b45dd8fda51ac9e242238396256c111896b00f607440e485dd12da3afc3b885070a02268c0d9882f10561b744ac8939129e250c2b8947e93471fb4a35947684471dc44ae896b03a201ec07481c7093e251c3bc87530396256c24083c70392171c75f8119044606cc3e78611125a43c4497893b11a6415a111c7ed044651da4b6c07b00fa52424b5c77112d625240d981cb0a0a14044b68ec10be225743fd875d29022564111895a92db26c44d787fb135a1d5c111948092d71dc4282850112d617b47609483133d25ae98594810fda072c0e8807b00f2185430d8ec121e226a44d791c712ee20ac0ce81a1135a02ac06580c9083e268c4cd84b50e66259e45c83848ee3072c97e877112ce505440e930513f5259e3b892fd0eb2072c0e8807b00fa514c0e48ebf281a1f6419d8967103225b44b589f513ae27cc4fc496d80fa0cec4b7896d140a25924b5c07d0676078c4ee8a0312d651fa4b3d47b13f51dc64b3875903a206cc92a94531d7e1dc45055255a5fa4952982d45b12e94bf60e892fd28a6072c982881d0c2a3b044d753058396256c0d987590446259ca338958a5fb521c4b3c1cb03a2) (q (ReplayFast.packedGroup 6 0x53461f584daa8231a34a0854cfa99a406c802814f20b95336a66814b02ca4732a66d22b02b2464aa65c27b00bd532642c88639242218a764cec91d960f3aa63c241051d531602184f0a6db0e2c9b654c38b1616faa60c051004547ee03e91faa97f52fc83c815b201952fe0ab816f23cd32ae3c28414995332a464c87f9195552f61f69495023952c624c94b1039910661c5849f083152ee08180589fff3ffc0b1814d02ce402a7ffd4bb02de056c7ff54bba042055c8cc54b98c2a12f2a5bcafd15e21fe457c548b8eba522aa5ac38b083152ce1fd9212a9630ee426d455d8eba1572a57c7950f32492aa56c89703c9221644280b3123e21daa55c4ad06bd529e03c94a6a95312bc22554a785e2085415c54a5841208141f684dca9471a2c36e54a1807205ec04f80dca93f03a4483549d95ee1474577549b84f65266081805ea92f02cc43cc85910b7248443c4061922a216c02fc0610002017aa4ac3c509b552461b1885b122a22caa42d4850b79521e2a2853f288523fe07488fea90b1514a41c53f28a951fe2f3875d01ea1572a3ec02b004e3c6a43dc91510f523dea2388f6a8f71a34284546f8d1e519e346872ca8c30794a2dc885123e2242824c58b2091515628494438d121a1c396543d895a07a2a1ac09b016150c62c59057287a17b2a17c07b0a1150860c585bea83b18742905411843a0aea50ac619142950163f085eca80700d4089828700ed4ffe38987210f854fa639e87c2811b01e401d82f101194f3e3c08416a77b1a2c17893faa7130854127530d87da136a985c62109794c16086806ea5fb13ec49652e385e24f6a970c03b254f0854178824e91972434465521f85b60b648344897921a225a451c8a3123e22ba474c92111d147ee3458508a38f0fec57550e3a876093a85bc58b0bd9415e2c587d90c2217b282ac7470f793f7603d809f27ed3afe34582ba9d6b1d743ac85f09d671d743ac85e69d570efc394864c9bf306441064a19804a016a445c90d111528563ec85ec942700dc03949f385de26be10a825293570bec1bc44d78992135c1e7499b871e0e340114995908e1b4c420496b87f62a8245bc8f1116d24be00e8013011924b6020854709dd24663428508920f01c403783f10231236e01b84f08bdf23c448345eb8bde13f42f546d189fe140c2f446c98da21b2428448bb81e2156a3f3c7590942508220ac7590fcd0e9e1c5845907520e9c20a803f047221ae04f802287e70fcc149479f871203241f383a88edf01ec03e876d8716415a25ec6fd0a4910fe0c881890a9906ce11181cb0a0a01e4008801d028e10fc48c89f3097a0e6423d80d5072a043c1fa90e31d7e27f42e081b3143224f225ec43f083e088c0e5807d14261db43f684bd0ede267c4d791c7135a12e4469892f125a1e7c41a8995135626c43a987750f9a1aec360896a8f3f088c509876f039626bc4f98919028e141403c85c1134e438c2d28207209e43a497a80fb021a3e7c0128047012221ac48f885709f201623b7c4bd0eda284c4f98919087e051c11185050a02048c50c85c10ede17b450a476f8eb20e5423d89ef07421dba25ec76d14262464111875f117612f44cf812314321e7c4f348bb8eda284c48c8223135e048c50c89f10f3f0e5442044bd8eda1fb421f841f03960f6c25e88db11ba24ac46b891b11761d7c50989f3015624641118731070a1e7c1ca88411432266c4d8839d08b21dd44cb879b0d26500a50cc1cb00f2286485b90e3036e184490f4a198c32187c50aca1502b243a40db92fe942b01e47ee81b720a11e7e3b687ed142627cc48c843f083e051c11181cb00f201f423e847b073a0c4c349879f0f36167c0ac85a50eee438c7ee89eb133a06dc30c90508edb284c48c822303661db4878812313fa0e544f389f1100e27ba4fed405143227ec3f789fc8edb27cc21f8147002200743ab876d07421d0406e4a1393e6246421f81470446072c03c8eab21c647ec95383a1142a0f1c6fc8eb3142606ca759cdf9087e27cc111814700f2072c48c8eab21c647ec9538a15094e0f1c1d08eb29bf301f421f89f30446051c03c81cb12323aac87191fb254e0e7450a849f08fa0c4c1e183c707421aac146876f105f20bc4ac4a198ff6201c50e4a15887e27cc111814700f2072c48c8eab21c647ec95383a11bf23ad2509c76d13f328544fc8a191016284a81cc5430e5937e603e843f13e6088c0a380790396246475590e323f64a9c1ce8df908fa0c4c03d81cf0e060f341d0876f0c42211a759c2230ede20fa6fcc07d23f601ec0e783c9066e01e40e589191d56438c4f9810701c210fc1118147254e0e742838501072a11646fc86dd0d6a500c4e889cb13761b04a088eb320a937e61118147087e27cc03c81cb12323aac87191fb254e0e846fc8eb5836637f6a3691529bf3088c0a3843f13e601e40e589191d56438c8fd92a700fa01ec22c81cf020e0f2419b80e1073a1fb47598dfd1bf23f7481c92e10e06500a759c1cb00fa05648748eb525423acc93282c925c326fc4b189bb07b20c8e1918484a54f01ec008801d08f6035424f8107039d47ee03c81cb12323aac87189f3087e051c111807b00fa07048fd87170e220e8420e847aa3f747ec92ac7570edd488e048921780b2481e435891f10ad47ee03c81cb12323aac871822323f6) (ReplayFast.packedGroup 6 0x58561908094ac270b1414f55158d165452b08c183010d583e43688870255582eb0580b2ac1b17042df87470efa1cb2b05c00700b11e1e04d855489431e1c25087e4ac13127c0a15607864e4e44a80560591ca1e6ab01c30527614e5e1939396ac0306bc2fc95c4abff1424afec59b0b3257e2afdc2eb276157e631b863d0e5957de4878872abeb009c02395a710ae4de4add549fa93e01baaf9c1a928f557c6ae08094abdf011cae3400d91160032af6c0f50abd57ae3a28644abd30f9c1d455e78a825622af2c21505e6094aaf1c5330ab957860bf95df813e050aaeec1430f12105aaedc58b0b79155e2ab853691c31df43de48df847a008a2aac1ab025514f6021859b0b3253f427a45298a52155429e88df11c15766ac48508abaf0514aeac4a10f0e105aae9c1a90256516c0f355d18352547c095411182225382ae7c01b04a95736a219514ab970c9cabd95c9a6e20252ae3c1af0bfa5716adb95c383ce570644b8870ab7f13e451755bd822e287aaddc1a9012156e604d80b2ab6f06bc04855b5842a0b9c12955b38cfe545603d9514ab630874318553b8c8254eaad7c641291156b61f3811cab57040cad4c04700b1569e07e8058ab4b0ad415c8261093a0cfaad1c31d012556860188086815b084415f8229015a2132acfc30b00760212acec87d10cd566e43d8888ab330fa4a36559787d60a32acac3290569564e0db8094ab2303543a780d6ab1f187c2e0558d8432008aac5c36b0405562634195878d021cb2ac2c0d501ae1d3ca0555838e9a0eb2ac0c09b02a20f5aabfc24f04a618fc1d4557d8e0a1eb435a557b85925402abcc07b0b221422abbc8b706b954061089500aaeb535439686830a1155ce1e2833caae3541c9038056aadf028429b556d8042094aa72c6412989037ea7283a881b3037c00980d8aad7163c2c894b4aad31a1417682b4aacf18dc31e84e729aa170cab2c6a30a11558e2cc872caa7b1ecca9e556182a25472a9dc67f05fe54eaaafc1b7012121fe455887eaabb4ed4041555b8f561cb2aacc7ad0d61555e4308082aaab0be49e4555387ca0ea2aa8c3e50e9e0ea2aa7c30527915536021954b8c8213d29bdd37b0105552642388452a8f1dec3f5554589421e1c3f555438c4a1932aa0c327272954fe27f86b2aa7b5354284553b8df61aca9bbc11326ed54e610a82b8aa6f1274a5a55358c7a1adc3a384f4aa671d1c3df553180720372a97c03b05fa0212a96c52f015154ae3ec85e6aa53026c0aa812aaa4f1e2c20c5525879e548e07780f3004554869bc8090aa3f222c4388090aa3b026c0955397a72e025aa8dc89b0459546600c806eaa2f084414f491385d6244aa8ac515271d544ea5a8eaaaa2313bca87c74b0c8954360178231016e542e319853909e9542601e8086aa0f011c9c955058fd620faa81c7230ab95406193829e918b12dc46288d4926b231c49a54ff808213d2a07c173281d53f631d86430e5953ee3128644a9f3002c11654f782164f3aa73c09b025d52e604f813ea9271314a7354898082151c27a547b808e0242a18c107021e0f3aa07c09f01ad501e2c6858f0c761cb2a02c31d05414f4e0db83d7000e02429e7c28105120f3a9e0d37901254ea628a9430a6c703a49e9530b8312524a82bc7ed28d9360e28a93c0972b144c9854a1b8a2a52e250ac07d123124de28a8a14924f1454a024925a912286a490c2bf280d247e0a8940e923701e49d447558b062e522aac7550aa91d9e3a887668f9f1d4c3e747cd8ea61f3248ac6571b052436241936291e30e2c9e748dd80fa51ea468c51520ad231e46e88c6911f237444743b192360ec2467c8d1119d22b646888ac90eb234443a484b9242212a44dc921113523964938924918b249c46248e391e224da466c8f11199230648688e4909b2454426484f922a238a424c91f10910ec646083b0801b213c006484b90960032428c85100192136426800c9093212400654f580f60722a79c175010d508e41b84cc84cb1d6c13248bb8a6622ea19ec759067950463ad9422a7bf1d649ef53f780f64fda647c757191d4ede3ab93b6a77f1d5c9df53b98eb64ee214ac75b0529050603d8140827b01ec09e414380f6050a0a2c07b02890ae603e82b8856701f415947e38eb21f8a20ec38b0839106e1c5841a8fd71d643f547e58eb21f9220bc38b082d0ade03e82b6857701f415d42b580fa0ad209fc07b027d022e03c808a810b01e404247698eae1da23f4c7590fd102a61c780a887530e241d4464f8eb6193a329c75b0ca5192e3ad864a8c9b1d6c32646518eb6194210fc38d043d021e03c8086a6cb1d749b245598eba15622adc75d0ab5157e3ae855e9d5701f4a08471f8e3e3aaa9fec2f327f94f4603c93d091df243447742a980f600841548142a9e30b9c9fd54ef80861514a76c64309e953562c794d4a9d713f42df490f91e2243aa74c7c90d8d539e26a94e0a9cb00fc12954e1809a5382a71c4c506620e02a70c04f079d3afe03e8ebea9bf009c0808058a7c301e40c78031010d01de03c93e080eb07ec57c400f80ea003c03b54dd8e8a1ef2a6dc04309dd244e03e868b065a0ad245fc61b0a491c36081860303d909661d8870d122622fa128c259002a0942a6cc3e501a9535e296859ca9ab163439654d3915622329f4c84327d22112443c921110d)))) (q (q (ReplayFast.packedGroup 6 0x21abb5c30701094e060b09380889712bc22557698c2e1482a8ec1492a395d9e1f383a4aecb064c042575baeb6024abb1c01302855d8620682b2aebf0fec151575d9002350abadc873121e1b1abacc7c91b415d5e01a95b4aeab192c32887211d5623741e185972969244636288ad915a2442ba9c6250c955d464798875012135fe3e487631afd21e602e887901615d3e3b18b06ae9b0acc0108142ae9706a4096574980624ec2477d5b70bfe1f240d785d390e223bc2e9444b8f2e112a6fcc4cf1bf15d1e0dd8202ae8b223445582a2825f0fec0ad812eae87060cad055f1835257c40f45741814606e409f573f87ca0e92b9ec18d01095cee1ce824eae3b0c24342971cae7318fc31c872cae6f0f9c068811aae6b06bc65e5733806257eab98c407056d5cbe3dc861d03221adc2e0863f0c725352b96c2f32a715cae33f966719561422b94c30d01155c9e2568362ae4b053c095572380620bd49d8572182c6020ab8fcabd158e197c562571d842a101c15c571b8a061a7c2e157198c1e1482b8bc4b30c0e07b2b8ac21505655c4e0538536ae231854381851eae1f1d1c2a6570d8f5e1ae2b1ec58b0c2258f2b80c58b14295bfeb8096feaca3060cb28570b8a22156a5d4c76317515c260b4815d245d5c1e0ab93d2ae0b00f427a570189625c02b81c49b2df15c062579220adff48bc25992e4adfb011ca6f56fb81fa2d3e1c98b4eadf30fb426f56f781da1572b7ac3c5076a0472b79ca5d14a2158c52955cfab9e01b2b78c03709e95bbe0db947aaddb05a416f8082add715b458d56c98b6a1d1c3dd5521894e1fa265fc1990109320e3a883e101c60ec2067c0cf017e008a5ebc55b172d2f4ea7e843b808613d221bc43b088210bc68a442b886e10945e9842117ad109621b8425085632fa63fd6c91906197463f4cbd808e548402d443797aa32f421b8cc4a0bf0b3416c929b254940b682f902c99ab064423e4cc3add63354661842119955baeb758cc5085a32fab75c427087232f294dc2d125355ba613d8c88adcf03a40e7527381a249ca073c0eb01ce008ab72c18b0a8e010406e56e38a1e36ea90bc047242e024ab70ca910cee2cbaa98c389071e54c219ac333066a0f3ab6fc1910f62171282fc2dd20bd4f4e9ba937927a55b7637b966aadb70e4c13b8230adb3218c041556180565582b6bc0471e355b560788022ada719945835561aac205444458867010549ce3a783aaa0bf417c97282df24d1417e16c82d524e540b6816905f05a640d2b68caab155215a45584d65aa46073a047c047011d2e8e251849f1d7d2e4e3ba881b0f3a23944984b8f97462e3c6b28b910ad22e4a6b2c5710ad635aa5c7cba31ac22e3c2c18d6497475b44b698b9f0afe2e8ab69c5850b023632b68c5670ada15bc5d456cf9d8623d2242c34b04ba1212b5ac3b324a931f6b5a8c7ca05b0b7416b82db20595b3628186f70d6130763328c1cad97230c49156c98cee19846bc56c78cbe19d433c8ca2ad8b140c27e96c38eb61d6436b56c1808e3e6ab5fc04700b55af62818085002a0ae2b5dc03f01a95ae628283c12d6f01444cd5593813636126c3c09b02a63616ac98d81a6e60f5a5cbcb970eaa15966c0856b0aca361a6c0cd850aee36323aac57d0eaa15c46c05627807e036406b83892c4d5ad6b5a96b70cf219ac64f56b7ad6a32943398da8ad6b19d433d866f19395acea70807298fb31f4b598d730ce235eab59c66d0cee35d263ecc81190619a463e56b18a261bf428f56af81e603a403756ad84c24e12b55c0312c055aa60a19659027d5a9e3e485d2ad4b0664180808aad47004c04356a1899e0dfab4fc17927ed5a762cb81bd0bd15a6e01e84eead331a1415c5697821e1354106569582865a4e01082b8ad2303f40a4809b016621dc9bc95f2ad1f027cb46c40702855a2e3f487e3076a1c44a3656898b2e0502b43c0231336099c1e7477d8efa1dfc284449189221f32b42c31f05415a0e9f88c7909e55a0642288430e7a4efab3fc68b29e159f630e8524acf71de49735679892a52d2b3bc1ff08ca137a40dc7750f991b4e40d84a50da60cf2b3ac7490f0252d49fa83b5093a4ff4a0544898fea122425b56738d921f92b38c5750ecd59be3a4879eacdb59b46418c7f0cae31f2b36d66d0ce219946b8566d9af2196c6ba4487890e512640383db0ece512425b566b8cfe1ad2b34c77b0829599e2c596658a2a1422175c2eb2791598e3c082b8acc30b9c10a85030b22163c9fd82b9065652d2b2fc4a70fd5246e01d891aacbb13fc36885e7094e1f92b04d6092971596e09f81430b86596624f88f0acaf1f6442256558a061acab29c1792ca316442df564f8a0616faa95c6112a55593601c81950109569e01395a6ac97152c81c56498b2e591e0bd94b8aa571454a955521aa42215ab22c173037a52e2ac3c6b90d661df4ac356438d061a042a296418a7e1cb2b1fc4d9070558f63d685bcac770844116556faade510ab1cd5910e5958de1ae80952c6b4de44575633916e0d8ab18c6110b8158be18e9379275e4e4c0049612ac5b165c0e6562b915621cc04755ddabba1422b14c67f0db9585e3a69616ac4f02741e75625882e1e2428456238f0252d2b10c283049d587e312872cac3b16543478508ac3716542c995f8ac33165428456178496502aaf7c1032bdd) (ReplayFast.packedGroup 6 0x26443cb90f507420e74a3690cd131e0b2440397a68f230d1c064947912fe0fec87a839d08e2517486644878da6240ca12834701920344282807900fa407c906848702ae0564914923d073a183c2e19201247e11c41648996890f01f4369920d00f2407c4819425068e03241f38977247e183c30a923d248a5e944c887970f2248a41d0839d28da48044c782c9090e5e9e4bd846313015e9603e920d00f2407c1a380c92f4950961a380c901a2141403c807d0b7e509480f920d247a05644c48a012f4b51e44bf83fb24520e74238920128bb0b244bd54258a0a16fc03c94251fc241bc0d4814f12ed509628285bf0a02052c47e898912ee441c0ee8605140248fc4c094252219240e369834701920344282807b00f214048049197120616fc8ee8165131225dc2fc81dd0c0a28048ef898123ca509640f85ec920701ec03c90090da6465c1a380c91206472c0b1893a920701ec03c9009097201f403d91b500f240241a3839d234e0b2436991972152032406885050c1e170c8ef8471035e265a369c3470192034403d807900fa59bc3699009236a477449d894d02de169c8e5895b073a469c16497a68da70d1c06880c92cde01e4a12906f2f3e056c82d86d3127a08240918451128d1b4e1a38079284a0344064966f20de5e7c0ad905b07423f8403e903f07ce188430b820120ee51b483881b7133e43c44d6947908e21feca2e89030da626c2bcfc347019224eaa12c34701a20324b378347019201f449d942502ae056498d92bf073a0b24941566f8a0a18742df54259276250449e815702b2048c98d8459128d266628692f490ab143495f45798f8212ea25cc50d23b90d1e42a807b0af2448425c8347284a26648ee816b1275215625c83e70a0203a40fb97a1023515e61a3942510aa15e484b485589720d1ca1283e710aa0f1408d979f0c3a59babcfc5012f41215625c83e70a02215408d979f03ee5e8627d8520af3f12e41a39425133259be49d959d82a205648bb49998a0a18742e0945f04112156a12807d0792567419b885501d201f40a881592292455c8bb831d2f5226640db9178ab3b03a425c8347284a21540a8815702b2458c8bb84cf2f4224f242ac347127512e61a3942507ce04640748855097223f4899857982a224ea25cc39101f650941a383e702320f141e480e910aa12e42839097217a0544811897728be48fc2bc850f0c2a442c26f870706061ad225cd3f300fa0cdc25c53f380fa483447e90da897312e484b90e70056026c0a882c30162567404144b991fa44cc90d8151097123f60a581a912ed215603d9121232e057449d44b9863a25f21a3c3e700f601e425c83472152215408c9197033a03a4bd491df035e24f242ac07d00f612e41a391b508de1194239942503fa5e9442a91bd11eb0b0c4a0485580f61c248f2860da84e12ea25cc07b00f259ba1a3c3e700fa5e7c1a384b902320f141e483370e020d0225cc46f08b61194239841f284a007c0088017003a07440fe81ef128e24f4246895b129225047c48777101a12e4306860b0b42171c2e5894d27e6253a25cc8f511fa230c42a83ff058612e243bc7230fc90d1ebcf846f08b61194239942507ce0e4443b81fd128e007c008801700fa00744ad89491282250c7c483470536203494f8709258d21de0a380fb00f601e403e8119033a03a4bd4923f1206452496090db0056026c9e9887701615ea63078578af3f11bc22d846508e60f9c03d80792f4a04640ce979f01d25ea291fd23f217a06ac884523f836e06a491f57a98a0201f445f942713f2491488692c70352240abd2c50103fa1492bcfc07d0232045c1e283c9066e5e7c1a0542587ce01ec03c807d1fe640fc7f090092f52509408c8117203e0f141e480e9029206a44bb846508b611bc481833706821c04bcfd37d00d60e0aa12d7a900f201ec8048ff307ce141400880172f4a051c0aa906f0c3a50942e0947928be11c43d8946b20ee282c9e286d32f5615e4bcf811aaf5701e403d90091fc201f481f90712cd206dc2538902af4b24ecbd4807900f640247f0807d207e007c00880170a0200740fe847308ca116c23781ef0a4a251c7c4894112b6252449e880d053606dc83b90710e125e9482657a980f201ec804807d207e3fcc1f383a920b61c441fd8153083625fcb37c19b03fa59bc0d157a788e22502bd2c5050a0207ec0f781fd08de25244a089430bda0d54a1f8956af471ee435a57a1834e06dc8bc861304115e7e1f39273003e5e7c46d806b04a559be064850507ce06441d4966f0e9e16f2bcfc2452f3b139c0384a01af3a168c2d28a00af3b26142d08990af3717242e689a49f132544011482387de208c7c453b386be4ecc04157518fba07042f648f3991e4f1c00745d1aea2174243ac87511e504be1fd812f29a65a12bccc46909c1025604a963506bd5e5e01a8397050e093abcac0312e795e4e16994aaaf230664bb5578f83060212bc6c147010d5e2e108938aad1b1644b4657898f6e1cb2bc2c58b0a225e12bc1c591030a5e0abc3d36d0bd55df6080977cad1f05f4b4757858c1e17b2bc1c40702815e0610882a2aeff05ec9ea572785a65c9abbec4f900bd5deea8383212eed5de618e95a32eef58d41ae576b80765daabbad4432ccd5dceae0947aaee30c741ae576f80760c1c9d8576d8076)) (q (ReplayFast.packedGroup 6 0xd1e03c807b00da40240928011003a051c06b834720b6056c9f9434780da01e4a0a901f057a01f481f839d20620b2c15f9073209a01b403c884b20ee0e6403d83472011505600e8011024a051c06b807900f601b4804814f27e7151c83753538a1e4782985c2c905a24a1a96fc73128910c8e2318467064549162869176a20f14143d896309de71ec42e04ef1a4aa211a773c3c9068139de3bc87ce9ccf06bc8ef4e638a1e4d4271ec50d1f7538e637c851e9bfb0f943a682450755282e50582c3059a4b7a505d29f05b24aaa49bc981131a2044a13898e924b219c4e648f58c821aca46ac7790b9a1f3a466ca0b10cf1d0c1f4404b8fda203440989cf139a1d24acc40498092012c1d8482f83a253d4a0a475381a616ec08f88bc87d30fa492a44b987d21d0ca0544878b6a035a242c47308e225ea1eec4710b850e46237845b13790c8ea1989cc81c751944c7408f8e0259f2036c4b9024a01f40368e3921b638f419190f5059a0fec4a08947011e038c49f432380fa01b486d84871276049449c841f08de250416882c3059220bc866406d80da01f495943178a1e4b0a047c50700f201f41f2823f061e0c5ca0583730e9a1d24358406d824a121c49d8867128211bc047823f0972049c008801700da3ea4012808310c24de49ca831d25be0bfc287931c81c724e41ee807b00fa0e54a1494790ede322c24e895d1292256ca40893d12861fd40718484824f0494282807b00fa0fec4a38395285251e43b78c8b093a25744a4895b290224f44a1875306461fd40db83271de239dc77989371dcd023e243893b10ce250423784b900f601f404783fb128e322c20d83b50e22502a047c07d00f2121c49d8867128211bc18b830f097204941c885070022005c9378211005a020c4348861114222ac9bc8229045e55ec1398633263e01b437d8fa90d62011c3a494791092502c4a3812707c6023c18d838090cf121c49d82bd05a20b0c16482cd10ce49bc943926308e61194425895b12924a2c403942712b1219e16682c305a2121c49d8125127220bc96f82cd05a2049449c848712760b0c417931d057a1c1c28386b512ae1acc4338749048a0f8c92a893f0cee2562433c50728e60e0a417c39708e6119422d839f12b625244a3877707b2120c29484b511aa23943cd873124aa2562294c7ed1bf912e6243807b00fa46d425c82bd05a20b0c16482cd23c246f48d391cb10960e7c1cb91e528da24ec4ac847308ca516225cc07b1cce398c03e91b52152121c092801f0022005c00e89391276250423791cb097214a44a4832312b61d242dc8f8903c6465c0c583a9075a0f941f4824b105d0c8e49c83d900f601f42138947072a1dbc645849d12ba520449e89430fea038c18e83228a5312e403d84871276250423791cb072212a4462894d11ea21a443388cd112e14a422748f580f60044041802d0a1e469caa591e0918b1d3c069943a8a531e3c1f184a90b3e24ec2378125127201ec85485050a721cdc2de85f328c607fc055919703d2038c0d791df0a5218444a781b523ca176c1ba89250e8651b225cc07b0971121e092807b002201f400e814711ea441c92291b523ba05ac0b7912123965644243839912722504238846308b2256c5078949128e51b41ec84830eee1fb446292e6a48b23d403e8159257e56740ab931b073a4a0c16483990022049400e81472b2201ec9149107128211c42318a0f041a1884a365229a20e465c0ac923ca20f052c0b291dc92ef055c0b1919691eb25dc2a388f4941f25244ad894112b21cc422c94490906251a500c011024a00741f185050b824c2cac2820509321d3c03c807d1282280426e87ad06292806283801f0022005c280801d09b20bfc1b3837528da1ef43bd895d0dba25647c4894312ae1b043fc935292a31144a1448f592ee1d3c092807b12a22804507945f2876118c26788f50365283e03d8a01028e083410185b50c26187c8dc946d141e05448a991e4941f454c8bf4977828e0494282807b0022007406b85c30e92517c4bb8a019402052c0a89132940344840ae919692ef051c28285c30b7e007400880d700f6080c309861f018e46e4a36897702a251dc8f24977a8ee45fa4a8c07b00fa45240a891b49207280450785a713fd0d1e3f683a1099e51b4a3b894912b20e544099459128e254406383469097141c3c8c7050da71ebc35a448785920b348d3839d23950d1e091893c824b0d1c06480d100f601e4243812520121e440e491970da647740b2893a8f2301ec0928487068e0324068801f0022005c00e966f03ee5e7c42591dc824b121c1a380c901a201e400f8011002e00743c8979f024a407cb3781f720de212e4a685a31f110496bcf8791090e0d1c06480d101f6140403e815702b2240c086966f03ee3eec883931b257e14840128047073a13dc941805904220b2442c8941109611640928946920701ec0e486d324791e46243807b01d207440e383470192128c25380d103921b4c3c8814b12751e4628380790a0201f481f8fe120de053c4be831d064e413483a87010db91b4e282860f0b7d121e1a380c901a2141403c807d1206121c369903f1fc206a44bb814d029e416c837839d0b8640c43dc847120e60b2c4cb46d3890e1b4c4819425068e03241f393f3029623f44bb923f0c1e1854883910d0f22) (q (ReplayFast.packedGroup 6 0x1e721c2c73b070912d67ff94ce89231d3c06895e889131414280877103ea17b2243c48f11a91216283850100fa268c19d44838a1e4b62237c5b908ed1166450885087d31d24a0543e1905a0fbca3543d98192066a1cfc2c924250e66165902487230b448fc434783223bca191c28504a5096e39e8768840f01ec03c90b11fca054484e41278d821ffc3bc8490824b12943f44105893a1b72072c01f0022509c9e3825481c713eca7240e18c82095a063c50d268d01b6285906e80974ebc15040498092107c03c807b00da40247f0807d024e40fa024c049028e038c036807920b611bc24284650722273c4df848300964b7c492404b824a038c024807900da416c237896308ca26fc03d90091fc207440d481e3132e271c0e4945304b6012a024c0491275012e30a90768093038c03c807b00da40240928011003a0124063804b08ce517c82d80d7029a056c80f8a0120dd012e063804900f201ec03690090a0a012c0a9814d02b63fcc80f93e320dd012ea3c80e300f201ec0369009024a416c2388963138e26fc4de83d903c2012c091848320ee12dc4cb87b111ae234c83788811d8605542d181051386038407289c5281a14ac4e8855b0b8e39da063c04901c601b40928079040e0c8c82d80c708e2407c4b181df137d0c8e024807900f601b48048125002200740a9815b1fe6121c83740c7a8f2038c03c807b00da402482d8471137a048c4cb80c704b6188483b425b8fda509c8464207809201e403d806d20120494008801d08ce517c82d80d702b616d4837404980f201ec03690091fc201f481f820700921fb4a13825b029a056c1fd901f20de412483881b722a625440fc899c84b701243f69427040e038c03c807b00da40247f0905b04b6407c0d4832313fa514c878432388c6250212dc07900da416c10380e300f6402412d895108c607e4760425b80921fb4a1391528093012410380e300f201ec036900920ee0d1c41a832320b60e640e88a0e8093081c03c807b00da4024092825b20ee0c8c82d83470732187c8378155127201e4036825b20ee186483881d1129201e40368fe100f640240db905b20ee038c7048e0d07b217cc4ad8941141e1164410894712ba120c24488d71102012408280e50ba10e6603c807b00da40247f08125203e053c0d4906f220e53d44cf81df12c10d1e03c806d00f6402483b832320b6038c09289511072118c26989cf12c627344de901f07c21cc43bb814f0ece1e744728916864705340ad901f0c3e41ba12dc0e300f201ec036900900fa40fc3f6942713f2254412d846320b60fec4f689ef100627c212dc9cf28a22732103c0e300f201ec03690090a0a1704837815502b6053c4818ff320b6407c3a78399073a081c12d9077284e0c8c466425b80f201b403d90090a0a1704837815b20b6053c80f89030e9e05547f98399073a081c2698ef0840f01b403c903101c63f8403e903f024a096c1a3907709a6081c0d3839f20ea0ec6ae49500873f01e403e86f70dfe0c4c1f4899513750d1e82b83230975096e03c806d1fc201f481f831d064e413483a84cf0dfe183483b40e380f201ec03690090a0a0d1c7f983b101c6051c0aa825b0b8241ba071c9371276119403c806d00fa40fc4259073058a413416590310762038c49b8397073e14a43849076876324dc239893b126e11cc1a3945f00da01e47f9807b201204940a4901f041a096e03c806d068e3fcc03d84b52011038e0368079126e0d1c7f9807b2012096c83b94270762517c23988cd01c612d60a48155203e187483743b184b6509c036807920ee01f481f884b20e60b148268937068e3fcc03d900913f21194267897f0292407a12dc06d00f20d1c7f9807b2012141446c825b028e05240aa901f2b1e41ba12dc8d9126e01e4036807d207e212c83982c5209a13443f6841f00f640241a38ff301363f847048e0d024a25fc22d825b12e227dc4f683d909060a6c25a88d711a601247618d8520e239dc50b87d92eb641d212dc93700f201b4425907311b225fc22d807d207e0b1482684d10fda107c03d9009068e3fcc04d8fe11c123834092869713f625d44f883d909060a6c25a89e511ae234c7618d8520e239dc50e87d9094a281c1a0825b076125fe4c686971321236649b807900da01f481f884b20e60b1482684d10fda107c03d9009068e3fcc04d8fe1024a51e423987b120de05544bf898112be120c14d83d9096a234c46c8ec311f2361473b8993103a26240f1860a909724dc15e850710961ad43d789b6909724dc036807900fa40fc425904d057e40c41cb839f24aa01e403e806d207e3f84425904d063a24dc1a38ff300f640249dd945f08e61ebc3dc907720de05544c0898f12fa1feca1f8992a77701b403c807d207e212c82682bf20620af428393ba931719944c5484b926e0af44258707136f509c036807920ee24dc1a38ff3057a01ec80485070d6a517c23987b901c60554837493780f201b47f0807d207e01ec804812720b50d1e03c806d00fa40fca0a904d27e641cc383807900da01f481f93f320e650548268347057a141c35a89b720b6212c2398467126e41da4dbc507057a01e4036807d207e4fcc83986b528f21d24359807b20120b1c1fd903113da09141f489b70cee27ba9f9c2cf05964fcaa0ac2bf05824fce818839d20b5) (ReplayFast.packedGroup 6 0x2004594582587160e3415d5823aa925a049df87110fd5608626c870906fd574617d95d09357133c4d5581f8036005403755e98e9a57a2babc2852ead607613e832906f1606e59581ff15f56066377869aa447011c91158178eb21b62047c513011d6056010801501b9604e17382b8b023185c469580f8c3a59f40c594eaaff7133cbfd580d8eae1d64422580b841a03a410458098e126002c03c74118ed5c4617d9710b00b04340075803ac8a0512c00c6210a4d5ffe0d38208affb05e410657fb85f60e0a3edc3310fb61b621bdc2e706f55fe630d96b0afef16440c285c0aeb70e74bad579f82fe5e7aaedc60f2bb5012e1fd804aafeb184c85b57f3832e1712bf8c4072bc15fbe0ab814b245d5d2e0bc974aafdb062c2e257eb896607b2bf4c5ff096607aabf3c38901b548b6379922cafcb09b432856cf8b2205122aac14b0aa91f3e3e796cf0c115f8e0c885c4afc31a3c15a57df87c60f3aa00c2e328015f7616a82c324b95cf601d973cafb704040aa80b2ad0b0fecb42439b87360362becc55d0be15cf6183973cafaf1d743ac85eaafab0fec69a57d3842a0aeabe8c81f06795ebe24883a90e921712b3bc7b1108d50d60a680fd072650d2a2dc14d2cee516cbd757cf83265daaa30c1ab28c21e1abb4c0ff2ed122d644b88b4af9b2bdc5a197cb89361fa2be4c5092f8f1e2420d57c5a82a1cb2be1c14d2cef0fecb3b57c180720bd4bb257bf842e18c2bdec3fb02590d7e256835eac63162cb1849af80760bc44d757bb832a170a1afc31f05820d7aaefc17b2bbd04c6010809902615ee622d85c0af6f1f643088844af6b028c01157b387120e3412a57b183320c42a55c17d0285042616d94aa81f30854bd8409d8212027407c57b185de3f82bd7c1ab12115eb60cb85beaf570bc49d849758042093a484c14d287904c609883f91d7d233e4678908928303f43c3888d11122284441894087bb52840bd85912c9a0f744ba54f9a9f21a6abd4c0e901464fdabb1c2152ec55e9e0518144af4b060cbcfc5910b855da60af81ecaec7101c17782b2ae4b03f4442c7870292026c44256bd858205341fd968529a659daa7cd76906c5241617a840703025af4bb18084920324044829375113a53e4b9257698bba22c2badc09f02fa5aeaba8c1832e9716440a055c98b2e5722ba3c49909b55cee0bd8696ae5b058c0f455e18b225782a0fc605096207a248fc91f283e05740b59198a83f247ca0f912291bf093446f556d802655b2b90c389071a095aa66c2830736094288ec16302ba44727ffc07f1ffe5332b8dc1a52b920682b88c39d03125b7e267847eadb7140c35a51358d725c6c35b512fa26a05bc0b5912ea26b48ac0b49134ad8f055c0b48f36ad735ae493a82cd24bd5ae616f82c925615a4e18187b90d715a4634282ed0d6559fe18197a2acf71ac428185bcaba30a0cae85677835604b2b3ac38f0716050ab38c2152a6d59162cd9562aa6f0ae4a9b82b4a893095ca2486b6a2a71a148a9561d8a061adaae9c7630b1157461cb8250ab93027c0a255c589fe1adaadcc74d281556c63ae80f5079d56761be837f2b330fac14850498f720644824554b8f9233caa93c6e90f922d0aa7bc0e90231533e01796daa903053cae8447d829e574a21bd11b08f90ec619383b0825f0b040974425886e10923a9c4730ea551e60a7974a81cb4edc07254778c325d42a39c0252e4151960139690a0bf107c82f529b85ba4a6a63fd6c718fd1d5607d8754a8c70efcb5c545d8e1222faa2cc3e32ced501639996709b070b14a02462f8dfa360a158c62f0561287617b8a1c8f3b12643ce54538a225c42a28c61f2dbd512622e9674a87f123cb3d543382aa539a462c46511895096342972ca82b1a34ad8527387ce49caa09c0ed291522ee3ae88baa81b13fc35a53f3968e2bf44038b4881bf037c12853bb81d207329c1c511273d4c162888617273d4b7e2c881790b8148b6259835ea327125c19f42b18f120ac43485153880e5a4c09e5107899e0822878c03313de04340b98e0929265d1a846d4130dad0c8e01a8322a0eb01f4b0e50578b163f9630985be9fc300fcb9d4fdd8e061ad2778c17f1fb93b0e27d88da9d83163cafc4e778b2206142e14e0d82ee10140dd813c9c13382403794f700e13826027804d26ee4f3c007440385d2100c19582b2943b1a1420182b6942f0c349d84a0f89fa16ac2904a07800e224c42d80b29403183c29249fb8e0e148a4f7c0332609274601a9382938b0fd4a3649b781fe079a4cfc07104e608b24cec3211b09265e17c8084932b22744534993817a008a2d6c5ad0a11260602395b692ff23743964975ac9a065401c809f0b22591ca50814301ae170c3a4849f11e20f9c178940a8f0f05243c3497186161ada4b1c1492b7125762c18a3692a30a3c54a494180ae002411649378a7e16aca2a49358e024df2492c63309d9245e2cb964492071df43df413b8276549a472c275008e00a446cc8d500b5235e01c808491ab215c9bc95a291a7144429248cd82ba57ba440c52b0ab1214638084fb26f9212e1089396906b06bcae247cd8a225da23cec1f52df11cee22f82a5093a23c21ffc48f0ef20ffc36fc9350f991b6636f84ff0db11a5e04f813c8c1b1884292447d8fd21f9c24d847c8ba30cb4b3f4529a32606dc91644b78eee))))) (q (q (q (ReplayFast.packedGroup 6 0x9a4316864e97cf065c04f98432bc119363b492250e260edc326442b82b23982212c42b084a2fcc5f3842317d12fce21a842917e56486c9099231a9e1ffc6d059238ffa20546ae59219022203c3fb8d52b23f00fc1ce8256b23b41747f781552009646e3f78afab233609c596552d87920edc08d413381de04cc061952cb22f1d8c82d45df8bbe175c28459158c82010c129591382ae0b640415911808e06a4a40800324455fae30297eab21f14cc07880a8b21b1d04a36590b952a2a1c1a78a80b2130e341c582e7056505ce0198389071e04340b9400d84220fec017809b001a50ca46cc27511b1640e1df83b30526640ac83c7e50bd9236602388d8b20b1ee4bf14dcb84f209dc6e55903871a0e2401d830b049d64060c69728b1ff0c9c74d58b982f262e2c7ec67f2ccd63ee18d831d06423c12c7cc1752b4163c61df83b301c263c417f8292b1ef197433b8a92b1eb0d041bc58f3857e37dac76c2bd2d3263b2c78c38d0712190412a405580120152c12c685304963be9c5831f1147228c1ae58edb1da3a241648e9ab1db0b541618e86b1d72c0c35e8b0ab1d303f45114f05871a0e2c7518ebf1e0937ae6f181a91bd5639e70b82c31d456396c6281c69d4b3a9418f83211c51638e0338063004563861de8336ac6b58d41ac4ea59c8a0c7475258df808e568ac6ecdf331b7010c18480e0b1b30bdcb4cc38d07165a62c68c2d3057e3a725fec3bf077a0e341c582b305721a2c19f41db8d0a63420e9d8d903b6074c5fe58d99716075c5a858d787160e24c6acad115ba10b457d58d1871a0e2cc684d198872109c68c58d3807a0c2c07058d185f20ae2a98c5472a61633e44e8228b19b01e401e899ab1970c6c15956cf87160e3cb6742fd85fa39eac64c211045f00bc11758a38602067ac40d5f528ca13dcc515675806e13ba6f5c1a707160e3c6f18deb035e05142cb8e12ac5b0ef41e0838b071e04f4b169674accb19fcb3240e1871a0e240704e7b850a620272cc14702d6054473d98b91cb13b8e2a38ee2b18f060cc5c5531832a54c24b3c42112ce2432c62c1853171630e1d983c1023963060c993d4b17f047406a58bd861a0212c5dc09b290162e62c89674b16f035c1f380dcb16b561c3d986b8b16722440f354ab813e102ca5558b18f061cb2c57c0f50ab533561748cd4b15b0a54ba984e504a562ae04f81a0b153065c3dc892d0a8e5224ab398a789fa170ac52c4f712595d9601c9764909b084442658a38a725a6abd7c3e72f5d628638298a0acef1344b3b4ec18b1a3b02c50c7ad0d71233e0af839305c21e54467589f83565582bc0c5bb0d61213604d83fb109a229cbc0589d858e5d7ac4dca9f2ece2892c4cc09f295560a618081810115233ec1488cf0d3533562c8818519a9625e3a483acb12b0b3c82c5893910e5472c48d5891ed9623ea84803300de032cb4d588d8c4e1a443888644aeb31d8cbac588b915621a404149119222545ac44c66d045155f627f957cb10f1c8c3de5885805e057c1c980b081db03b42af588382a60fec10882c72e8a539a117c393045d5d961809764b0570b3cc154129a9a604a26f6cded1bd60f3a6fbcdf71bea0f3ac40c035307561fe81e82c720b121f643e889eb0fb5d9c007587b82a24732c3cc0e92b0961de16692589e0f3c1478383cea8831c54a205211a422055c0b79122a24f052c0ae9126b0eb3a8c1648e949cff39fc74083ceb0e705740b2816322c961c6a0b8478b0df051409f8177082d5fde3dc97f6b0db143c994586b8f625fdabc4c7a92f115ea60c297a8a23f61ac0ae814b223d61ae8ca8151226161a617482b4a8371c64a0d58678d4616f2c32c3ed0231618e0c4839d08ed5b1e2a080a101ad3d3e7a7816502963d6a640cc7f1af635dc3328c80a6435b1c7aa81511e7d473e8e7815702de47a28e7d1cf02b24c82bf7d7ef239e058c8ce5861808e569ab84d62d0285574e384981098131804ae94c078a3a0e0a5e1cbc3180e19946045167ae1244e40b19166b0bf0c6c1bf585d850609f41e7576186565d82917d22f02c605bc924522fa45e0594990531da63a0b34961585b8d16599ac2cc7631661615e0d39222b0a311540a2574d87920edc08c4f8bad0e09ac1e740558452001c02a80b09eeb3e2c16682df1ee9519e1db985099ab101cba647b78b2206442038cd502861ea43db8021014e519c15c5663acc654dac2ac1a92f79614e2be857719d161461da8340aebf0844baf584f86061ae43da95869fcb162c0c58fe4b09b0624267820ca707183c9c1584b9c6a38dc396570d86065c32c24c5030b85611e10c82baad231c1cb4854c38c1e530ac22c09f02e705cc06a4f8b9ef20b247c55639843a03a4b1c584388ba0372c20d2cb05924a3a50ec32b14390e7e1cf92049edb1ee435b4f4f9e9e3db2b53c1b72d4d44d63dc9134822300cc0388111001d60fe24d86dcb06f050c09f849f0399424e0ae816321250cbe1979836afcf0e3cbf3583d879a0eec08c583b87120e341275839865612fc1bc53ad8d164eb2c1bc331079d60d630d97f6b06705740b18f3ead1b0614b46582d85d260b2c18c2792c7551aea35946d0e82170ab2ccef12bc25964bcf57df87125f7ac17c1032445528e19694a2b05b5a3c2819730b0570fec151800b025160a63ca84b1089d609e3e394b70ff6) (ReplayFast.packedGroup 6 0x4c421eac721150a1df428986530cc22b921e8c25d09524f44bb280392c061f0438487ed2bf65dfc9fa891b068602ac03c83d50702121c1ed83d10cee2a121edc0ab27ea121c1ed86771505121e3e087ed15ce0f4456b83db8e920fa43e183b7076a4e6c3be43d187b60f421eac25d07b64f44bb280392c061f0438487ed2bf65dfc9fa891b068602ac50883d515ce0f4456b43d592365d94508825d07b64f4401c96030f821fb4afd977f27ea0d0c055866927de2b8c56983d18e6a259a12ed3d12eca00e4b0187c10e124ec448d825d06e22bdc1e88af90cd24fbc57943d195ee1f0441585250a264fbc14a8af30caa2bd212ed3d12eca00e4b0187c10e12246c243825d07a20f7c1ea83e915b220b456844878f822a1c54a882d152e19a49f78a9084bb4f44bb280392c061f04384825d15ee0e04243867715f1121e57b87c1103220ac29293e90a261c84329866115e909769e897650072580c3e087090fda57ecbbf93f52762061c40f8367106620b446985250a26072412e8b3f14f22d1c5648b290d82173488991f10352493a12ec25d0cee2b1a12ec25d070f19dc573425d84ba234cbbf818703920e1c2458677164e29dc5a184871266511c641940514764f5c58941e38c9a2d1458481e31682489454c86690cba2ccc59d94fb8c4a0992912cb0903c62d0432686771689078e3268b452efe00e4afd976500f214640f18e6115d52c263268b451612667433a8b408c9b246c01c96030c9a2a6463c93f12e0919369128b330cda196c5a08b3b0e121c0432652258e7e53eccb88b3b0e1219845a04a038e1248920f1c03927620dd457d8709010e5dfcafd9765030e667428e8b2b10264c64501842103c62b6c0648a3eb33b00e49d88373153219ec584599b8c2a234a46bc19311ad66666458417013e166caee428b87860ed41455647836e32f2aecd61b2bb158960bd85972c8e577c0e28be9011a5892bcdc5430a96561ab65d61b2ca917762ee869aab03586c35285088d3f1a7c28455478dba1b5c136864e8d47162ca4485470a225eb4aed85090e8a1df435187bca813151ca4481950c7a18dca6a9940a3430104afc84f0a05713ec9bf4db7ab024dccb774db1859654026c7c1af136d346e30785110a3d02ce04d81530165345607f896299cb1a14b384ce38a5e14b40a148d7861a235a3cdc7770f3630f6b6592e694230f941f44a098ca20f24a454a03a42a0fec8d049cb894a551a4dcc9b9262a1e4c98d49b98f2a1e5c9a249b59b1e36c42e48d969367110c2188d149363187428f478d89fa13fc3c649a79362284450185cf134d26c6bcd8a090b9626c21a9d40920550d264d98353136a0d244dc435386a60d144f049b3939626cc1a689ba987330e46718c3b0b9e33b261ccce51872172461e4ce58b9617346724423884610f421a8d1a9b6763c46d98db71ab1665e1db83c9023955d631b9574b2a3142c98a594f84f609dc7bc529b82ca05748b2505fa0be4a6ac78c7c732a1610e3fd994eb073010cc78581d8a26610ac09c2e930715c96173981ca8030b74a005153804e5c923aac2f722a515963aa8564af170afcbc55609813e582272cc15d1cb1038602180e094031444500570d8e0a5c32af1c21530250276026809c81e303c4af155dd80f657729f6d80d27d921e60138878ae5f0c24b97560b804e582ab06c5032c1966563c18508b327214c42f406190de09ec0305517863a545acc8c0fd329556163a5854c83ef164402085471de24f8c0fb940ea5cb003ca8c9585047e0352957c61526254a6e94d92af05864b92cc7c0012b45663618893c8b31700a413a805ab313061cad097491d861d2c27d803700e201bc12081fd32fe1534cc3c7270c89661618586b2b3070b5c11658ef8dd663bacc0c6eb158d12f628984bcb2ff149c35593cab2fb1804595597b8dae423465559798c425ac2cbbc4b3263165d627f86b0b2e71c9c389854cb2e34edc3b594feb2df0854b31596d804a60bac49d89310d952b6a568870b2d716dcb4d5969807a5842cb3cec309f65d4c58159658c36149acb1c6a92bd5658628991faafbb081410483ed0235546600995189a970b74bee4d459a963512a9cc2ef2a71352eca899531aba15b46a54d45b2a2654c6a24aad955e2acc34a8aacb2bf004c00c8070b2bb128cb73595b80360054038595985aa0b749475957892e128c10559558676127415c59539b6e36cc6dccdb71b716546ca98db31b6e6542ca9c7f70ffe1fc46ad4db9901636e26dbc8110ff636daca8c7f70fde355a6dbc8071b6d653e3f787f91aa15ddebbb8092b29b0c74b1a95a2936f17f44db560182c258021eec54707b9652e0d79222b29317fc3e48a732a422cb2ca3c59102fe16faa55c59b295539de256809497cf2f9c73b59458306650e182808aab1f1eb4ac75941ae0a022c35785c2b27f00dc46d84ef0e96189c322593d8a221422c9dc30d197d64e6b218508af5b183cbd659378e5a150c29b593589f61f32c99c5471fc964c63558522b25f13ecb8c592d8d0a1a3432257198a225c62b6ec5930b2a140c28a87d90dee5b7435986d70f56587ac95c18f010d521ea439666b2530c343d796dcb24f00c450b59258c2a5ac2c91c60f0b161ee40cb85c0b0871be429257c9861a4f22730c41b0f165f225f9c02501052fa60c0976a8c5b)) (q (ReplayFast.packedGroup 6 0x1f14a1482e7065224c4bf08bb32cf120d61f38495066a136cb7c87c5285203ecbef941b0e1e59e420b83a90f3e3bc4a5c82e709fa140c2cb93fb103654bc1b780450b4214942f988332db61bdc41a8df11c22380c6f28e19035e1e645db4835932639f441a8e3e9327264c41a8e8111e239d24c9ce431c6223c6172879917bd1bde70a850d1df116862d08df11c22059c70145a18b423b2c0b18e7c8b4305940b78e74866b0f9c24a87c5040207d40fd8bd90b42302c4c983350dee2ec447897df28363854046841691e34c4c248820103ea44440fd849528522eccb3c8c8b0f02023483c88f121d6399a478cc1510361e6413593fd21011bde2d08491040207d45ec9111074603340fd83e7092a1f144c9833517725f7ca0d9679082e52e4a7984fd0a06384470a8e031c1e17d437b88f127fa42b470c46f79c06125420b82a51872111c64e94a51bfe0cfc16d96c30dee386264ec4d9065a38843df8e1d0f92368a5dcc5a1092208040fa8bd9222207ec1f384950f8a50a45d9967919161e045dc808d05e6419464e900f215a401264ec15b20b12ece1e583a3071252e427e878b0b322ecc40d99990e5a092c13794148b4308040fa8bd90b42302e48b8c0b2a0659e22d0cbd9092208040fa91110b42303e286932e9817245cbc34bb9afc209ac40d4bb389fa140c40d999904d64fea2d0c5a1092208040fa8bd9222207ec1f384950f8a171c4c98335176205bc0ab8bb32fbe506c7358417297213f45dc8c3905e6143c77d4bb982de0b641728eb7273e3bea5d9cbb107461254a14881b04d623c45d98c39088e2cac53d85cd16912ece1d1838904960f2c24a826f17661e2ca5c8c8b05e6143c8e74bb3892a59e420b94b9282a558a19ac49528521d643f3936d2baa209c19a97df054a0aac64e881a93272f640fd81f513252ec65d88bb31816173c60b4bb38b9a172c6074bb197662ec42e48bb88b4308040fa8bd909224444988820103ea2f6488993131d8a17d42d051138a22245cb3c936d0f1617b22d0cec5092208040fa8bd922220e8c0fd83e7092a1f14a148ec72fbe206c13588f11cce16842d28a509d8b0f9c248820103ea2f6488883a303f612543e28ec5222609ac52a8b0f0b4e399c478c8f10f024ff43e14ec5892a3b14bef5113817a03347c451119de25fb43c09678a21f399c52a90eb8b422942856c7991ccf297c58b85a31655327600c826f027e13f42cb86db2a892f661f383a90e221c3c38a849107122f4a569cbdb17be16845ec49938ab61c8c29894b92cf124c61f383a9022a1d3419147c5842608543e24335892a0f8c1c487592baa5514bef8219066a1a2c15a48df91be56e240dc0cd1325123e1318ad287ff1ddc247881b07fe24c416296049907009c29d97da88b3084422c963a9887003ca8c94d925c931060a48c3f83524f4cc594b3ba6ea22444db46d58a0617c436886d5094a18543f24b098a061c8c3c197d895eb1a242844af3ac86619cb824ae58b1601e40ca94890a8e65042df97bb0c221df4a6e4a07835e571c50389b695c7143c98a4ad980fa1a141799425042a1acc35a863f0c72598c3c0872d0b32142239ec769276e1cf43584ad5835e5852569c25f00452b463148022958707b444988e90b5128463c187e292cf098419f468d80860854a7882e72fc21a34a7e8bd30e5a1d3c12b4933a47e465c73390a8921b0fbca3546538d0a0ada118c02900ad08ae118800504550f4e3c5953687a30f44932827b1efd0f4613b82791f3d049e0c380392c065d94afd93d127625dfc04382bd028e049c32983d107a61e543cc890d12664ad49d882bd12ce284438493349423666c99a496791a64cba499c91b24f12436329812707a61e649e8977f23a90f4e01c96032efe476401c96032bf64f44bbf8087028e049c32981872eca4ec415e83d112664ae415e890d0352443c3cb911107a6445a486c96704220fec486496792364a3c949879707a64a5a499c6530072580cafd93d12efe021c0a38127030e5d949d882bd07a2246c95c927d11a75f0c44688ab2ebd22e68f781af21590f4648d88b9240a467490983d124921e5c92987093336493410888d3121b5d1409648d3836e430245cc91b0f3252bc907920323321c24ccd821107f6491c15188a9111604b40db90be8e6b4f5cb4d465380725d949e893112c066542326c54b2e09122e38893ea843f18a410f44879a4610846a843db8e4e1c842ce43d5805260c21e9c70933350f4698a94b323390e163308c9e84bb0c9c6218c3f0d7a31020f1c1e304ba327432b8ca084bb19c43328da483c719dc32e86691935049ebbf803927624f44afd97652c06246c1a18187015601e40f187c127ea1fb4384825d07a20e143e1877b024e2cfc5a1877d105614445938ae7039229dc2e684b92626108456b412786861f043f683850f860f541b28126870b1d1439e83db15d22cc41e98384824f1c843bd84870f821fb49f78265091619545728ac5024e2cf2245cae315862cd4093c90d21d6049a243ca110efa144c14a93ef15aa195456943d589521f04384834307020f541ed87c30e42121c41584b90a4a2a0c28986530cc22b52243cad90efa0fa41db83b527350f6e39e874915b10f563e087ed07a60f543e187450e7a2ba45988385921a108445c838487ab0f5421093150a16) (q (ReplayFast.packedGroup 6 0x124421594208eff41c40ab91de8b97172c2e68b2288570f9c0a384910b8a0fa41c4877f0b1a2f4a11fcbb71ae6020409d849107ce136cbef820103ea07ec387940b0752033434b823f042a5eac15d8bdf2c9e10aa11fc3e70102136cbef870f0752043409d81f503f61a5c10087570eba13746b98491177e08fc7638bf527a217143d68e03062a417cb684bf5821a4f64215423f8e1e0ea4a0597d70eae1d745fa8e691cda370c72e8e5f058230e411f96e897eb5f5c0ab815b17ea2fec3ae93d10b8a1eb470c8dff062a0b6c61c4bf59c2a4f4477c4bbfafae1d5c3ae8bbe976f020409d849107ce125c26d97df040207d40fd870f075203345db801b17ea0cda5dfcbb1139e3bac7368ea107f62efa5fdd3d508552fd624b97df0e1e0ea434b940b1ae65eac5ef842b0b8a593cb31961729112f7ebeb87570eba2ec4b798eea976f0f9c04084972fbe1c3c1d4940b176e0cda5edc49704d65f7a5d9c3e7017a2eca4c4c98f131201225e7c43117b52f363fc8c2c9797304c60a87ef182d2f1603e958c87470e8c40187ef184d2efe5fa8bf90aea2fda4c4c9850aea26225dbc07d042a206a29ec53d02812c2646f94fe936b084c129442b936a2b8c2158eca95c705bc0ab8e6a936b0f2c1e38e111bda056c7014993afde2f3a48acbbf122a48440b5987a922b2efcc8e48fb80f601e45df9165239a054482e48f1906e509a06fc1f501bd1e7e9e781108f3b2cb458d85cf14e51bde17397148747309461487f7185902064338080865f2fec6408c7f0cc619ec650429b85360cbc5e4865d17950cbe33b8c1c85372f346118661183d037e24c8c9e81030e8c248954d0922264c6b8874d0f3e35dc6bc80df12d6020437b879d074654bc1f383a902760cbc1ba9715122a23ec6b987c111e21d8c4c89319053626d4bef86650eba32124b5c5c5286e163c2df48f18d2e1f044b5931926a24d2483b91e502b623c24b5c69712d626e46548665184233bc2178d38939f17ac5d8931292d74c544dc99172556472c98d82d102b22f7a47dc79d0d2e54bc1ba971527f2005c64e87c10e02146431d88fb0ec626e48318ae312d60b9498e496b97be05bc4b548fb8f824c6447d93a726a123ee47d8509132226d43328c850a6215724dac9b50aea337c2238d88936b365c2198d3293232f0c2ba8c110cca2f1247dc6910e461e0c58496f7176e199447d8bc30aea304247dd4bf1872111c4da46f78e9a1e7c1f383a906ea04ec248875b0dee1314bef83350a0a01242df8763263244dc47d89cf13e210bc4c846f78c4a5be41e1864e81bf0e8c6b8823d0e9a264c48a83e701be35c43a6879f1aee12444c988310b8a209c26c84c71af20e8ca9783e7075202f4197891502760474032838527f212d40e397df0eba5f5c5d886f697832f04331867b179135e61d18d711807093424884ee97832f043328c029aef0e8c6b883e7049a264c2488d7709de019464d4d7784020f9c1d1811d0a3a27426b8c4911ae235d606684f49ae71d6424d97de9ae30f9c08d83e707521c3c4c9837507460c8c10997df098a04624c9c32f074624541be899304965b84040432f810224541b78ca3065e19dc69bc665166d0cbec7b8a9481032454040836f19460cbc0f14ca3892e1d6c13697de865f02041b7891507ce0e241978a97167e302e3308b38865f1d6c19793b897f7320463f8dad0cce3292040c13b15d22fec60580811561327e1c281c685371264262869709690206040829b159130166028bcd0cce307a040cbfb0102297264ec5c529d620c43be94369937080408e408182760e8c5fd8c0b2e2a54bc21780812075302e48a8993074608e412582ff06ea254c60d8c7d03c636a46058335103631c603280509817264c09d8d3707ce517c6d58433262a1bbc98c84d902312fee4c9879f0e9a2cc25ecc0c9022924561d18491048a10ea335c9150cd635e43348d76979f403c0a69024977f2efc5e78fe702b63fd25e7c15328d12efe0b49210976f2edc5dccbbf179e10c45dd4bb78bd652fc61c8447085e31c2339c6732cd92ece1d487150151264e31983a3092210ea339c9930cb219cc3378ca29327264c3318667193d264e64d867b1b4d19d64c98bb31b4a19d46d34bb38cc6197c6d449939aea35c432e8d728cd719ac3378dac92d747744b592be926305945694835983e196c5e647c597ee2fe43fc8bfa870b5c2409e433584d20cd20f1c1e326ce36a41c28da687475d9c1f383a282770f9c09d9767074756e424894fe866b09bc40d413b892a0f9c1c4833509b6264c41a813b082e1c641d187c491ff169c2d28b0e8f8b50a41f384950276105c38883a90f8a206a06fc3750dfe5d4c06f413b87ce125419a84db0f8a0b9c09d941b06525f8209dc3e7092a0cd426d8993106a073424a83352df223fc09d883b07ce12443e284db13260b9c498843b048a50a4308811d2a5e16845d9806510352ece3ab875b18fe2f2c60e8c2291ff0f9c24a833509b61f141738931132620d4a14838910360e8ea7088fe82771244aa68491092a0cd41f384db132620d409d8bb30eb21d5c3e282e712620e8cb7c87c3107a0dbca7881cd09fe3aca5d9d4eb1d6607324c9c3e70f3e0324388874d022a5d5c20b4835906a0f9c24a87c52852264c20b8c8b0e222ecc1d44993906a0f9c24a833509b6) (ReplayFast.packedGroup 6 0xf0c2328067010223c41218d750231090e89a83c32b8a1ae40fa84d30d6e141c28186810d0659cc2f6864b070e20d447f932e847f18042fa9084846b49cc27a413bab8a58742f6406787ce04ec03380cd023504ee1f3813b24e6034413f811a827704ec03584f28277018c23384630d720ddcaa6828e8103080441d84e280c702041f380630786136c100813b046a37f4bb38243092213d211ac49104be098c06680bd10ce008c02481719f1225642ba894c82770f9c04080630786136c0fd81f50402137409d8491046a05c43a483e928be207c06680bd0d2e08fc96e83df070e47040ad815725fe4f4482843dfa5ba1a5c9ea8fe50992168c1ef423f8786136c0fa81fb04261374418882d103e080411f8387080217ac2ae8fe50e4655343e1440188021a5c0769313085e4f54989877f16465b44b2787ad05760c521c3c5c701da172211fc3c3079609ac242968682e308d41f3808100c60f0c26d81fb03ea080426e813b092217140b887430972208c41b83a90d2e08fc1c3843311fe10aa219c213078609ac242881a8857100421991cd02462994530834d14ed10065428ae7069a2ae21c3c3e70102018c1e184db042607ec10084910b8a0f2c09d92dd036610cc40d8bdb04de1b6447f8aed15ce2ae43609302847f0f9c04080630786136c09d81f503f6080424885c5046a2bac11f8e67070d08fe1f3808100c60f0c0b88743075212e410984dd106e08fc54c438787be048c53d423f817a033403183cb12b62d04011834d17b62b2a0b8c13b047e05c4575813b15d208d409d838715090ebe3ba85cd09261f3a1c3c3e70102018c1e184db040204ec570813b01020f9c03183c309ba136c0e881f50b4e29a43f6857517ee247447c86090b9a0f9c04080630786137409d8aed104e0e1a0b8c23f07ce020403183c309b6080411a84dd0fda07d429e85a70e6e10cc3bb842b1252248c49594471186223c0b883a90e9a10042d283af186a19c462445a581020f9c03183c309b607d453c4401891a10021d7cbf7280a0ebc973812314c105c60e880ab02e2048c5308a7317ee29e229ec3e70102018c1e184db04022cac1f3808100c60f0c26d81f514f608d454c813b01020f9c03183c309b607d40fd82010922171429e8697169114f61f383a90e9a2ccc3388b4487bf46fc34b813d2d461e7211fc491162e0f9c04080630786136c0fd820109221714587823507ce020403183c309ba1fb426d81fb03ea04ec24885a5047e311c698848d024610cc3bb92e7239a231c34b892b07521cbc215423f846a16941f3808100c60f0c26e87ed09b607d410083cb027612441c48731047e0f7c33886650c1610cc21592dd125209dc13d944724e23eac3b394e1006a04341d488fb0e2a1d3429e8b988c1712441f389e91a5a34bc3a68335075110ae21984b6847f30cc636848d024610cc3bb8c3d096d08d6433823507ce020403183c309b607ec5db423587ce020403183c309ba1fb426d81fb03ea08040e8813b09221d34adc823d2c2e0ea44338989046a209c4188bf9103609bc5df8519085608fc5dc442b939e4c4c1ecc55d0b2617b211fcbc317ba2f044c88bf711ee182a11ac867066a0a6a031c867047e19d41ec8bb3085602044bc83e7051a4f74033806300d6091411a898b178e19bc4c78022978f254c011498b9306008a4bcc23f0cea0f642158979176d20d64c588351835262e4c58bc70cae2f224c5c6650ce230624bcc23f0cea0f645d9842b17f650444bc8c7107ce237a4bcc98f131625e25fdc3e7180656e25fcc5c701da2ec25fac34514892f765fc8c2908622f721ecc1fb07b119d633a8bf497ef0f7ca024bcf8aea29723f9c8050fe630aa5e0cbf7179e30525dfcbc118092ede52b8a5d0ce229124c9d31520a60b04821423f847e19d61f380c926d108fe09d823f0932050409e86970922029c2cd83c707122f4cbb3442b847e126409d83e7028e10ac10089930d2e0462335c66b0ce9264e1f38491027602046b98bb708560804270883b10662fec0a384b53092629c36e8c1d13262efc15b97d306313076aac96170d692efe3498315183910ae0a3823f09322edc6b98081027612441f3842b09c22efc34b8bfb096a1714b2794eb0f5a0fa441897d30dba0c544c98c1d983a307c610814d02ae405a610d00102c6463a60fc2cf1842309460f900302c64642612d01102c6467a610c2cf029a055c80c8c1f204d307696e8c17183a307c8e892310296418260fc6e7063e32d260ed03b2362052c9044c1785ba0b1481d4c118a0a16fa4c9c99326292fee0a38bf589220f9cb82961701152f7e10b872c977f10ac1f381188a7b051cbd797672d122ecc48a80850472008a215c147047e12641e3813b09220e2421597670a7a051cbd797672eda245247fc14711fe399a3ced2dd22b205a482745a382ae413a264d2dd02de056c8014489a3ba1d8c8f6442b827635cc11f83c7093213242159427021a12442d184890f392d260a38aeb162e399c5a281230aea4772584c80526911e7605e849107ce014458445a3828e1a5c2d193d51645168e2e493650e2a1c8c3df85a315c22c3c5398b2b0246169c21991cc8b47168c2e68b4715da2d2458c8123086615d48e545a394de29e453e85750b461fe49a445c98f3a172c53e85c914e12c8ea5f93128857)))) (q (q (ReplayFast.packedGroup 6 0xf7c0fa84c1021a019ca0b823d049a219c04084cf09a6118cbca848d0912119c09192f3092612e4827915900d21d8c52e406982a246fcb448141195601a2249c3e7282e09346fe83891d62538427d807089131d74a70802311765a24c87412380c6019c433808107be134c08684632f2a0f9ca0b823d049a12346fe84c103ea11942288467068a12e411a812320de0b0c16e92bf284a4d12091c12314aa2f3c5284235871201c4caf804f29c204f46b98234824701942618a6f162a2c3c56f8123004615a424484931619130e2618b291f122b84539856302462c6c2498488898715842ba8b210046643c249c5332d124d92246cdfd003a005c024807109ce05c2240cd37167d10ce4e189c70aea27321efc3e700c60f7c1ce811887bf019c1f3941724e6033427d84ee856f64b415b43afa8220cba1d0c3c3051902061f3820102320f9c04084fb193502060668201010213ba1c3c3872066413c15f9040870f0e1c16a82c324b50e1e93282c925410d4e24d8414843766542f340df923e037c8058ff50292408209dc7852739019e033973700c6118c033927301a21d3c09d83e70712086c08c833589824ddc121c71d0a99086e01a824283af143482840df81be50b47f440df82c2053c7f3406b86a60b5c249406780ce13b2034c5c925fd019e433813b00c6118c232846707ce086c0338ec319360d12033c1d7043604ec033806308c6119423383e7070e0cd41d7806b00d2019406f8085074241fc827906f20f6133c34c811920420e743039033044a32621d0c13b00ce018c1f383a1099e12fc08c80bd073a0f7c1718efb30822f14bef43df9d224a3cbef82d1178a496a1d0c3a126010ebe09d806700c6118c23283e702360474066839d099e0214932930105c6413a06fc1d7070e0cd409d806700c6118c232806b00d2021406f9301209e0e8616882e3254227cc93240df80c61194231813b04360e1c19a8069010a037c83f985920dd037e1f3806308ca019c09d838700d6019426784bf023202f41ce845101be0e144a98467103618b441a922907be2c942ba8b10870f0f9c7618c9a866b018c23284670971097e1c3821904d60aca0ebc21b0276019c031846308ca119c1f381d704020cd408d80cd073a021412f433580c6075c26081f50402086c231846508a2119c0358069066a55b44da813d069335cc11a97de866b018c23181d72f2a043426081f50402074410d813b00ce1194228846707ce0eac388833484bf097c1a2cab3156212e4555834916110cd612f8335082a5a2425c8aa1148e298c1a4812323b9097e25c825e866b12e45598ab1156a298c55583490fde0eba0ebc343043604ec033806308c611942288467083e0f9c08c811d09c6033405e839d00d6120424c849b092e021409e81d707be097c25c83350a3a0d145fa8a48868b169c589866916210cd654c83451595097ecac848c83af075c25c851d155e2ac433b8a7e83af075c28e843283af097c5558a4703ae298a12fc3492479086e09d806700c6118c232845108ce0f9c26984d10986046408e80cd017a0e740358065066a097c3ac8d73104e0e1c10d83a1010a10bc25c848da0f60b5c81943a189722ab41a493448437118c232808507420e7422884670712088c1a9821b096e13242798931091913ce1a9834925e9132690e901923220564569425f88c611941ce84d109a61144233841f0972097a25bd8992956558a249c2c52051123682690190c060d4c5698cdd0b4e33aa1c3c219091a0ae212fc08504be41ec819904f20de0b5c1a4425f84be487491e920305aa0d265558ab10aea2a9a12fc7ed0692097c0a5838709260b8c16a930089272acc5508ab10e6212da1a4c50f251d0cd603183e709a6046426184d11076078c031846308ce1d6c65197df066a0d24111448d8a0e008a1ccc39920290f7e5a28a9716620f7c34c822523550c8e3f78b9282770c8c09d820101025bc2219ca9d155e2acc5588ab50d821cc43f88b92885f352c1a9421b87125f7ca70821b0045100628285c2864704ec10083e72912045209dc06308ca119c2e2973700c6119423385c524e6118c01a813b048709fc4da413b80c611942338451071235cc09d81f509824ddc269974b046b5f5c11a413b80c6119423380810b89019e761806681030f9c068811880cf019c6b9806308ce118cb0e846508a2020410081f50982134c0a0813b2fbe08d63ab875d0b9239b4781840107bd02061f3811501a235d2033c06308c60f9c03384cf01020e741098323022902061f3806300ce133c11a80cd0231019e033806308ce118c35c846508a2107c1f388f1048610bc89a8433017a0e7406f86b90786020434984b907a2291454c8a8b152e2a3c5428a610e66201424681230f3510ce89a97290d720f0c040961d022a07d426981410866124c25cc8ff221d124e7ad91ed237e09ec54c8a97100a2a3a219c3df080210ac522867114ad10beb9b824380ce018c231824324e6084c01a82528487018c2338463048619fc35b442b885605640aa8ffc885741fc0a8918488031004215812314aa201452f442b95d62014570440194e6201453d43df94ba2ba40918a78870f24a4491944711860e1ca1f8b47165a2a6c5fb8b18870f2ba45428adf17ee2b8212fca4514ae0894523424380c6119c23186b907ce) (q (ReplayFast.packedGroup 6 0xe2c1c482cf1e123a5470b8e7b098237641b6837705663a8c1669315039e11e423b8e7f0f7616e40cb811509923952167c7090e0e1c9438b82cf0f76019c15e87070e120b3c17e81cf07661c5ca3683bd0e4a1c043f2838d07820e2c1c498c5091a0acc1b6836f098211dc71381c71d3239bc72d85b90352609c53e448d859e0f7c03382bd09e639ec260836d06ee1232279cdf305a23a1a246c2fd318a019c15e87070e12073c1c5838908ee16e40cb87010e4a0ecc38b870928da0ef43f283c1022a12346e38ea71ce23924264c0fd304e2902246c3c1076604541ef83bd0e02019c1688e1b1b7637bc6f380fd1bc6071c6f5832716c50b3e1ef8067057a0e341c58389091a13041b68377056611e426482d1059d13266fa82e51d3913061c683890086093a246c3df00ce0af41c6838b071237cc1a482d108f23a1c1b782b287bf019c1c3c2bd27910d261a482e305ca3a2a1a4cdf305c238020e7c4cf039d0b3e1678e0085fb1c9438b87070e121ef20e7c7250e2e0e2c1c4847908ee06443dd406787be1ca438b81cf0e0e019c73d834880cf0f7c3838edb07be0dcc0e787090e0e0e1c17e8035098218cc287806689130ecc38b946d18be342c3328d08866b55ec9b89540839f14cc1ef87070e12073c02184c9066a18cc279806787661c5ca3683bd0e4a019c3f2871f09120f7c1df838d07820e2c6f18e1f091a60ec1b68377056637dc1938cad19761fec65b448d8912387c1de872500ce1f941ef86e30e2e0efc1d983c106d20dcc17d82e70f7a37dc70083270f2a1234689866518c513ce28784c9839e010c1ef83b30e2e1c24a3687071e120efc1e080511dda26a44cd41cf877e0f7c1d982910e0e1c5c39486450e1251b41de872500ce1f9438f81cf0ce601041d9872b07821474274855d02362e5c76741cf8e2e1ca432283bf077a0f0427884f50a3a1464a45805128c6179c4cd807b12a6073c4d38eff0c6a3a4a19ac043066a0dccb90448987be019c1df83bd07660f043838f0709920e1c17e84888993019c1ef870907661c5ca3683bd07820efc3838f070e3e1ca4264851d0a0e19cc27986448a0f019c1ef87070e12132428e8725077e0ecc1c5838906ee0dcc14894db2d9211e46618ecc8993019c6ed83df07660ef41e083bf0e0e3c1c26484f30521132603383df077a0f041df83b30e0e3c1c26482791d2e13ce48d84888993019c1ef87091e160ecc38b946d077a1c943f2870709920dd46298c570ff23152264cf0b077a1c943f283c1077e0ecc783871709921ef43dd96a5091113266398ca90fea201c4068da089870efc1de83b307820e2c1c781450bda37b470981ab0f9217fc62744b985ea4f221efc3df1d5912363628d0f1a1a242c3f785dc87bf0f7c0338507098638d424683bf077a0cfc38b83b31db61c0ca3684fb09910f7e37180670a0e130c71a848d077e0ef419f83df00f200c456284b90cce13ec55e448d877e0ef419f838d07163a94190831d304a0aec78284ff091a1222261c50709860efc1de8067067e1c9438b83b309e614f47208dbf0e06609413d87e528da391c2688c650992318428e87f918b914f627984c3077e0ef4033833f0dc60ecc1e0853d04f6011c0668f07304a1344540453d89e6141c1df83bd00ce0cfc39287170766376c6ec83210e061f94a368ddf099214745608ac90ff22b32279c0670dc614cc27996e304f6011c06684888a670efc1e080513199141e033871e89e7143c6f144d19d4a3af4c7f8e2a899313242688caf1a0a1aac32b8d0089a319643318cb70d56342a264cd0319663434355866f1a11130e03383b3077e0a341de833f098609045fe8ead0482019c7528a9c89870ecc1df8ec30525130601a97b289270e4c63444898a1e386a066c3212eed019e37c849309121ca438b83bf07660e341c58067019a1c0437e8ebb052651b413d84c10c8a130c75f86cf0499130e74a87170e52191475180291d7609ec1df83bd066e3904c7d88d918be19bc63044c19e123aec1df83bd07660e341c4803b254e093c7518307066e390418e84dd262a12bc62d40678e02124c24486fd07660efc14987290e2e019c260976f0c8a3a246e586351521130697987250e2e0ef41d9838b071213743de8ea90f2a01a4c6b406787661c5ca3683bf05261c941de838909825dbc26e87bd00ce09ec54b8a83150e2a6421c8807263113063948717077e0204322864f0499019e6ef80671b9d124e249848889735ddc022899a8927144c37c848dae921ca438b872b1d8613ecb4d82350c8a090400787350a99122637c8edb07bf143c70243878e2e1ca41a4c6451d850d1627d941c866b010cbd9424d952e2a4c32b8a90846b5684bd084fb32d5033637c8dd8817b0634a84408184f609dc6e2406995b610845754067895e635a032c63d2bb1018e03283e7023a019c031846308ca0f9c034973d010a0334a0b406980c6134c26081f5099e01a4032808110ce118c232845108ce0f9cb9b811b019a02f41ce8697068a12e41c3825f069101a6032808100c6119423397370b890196040806700c61194228846707ce0f7c0fa84c109a60434a0b8dfd049a01a419a806504690cd62e2824d1bfa5e72034c06707ce0f7c0869417049a37f43a68063071201a419a84e70247013c038406987120f9c031845108ca) (ReplayFast.packedGroup 6 0x147cab386b0926305448e9490b93ea13f41a248d982a2242c8548151028e05a40ae91951262242c46c8e691cca472c4c8935291b3242c498815d02a246540b4814711b24d4c03e86852396636417b87b91eda27d431e84fd0b1a39a4aba49378d0a0bdcbd148d982a2242c8d3890b126205740a89195005624dc4cd91e3011e46f446c91b493370cd48da493789ee507428991b5066a478a485c93102ba05448ca8169028e24dc4cd84f92392040401591a512aa1ee448589f509fa5072485d5a910be22dc30e87b9209227d4bf184fd0a0616342c784e7273e3db42ac86b1057a1b8c37c87030fc6488c0d382090b9212a448591c09337255432091c90f720c24b0e89f493231ee4b97850313e9262627c88c692f30bdc4fa89719d8258724aac50f23b125363dc87b10e1524de0a890a6926305440b591d4925736846d188071aa524a6a6a9482924b220cbbe492387720ed40e6491d87ce2f62489c51b0a11242e13b836291ff01042a38be691f7586cb3248f985ea32fa39bc2f1042a1cdc4d748f78612647a478c28b29a1231e13a80290d31230e3be905491470f0c1da82928bc7178cc57488f893207323aac1770ea920ee33f86f90e790d1e2c5834690730c1404248378136320a418c597027d20b629c89248fe305fc2c88ef12c1207323e7c2ed2afa28523cec2d725b919ce16b82750ce511deb3186b4873305ec23b42e385c60e6480b479b9b025bba3bfc11f2e091bee13086fb05251dde2ca87d50f1a17b23bad6ef036e026cb07476d8d9e5afa1c3c66b070e4092335c2dd0cd648e23b3c4d10139102634784092a711d0e050803f032e0e742a080dc8cd719ac16a864123fd1d06443812c8e6714442c985088cd70b6416182d5057a19ac399850d241d1cce15e82d505860b6433587330a1a480a399c2bd05aa0b64161866b0e825c7439947418a1a48aa335c66b0d0a1adc7b687b323fa010ca448215322a1cdeaa982568cd739c48fc92091ce619aa39ac52d0a111cce3429425042a190402194488e5f1bf445f471f8ec635ea388c6eb04f65dea37dc3b5067d1b6637c86dc8d9f481c04946c191465e2a34cc0472d7e481c9c946758a121df42ce46738dce5dea337c0e7023119aeaa696431ed9196633f86fb2cfd195e9e498a32a11182e2a289368c134e3448945dd89f627ea1cfc6332d250e463b189cc85c70e7c17183908b9b1254419845709bd17161f788393219169e24d8caa8b4b128ca9245a38e8227122b0c037091e284a29ec5950bcd14ce019806e8a0f0f2414944f3826a1db2268c0f72da91326073806289871184b1144c1aafa5172246ca1122361ad2244d59f0c825534b2185bb12e111de01c899687fb1aec3f686e90f92446c6be8daf0cc6199c6da83fd194d0e8e04d847c844f3ab4112822706de13ec496850d1da50dbe01b822500ce1cac1e088511d8613ec29184ef09fe1404b858511133601141b7438d835e290a1b7c725077a1fac03385270e521c5c1d9872b078249542a6861d0c3616dc2da8119001e0a14322967f09be0dbc1c68e3b1a8a391a1b7c06706de393a1c6ce5900ce29741d18e831e020e3477a43df8c2a147a1c6c0ff2b8d0dbe6a28e5686935dcc0f343398fb24fa217ec39314510b3e0a581a91485089e03387290e2e0efc1d983c1071e49543278051044e13dc291832f0cd614041238290844f0efc1e0806700a21ca4327871707664954113899b12ae255432e8958849b2ce458e85711471089e39483bf0c9e1c5c1d9925500ce010c1488c8101c313ec1df83b3008613ac14880e0844b381438b872b007a6334aa781271236021c11282270b6e1532113c067077e0f0429384fb00a1089639487170c8a13d20e7d8f132a6357a08ac7172d69038603387290e2e0efc1d992550103193c0f1406780ce0af40e7811501020384c7641cf8102045403382bd044a3aec16881ce844b020403f811500ce0af416e8bfd31cd020608a8067057a0efc1de83b3078208940408227049a2ff46fb424d80ce045415e83bf07665d2414984c117fa3a1a113c24d022a019c15e83bf07660b146fd82271d11093608a8067057a0efc1d98e951c2e089e2609749052502061128067059e0934160822701023802126c067057a5a6408a8e87049a37d2167c11500ce0af46fd8e89049b5d24c814227844a6374040c3b30e2e1c0ca3683bd0df2045403382bd2d320efc19c97490526640c74b8e9901020c7c63087631d19089603382bd049a5a64112811500ce634475482c71d35089603382bd049a5a6411399010449089e08a8067077e0ef41d983c131e637ea112c3b3049a1c0c1de86f9022a019c15e9699077e0ce438f8221051a0e2c1c484e308f21aa42688389091208941138c58849b045403382bd049a3aec15f8bfd1d45093608a8067057a0b2c16b81cf97fa3a6a08ac067057a1ca43928717077a0ecc1c683c107160e2438087070e121c7c3f2946d07be04541108645049a385c70d8e1f05960d246fa81cf05660ae46f7836d06de13fc281867308f214743dd98e5098509360338707022a1c5c39482210c8a0ecc384946d077a1c9438087e50e3e0af41c6838b05c661d478482b306da0dbc339851d304e093459e865b166904561ef83b30e2e1c24a3683bd0e4a1c043f2870700ce0af41df838d0782))) (q (ReplayFast.packedGroup 6 0x1454759948699e755dc42f433995ea0ce2678c0bd33192c56017816d05a60e4c58a82d3072654323a6c74d2e090e961da83a499df085462d4ced832a00e44cb8dc9281111de17c8685270e11da418c8312385328e65191a287370e6cb134c4f8a2a313a57ac51515e933a63cc931895df13842588aee99cf059c256870c99c30f341e381c71d69337e07e8ff295d316440c28ae899b703f484b4cd98a2a162c75980792cce06544e2964e99af12b45b14cbb895a5da265bceb32c8512c664192f309624b72659c85910b602d2657c02f109932ae1f183a4995303c40a24ca7aa2a4c4a651d13d2c92499a418c09f10624c1a117c00b045d328604f8c9fac12577264ec5152d8a3aca326d7050c9a40e264dc31f2c2532661c9853b01fe02d2642c02f1a291ace34282f90d6532066409356990712b4cbb444f85a60e4c3cb844e9903069c0d4964923d531fe17686b498fb0dfc1be82192b3131ce12280da91ef0c2447b86b694b7069452d4c718b2e61444184c6d858e5402634d73f30f93196c4498c898c7026c6c0955e8ecf060c053965a8b4b16943b343d38946523c19f42a387a60ae2096d51f025904a609482a298c31e2c20d4c5f90f602d262dc68508ed1d6e3ad981698b30c0465f477582a61dd262bc2c72c0d315616398c898a7126c40f9668989f1f6456f4c498b1a14fcb894bc78b1654aa472d4e729a62f1a35cc6410d71236e472920a8d83143c91c43ab863e09d415f86c0874f027c020802285531d3c1f283aa83bb544446d41d98e9e50ea0ead2f5024e41ba0e9c1d303ba07640ea8b5681d30654b2680790b22027c01c95df027e58240e6892301d2548c079959101aa0aa41d34c47988e31246a785671a9131262bf856d1a8d311e6a18d410ad234fa621c7f50ff62d1261ec5b70b6a11fa61ad5092f624f2205cc5c7035e652205ac0b9000602d2619c547298530b649198790399309eb2c87b92f3d111625095150fcd110622284411565309625098fd0fcd30861f282452b7109be29f85be84d309a41378022983f32accca8414965f2cbc3388b3e875f0ebc63e4c1d84ee3e1260dc5110b2e25fa54dcec315362eda60cc07d0a22183c28488dd1d66583260bd4c30a222bb260ac07d0675301626988468f3b0b843ce4c03a4824d2c0d7910a97f706dc9114bf98a1a41a25fbc3b929292fd692080fd22f52fc60a6912894af0604c5e43a187d6295c12083a097df1f44a7b4bed8a163ed25f3c50f1d012f7e1dd83c709b52f7640f970297b75ae481b82c720892f663ab8759107d141e1dc8506979f0cec24e942484c309848c9428b84c20a2c19f4bc98a065972574c68515d12f1e16096849217064448549cf82ca273a3c8c3030f210d1e30883468913634c244491980f224625e2c2db182d04ee3ac813a978713ec7d749b3887a26ca5ccc7ff17312f062c597ac9773144c71c4bb789f659d22f1c5310bc52ece24d97d09283009c4a040ad913a02b202ac00100a92136163884c8f6f62e43db4b998dc636e25c9d97f27912df6014943496c70524a304b4982ce507a0b9c17321e12cf616994ce966b06dc8ca474987c6125422884de88bb1d243c0845d0f79119e23393aa892f125cc1f433d894e0cf2599c887114a60aa58ec025242d2c6e287925296331d3c1d64b178eb60f1c1e58759066e1b8258ac00b04512c4e13d86989623143c7ea418d831a021a57ac59515e9092611c824900450c961dc8324961f00dc2c988db2b0a13ba1b7c36f279d2c365f78bed10062fc2584ccd919ae15a466d4aed8b16151429f897e95d71c54c43453d8a7a06fca454ae9880e0bdcb4a46d98cfe144c36c4ae7ab8250f255ccae10c952ab655c8aad02c6059c0af8ff495c3144c56fc26d28221b5a3f0c7e115be33b43fb8ce895bf1ff44078cf48fc333c467987f919cd194613d97348c57193c328862b0fc2145436e4acb88ea2b2a569c371001d2b3617c93b0959716eca994ac981964daa562c4a90dc60d5cc8542ef842a0bbcbcb4ab9a25e2ab47f4816d204115de5be85770b063382557cfed02c2413a143c287006a003ccad83e7049d2ab6556929b139e4172556d12f20352a9e03d804d2f692a86b4d8a9bb2e6543a542c5bb11792a0e09a849f098529f60198c4289bb0fac1b884dc94af0fac1b884da94ab162c2e04a51808e5de2524d9952ce529162858fbe93e70bdc19d446387c6118c26e4063820e018a4f4c7d12e8d09b636b826d0db919866b48c7b0cc2359a4e7c16102ce3fba4bfd07512fd27162a0854928a9270e0d7963692430af4ba4842f938610bc82189212069270e217806a935313f4290440182d6051c79b8401135214347ad49af86121ae24d4cdc31b82143c7af861d2912151c9f1863d2cde53ac2c69574934f52249f194ef280d10060b58147232a3d3c0b1840093370c24c4844019e6e3d546e18dc10802143c7af4743a9121d0ca7e49918b1e1df42e144018f72151c20098a891ef1e9c3da954d0c82150c5ef88f6926336646cd88071a99242e30f8ef291b34edc3b584f482d705ac46c815123a92366287815d02a246540b4814711b2476448587b923912366498815d02a2465430e88d90156051c6e093211b863d7c3dc904913ea5f8c7ae84fd0a0a140c2c789910e061be47b1876b0fc63d842fd97589323) (q (ReplayFast.packedGroup 6 0x539c446805511111b1e363978a90eb519c1c04813864e55ec363c8ad0d8d201e0db96a710ea025a3fcc577100d10a6c9084290ff2204c4008db48ff310a4c908d590ff23552562c31d25b50d36a9693dc82ef05dc0a04159a3060564894434bb2160d2c562834c86972bdc1a58ac69683140c2c7858d2e721ac2596c5bd03fe170a35cc2ff0d712c9e9fe8967979e259a56bce1b285e322a3fbcb4115ee10e456b44478fee111c59f87f916851fde5968b290fee2c9a082d7c702092e7627e997a96ff0b6c6af4b478a063702597c2f319dd1d9e2c68766961f162c60c4af3883e2f6a56dc14b187d0e861b883a08a6b162c587438b871614d2221c503088526ce3ac89b288ef640423b492f8d0a24ba47bd8db11ed0a8e28182a280d750040354ab395662eda3edd873225d1bfe37f87da95730e5461243a780f60e9a130c36b04c102962c980a487fb171c1fe4625afca5d52218c62515710ffe21883fe959f140c579462b878618aa39bc03b0e6d1586027856080d71a4c03542b7ae2a0ada55ac07b2c491a36c84868c8dab13fc36a48d38596234a559d3e133110cde1e583368eb707f400745579b464bca19bc3c7066e1d6a1a6c34d157502960528556953f1c4c39087be85270eec1e5829295232c14583865d160520d60d18834818303040d14537973a14da52fcc8b00d1292e0db900692eb25d496e905905864aa23f7cab115661fbc55a497592ea0b0416c903c92eb412c166929c8a6b1e2c29a872c92b72c2c4ad98432eb9256e6b78d6d0fde35aa408cd77183e2b7a24bc4971981201e5bf985319b9200e4038803101620445a2480395f2200c57d47cb8f96256a407d4b7304e64644098b46885710ac809816b22551ff659f8b430fde2d02223c80f0ffa2d1a221cc610f1659c2220c44308822b6c2238a9e8887292c523844314bd1ffe00989748ff72a443fd88110ffe2d1a3fdcb3f0ff62d0a403cb41167e201c57b4a0d97ee6192498cacf1a52347c2168d56820b57540828c8a901324c44048d9f10223542404c80b1012200c6a749ffa7e6310cc8d8af892df2d1c53c85cf164115f64ff8a0d0afa25ba21ac7f508691fce5e587f3179a30a2495c069165d1fd649598431b3e1fd46a74435886a4c62597cb2f2631050e04f964502852cbec1393f295fb342caad883e890f2bf42438d3495fb2bf421c842d1a4d2bf668b84271a392a4657b8af90fee2bf2336ca91165e19dc3368b30998309b419b86dc959f346469284211a7501a6c6a8069084e10e45674b9992be263c2b8898682df129c25186dc82b74c640b7815b20fd05be0b7815723d926ce3a394188c33591409f443d8fb218644224429b2424f9c6cc87fb1a99056e0ad90128847108c66189b31a4210a469541cfb1e2073c6d98b991006357221accc1087a348c21a8d50887b110c21e8d1c998333046758439199d108e2548423198538ae78c850d1f55389ea9894089c3f00f452b4e1d8efe535cb82476d808e1db270dc78b082d386607e80472c01385e979876325e93856aea8105082d0156450887b00a9384e96e83932121384601c817b0109380e25396689c03220c27b94de9bff0af4c7689709bf70c3c53f4925924a21926fbc07d061d37d6015913e9be714349754def829e06a42fc8dee9be3224c448888726f252326f7d3d3112224222c3c0ff0b0d37b69f8883e9bd7180c07f83a29bcf12b4b964de58a1a4c9204ac31d035e02524e1c2771385377e6ef902f24da0b3492b409d80665abc04e4ddf9bbe61fa6f1cdd924c20b649364dd985be37626efc2c905be4aa26ecc2d525b9373e15f97709b970c74225c3fb0582056c225804b119137268dc820a98cb08441638393005e3192606c7631819371e1d6874f0c7a5bc259ec02f07262cf443e80b6891f123c146447785f211dc0ba808a9b8b151c6134dc389c229aa1c7c3ad0e9e1ecc2e14389871e0e241e083b3317d02b601480ac966b06bc59a4dc189fa169c36e4dbf858655826ddc4d10abd249e0b58bf28c0b070449340ad84ea568c46a886f015a015a0f4c4b30c0a07a26dcc02b02ba4decadb4dafa9922fca6d6c3b5066d36ae14683ae9b531f7c3e986229b4f028404f859c9b4b1dec40e87be9b4724fc4ab8357129121ae03d886a9b372074b344d9790b6226c58a4d898db6423419b4d75861635d26c0c07b2bfd302eacd95288903120433b8c0a9afb653c96e439b807e036cc55839a95232a545488669152d35e61d983bf052660ea6bbc3c3282242326bac64127310b9617282d125590c2633f830911e926be32089ae9ae30a144d54d438a8e350a6b4c39d03125aea6afc79529513526b3185c29a870bec6a1416382c635226a9c16502ba460a6a5c16902d65e0c98a4d4982ba45a247bd54d0a96150cac4864111ed351e16c82c3256126be3dc89ae9a8b03c45cb45498a92579a6a1cfe1032e0e74c0a4d418a8e5354ab785089a7f53bc02184f52f7e590269cc797262934de29f954c8ecb1a0cb0c47618a62156212cc7650ec20962699c68505ee5cc2698d97309e934be27385bc9a5b16448fd4d158136054c05b4d0f86065a82207c2ed081e0ada686c39302d202d2685c7a1107d24be0c185912fee1704353892f2d51307613d8c1c9a1305d4a844d0381fa3406013994a994f24146534cf58b16) (ReplayFast.packedGroup 6 0x183c288858b2f0a179c0df948b0aba222457595da97cb162c30785111d6601f483a8c1715da14245e481912bb62bac2ae83c5037e2924bc2435fa1e60d7c86c47058e0a58fa5f0cbe103b22f926b4c32125e520c68e1817b106131be96e8d6925e5132e2c884ca9853226c63746ff920a4c7a315c0ff18510cc6198862b0dfd3cd6259906c978b2f148254f27a0b2057c7f844cb83061702177c2fb050a0edc1da84cb05de63d2773c3c51dcd3c2ecab83409e130a1401a975705ce57a49c44f07828e582425a4c99a61e4584989815d1b1d161e29d858690fb319443e8c989e0b1eb430f85bc90874b7c4214f03ab060eb42a296f099773fc465d90589e0306a4b1b4c43a096418c7f890591fbe0c846214df5a5d24acc15f92769bbf40bc82582bf207924460168df48cb7377c8178ff120b23f7c81e8eff005e0e4c193899504222444453865b319d3bfe7368fde932b26546364c55a4f20afc95a4995932a3152207c32b081d39b682c902f18da40f215fc277057d178e27295952a851656287907c8b27010406584ee894b12942adc5ed0bd6164c2ca8e6c84df156c2f1826e9df7009ca4b805e8e6b047c2a686910e690d4615e83510116051c38643aba1960eac86c4b3d81362cf215fc211057e63ba34cc27b0d313be61a1833b153a0c8418e92d69deb3bd4081810122753bd68be80fd24853bce43e82289d9b3acc5764c7598ea55fa34cc0270d3125461a1827b12a13b2ea1293fd142a1274ab54cd18d4e33421f3c191099e37e4c0583e702353b160c883030f725b7c6fc927332093b062c8817f19411d061fd812983521d0443681292b753afebf086f72cf20de275ec50f1ee104a60048007025133be6778f6f1eba06a479a4ebb8a163eea75bc15708013aa63d6870518fd3a9e0c597ed2c9e65ba752c341078a046ccab4e2d9c5a3ae4b778e5e9d47495c9368b33234926d613e89b49d3b143c9774dff9bfe64e42e148898322415a3dbc16b02d21eda058c09b005e0e4c0a983d7111221ec05b857b01613a6e8689205228a57d48d54b7d81fa040c8a04b33829a06a4add8b3310d921fe5be887f31391d361d685450e993a66c4091ea9d2f06a4ae195f299b7040c66d4e958052009c8a24e9384f221e2748c029004e450a745c029004e451a744c1a911712de61c98b789a0f1d8c6834e87910656a2741d46724a91ede98a84cf0f6d3a060de974a81df5e0cb46832b01dd1ede17487b69cff4f943f44e7d8052040cca5497192e2170273dc61f0f5a364273ac5472fe503be07781cc9a931a142a38ac700420a8c6a44e73966a51ea43cc09b02a60e4c43c4e718a8e651a737cfe32dfa3fe2736d48b17a534ae9e498c10621349e6958d27020244b2733c8bb0ab6166409f46fb80864ff432082f3042a1bec1294e5d8a1e3ed272dc32729d139662868e578a163c8272ad31318da3e4a71dd4671f1534963c8970d0c7a5622677cb351a4931fe3428c7e958f0104a7f98b7158e03725facbf5020633ba56bc63d1c751e2620b878915ad392639095129c8f14ac5e44c9f8b2e327a721c11f0d21296e5568a5a9c7f0bb434280430c824ff447a836d2b692a8655093ca9c7756246c04c5f98be229a542c77d150a4fbcb824e39878e1072718d54d0c825e6a3dac2ed0ca51adec6c82f70d0a34cc20382b90042086410e833f23260f1c1da84a330061ed4c3886b695cf059c2fc8ae69c37125424c95c89b8309dc31a94f895cf06bc5738ad4845718d41154db38a1e4c026cec7d7108136462a397ec9adf142c8344d6d908255142114d698f2a1e5c9804d638d4214226afc2d905ba4c526aec52b0b7935661c981690161355e13b96369aab143c9434d518a1e49f26a7c50f2661353618e832120892f1690f931505ba41624c9cbc520be264a69dc2d9005605a49d94d358f4e1ad2667cc8f284e4f1c9db95ce97432e842b78cce92630c7419092cc9087210c423936d10ce24c2698d77706ba0024a8d88b08c975d4c698864a96831eb45a0958e964f2c9caf2499d8136054c4ce4d2b8206349a694d8452371349e90d8f9d01fa455a690c1850b223482692cf2903563c9a048cb3501213486778960927765d6a1b1c6f106c5347e0a685fd121337c44844d1d87820efcb5b4d1989ee32f268bd37931bd33ce7a48fbf01fe3dc2677c10122711c3e87d9095197643ca121c70f048531d61db833e98df09dc31a9982924b09ec4928bf298cf0b0cbb84c19863a33aa605c77b183110866338c6f084231d241bcc0b106d33ae13d8cf32ef9337601b969b32e60772602c61f0f6230120ddc715330d05de0dd840502ed333e2b68baa82475044a7d81228827481ca6f41438826050a5a7c15f169d330e30f819109a61ec4c05820d108e0fd408d4cc1924653da58fcb05147615bc58f4ba19ac62e842c28d9098c3034433742a9a4e60aa40394c43af2622d465d4c29845e6212612c50f20cd294613d8a5098331f0c45e94ec97b704346b44bcb8686089c17f94ef17952f3eb21967a979b1ba44044bcb8c8234dcac34af7a4fe4c5c1c9917295e718f43584ac78c8256e2404c7ed1b3a5f2c88d880880ab00a402a4809ad162022456caf32d724182446c50d1f91056644681591ff522360b5907d02aa4042426ca110fc61e14284405587260b1c42683fb02a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10862e0842109f6531497e8bb71a3618ec29f904b1c0a381c83490671fe20c843738ad50bfa21b44398871110e243c44b878729d232ec803906d2f1260d22e0c42112b61aec385861b00ce13eca6292fd176e14fc31d94ef2096381c8338ff129aa53f40d78ad50f4621c42e08897028e26da4adc6bb0e16019c3eac61b0a22162c75984fb298a2edc29f94fd0faa256c2f344219fbe0a1401a81d10d7613ec97e992f13a2003ccad8017008a19bc17783ed1e12519c1c086e30e120f5e81e906720da0c9c0d794e92bee025a05cc2a501723f7c210899f1e3a4134818804707ae541c13a8962933f267c2108fdf14aa3c7482690310ce641ca52aca55201640bc463904a94ab3c8478b87b31e2510867ef842120c528460d4900c8843267c2104741829a1d024cfc99f1e35130608184c0933f040c805899f0ebe40ba4cfc1030a22183cb80902f005256ac91188590352229480397f71cd910862108fde92c721bc27b8883125a337c11844218842418c805902f1e36040c3afc0290983652c8334421a0c6183c288858b0d761084817900b0ebe130408180292446069c0d490b70bd2401c442c4a119511d7eb6b8f1b20d241b408180291f11108621086e520d113063728f208843183c3848d1b09ee40bcb6b8f1b20d2040c0149223274618d421081a910b21d7c803885b113659dc738905905c23fc205cc2a501723f7c26090628f6709dc37582d70f66000406647b384ee0c8437582d7185113068258ddf205e13ec4968ff1005e03fc13b83210dd62edc29c992f20ce06bc56a85fd2c6e21b462182bd10b622144b18ae9200d02e67ef92fd01710b2e3078a5481730a9435d82cb0e0e4e0c05c8c650f720c0cb49967f09824edc508906d0dd21ff205cd38320ce1c1c35d807d1d525a443428c7f20da02e4ba987b30b5a233e28b83fc8597418c467901909f600dc761992f205e3fc481e90690c66419c0178211059636c40d788a7272e2274022899e98cb3bfc32d902f1fe2416481e88a7113a319280cd01705d23fc407f8885a05e00bc27d8037176e64bcc9f81dd0a72419c10e82b9080e221480350178e0e24da467d069205e3fc482c86e50c6a233c27d906d0e1265927f4c4fb176e16d42934ebf842a0b9c75f4c5f82be18ae1c98c5f18d90b86170862a80c313e4a83810300c13f967489143251a49b48d4810102a5364e30794c3118629524add48b01ea5e12400c95b0fea311c2b3880d1002364a7b6c02f02a53a4eb4d85b72a11318e7a08f571f1a620c7d34ab39fd217a2550c6ed29d10cf630e89f5067a2ecc10443d7a09a231c81841538136054c059959b07ad0a96152923518c613dc1528ab31d261f3487e8aa10642061c01e93c9017a53cc15e87111e8a3f147d58d871eb52a865598c63054a3a4c0c384f71eda3f9448d8aa09fcb4bd427c8f9e9d2741bc27c8f1e967313dc139867b0cce003cc038b3898c70a945599065030e318c7d8916d21fa1a649754c639236061c05e8d091f6245b49929279262247540808e93008e43f2559cfe5054a56840a3818731f264d4559804522da475487e8c63265d3f9683282a5854a40747f290171ed213e49195017a7a25d0c8ca95a1033213dcb8c9017243242ec1909131246e361c9135017ab420664b8c93d12e865d2435d891b2e665aac6348bb71d8616ec2db848b0a4e106c384837511e63fd63f1892a9fcb40749e88fe5203a42ec7fa90159ed244c434c92189feb00f448d8c592c2242ec8ca8f69244e48cc8988ff523fd404e0808e929fcb4074ad09743178b2edc27d992f0b6e072443c893314d90a9603b82a5314a2f1430e92fd1fc92d063818b409fcb412c7ef8f1b1c0e381446389a7205d2f160c5861d2d2e0d0c7f28fe314061c240c5861d0d7624b42a399332912364428c966f13222134a6e84cf101e41b2152c2a5178a418c801900b89f23c6a209c0470826541a404c5fb0f922022801cfdf2003412c78d86991fe12f167ef82a52002418c30e84f726de149c4d4971920ce2edc761853f178a1c0c479900320d92f1682583211c0e3fc403386bb0e16242c82c8bc51b0e53f480387a325bd4006831861d10f32edcc9784fb11022c0457f856b0ad228bcc038b06854b40041528f1b09f2418a152cfdf0686089c7f88f1b10f2011c152906329be40f442b832727810a9683486bb054a1444500945d17c9400630e900109ee5c64c0488f320da418c801c76320ce17ec5945001806e13ecc0488d9160e418c3b1906c985303341ae8009185222c27fac101008e3a4a7f6c4a108325fd27f4c33d0bcd3f9e28897009fcb4f447f1870720953f8e2a3980e9f131d8c2104c51ab422edc27d85b717252f1682c8343178a00dc83486e51fe21aec81783191e06077432d8277072618a4ad28c509edb4bacaa7906490f321e4aa78077243121e68318e071fe23f7c80e904b0c3a1c1c2938bcb09ee13ec8178ec51e3651f482c8047020209e402e887910b2401c45296531dfe139cb484cc389f63372152c61d1e36418c7f8810128fa1b9427c90670d7601f4152906d0f9217ec3b18809084240bc02188d91b4235ac28c884c884309e431a805d332619f2152c61d1e361c24a2e84d9198613fc82c8f6d06565524c1188672c7e0b9c152902f04f210827b6d4f107023d569f298229e9f) (ReplayFast.packedGroup 6 0x60c059435f8dd63ccc27c827b0206017c42f88b706bd02ce34787410dd60eaca779791011a065426087370c663ccc27c827b00be216442f885d10b6214c44b867d212a1c3c2ba90f3214e009c059474192360eac872468f92360eacbc8803b2b425d24c9784fb176e3b0c7498881048201c4007804d300e2b2462390e5095a43ca244c4ad03520534244466181d2144476045cd85822dda244d4ad2c290eae1d597910b9a12247d786eb0642541c13d8873116e0d84256930e89131bac190979100c237447d384891f6a19840848183115e0234b178f8c8cc33ed47ab8fa705b606a473b45cd8756246c9e892e912365e4496e81d10d76045c2e68183011a0cec7cd810322aa4a740af8327169917367cd9155310246ea23cc5fd187d0eae35d81d107560c8448d803b2b425d24ba184fb176e3b0c9718123178a090419d8b3915010eaebc8891b25ba4f440e8803b00f25684ba4974309f62edc76192e3049616ec120823b00e2003c026866f15920ed452f42fd85fa11e41d544c1820603fc79243aba1f6130401e90cb21ca1bac13b8f33020613e402f83ab10be23e445b972721e5130686590e52b425d0c97e8bb71d86051c0cc85390c6642548798b3d214d11e617e8478897306a48d9447980f200f423c85cd1a3a12e4c9d927725d23ebc38882d3261d12e626084b9057e262401e993b03a23e346768fa71e820be408b874d05a611ba25cc4c1007a64ec0e892dd1f363abc0818e27022e12e48aa874d03062d3a2e6c4790b9a198497487b3265119862e686610f6626247da46618b9a19840ca892d0a8e13dca618f9b1cfa4bb2330c03d2c2212e67cd91bb097245522e6d277098300f433084c10b9a5e3a330d64d0b9b0af493087111ef513067bd91a5227e12e627c95f488f3314423c84fb1d26149c371974303a264bcba482bd097224cc97483211aad12e623c84fb1d26149c3718bb70a725d2415e8c35097264bc97e974309820c843d982771e024762260d2dd22aa4bb48dd80ff1ed911feae089b688f35684ba192fd325e066493091a524da49ec4ce913e85fb553c17e442181fe0e4c5b242fd88f243ec01e8c59219610840e881272bf6045c3a6961105fa43cc84a90d910fe429a17ecf311e4a03fc17e447988425a940e88127022e00f49e482eb2c2211e498792771f5e45ac959887f23a511e615e847908fe4c54260804709934ae48b88caf23b113067af87411f2911fe37284a708fe3e9a253c10304f228ec1b98a2288ff18d47c689951e8111e60e884791f0613e474d44799ef6011c751446f81fe2de2210c6bb04c34f4401893b12c223164ad09733325e13ec5db8ec31e063a4c2dd848b0a4e106c3848375276e3fd205cd065054a02e41308fde87af1c1c5e54261884209841eb95af29ca13dc80144678bfa1bac40b43d787ae0984383842108ce383c5e544678e0e402c78d84c1004e56bc6f48bca87af0984383858b0a22183c7598bca84c33f7c210826106860f5c831900b125a400a1ebc4f720c65b5c9c9886f1106526c78d4261a0c6412c13084212dae5c6423784670842402cb8c96d703a21aeca628043125a13bcba9811711020f5c8338b8f0e1217f49f8866088df1084130971905ce085403e900b03a21aeca7794c5008624b427782272ea636ec08b853f055e2e3c2d5846f0a12381ca37446f8a362a42157c86727e24e22130c2272096418c21084f72dae07442538261055e119e30d83d6855f5b5c3ee82af07af0f5c37486e521110abeb6b81d10e12024c43788831e3641a483395a70dca06bc2fe8ff1189639c40e4411d972e039c08e4261808653bc35d807d05ce0854c568dbb0992258c30d851d11b2213423382830b9a09843a4824508fe1a3c157896508de11e24b2d4dd039e108c98c447f85ce01f428485ad2cc216bc23f4749842a010ca7794890876505412b83a90a7e16d4204872d039e38822e6c4670506085417380430dee53c41bf84950e92137c2e6825708aa139cc24446785ce010cada938906fa0e0c273832b08ce1d24a2c98492bc5258e021896328ba23644b2836d0a49259610a82e700fa010cada938909ce2e5c07395ac92c7085417394ef0dee53c4bf0850328ba258c4b284e70b7a16fc23087bc92cb010ca44843b04ae554422e97b892c70b9c02195b52712139c22e85bc8993010c03e82151b761aec27f85190a2e578ca78954509924efc1309681085241b2264c21505ce01f402195b527120e0c273886709922e5a253c421008613dc0e886bb06f61f744b1899f094e03c49e189650a8e31cca44499f8a2251724b2d6d71e36024c43788832b4e3fc2253c60f0a22162c2f385e91566129caed87e50a8e1e0c08b8509123a01ec77381c692c7108427b87dd2dae024c436886f114a220c78d9069207a52ecad380051fe20a7c6a19894923b276c4ee856b12c91f76193903c86f7183c288858b1d66010ca77807d05ce08544bf8aed182e029421d95db06f60cac194985d00a24e240118867123a35121bdc51120ea183c2c58eb30dee2a0c23090b729ba1f745d9870930ba0dea38ac61b30d511ce30785110b1601f410a90750a122f24268855d29161c54aed94c30f7a11cc23a938888433f7c210906292b706bc508442181c6108240bc4b30ec61f2440b45c18d76072c60a832113b1)) (q (ReplayFast.packedGroup 6 0x192c31e8243023e38243f184c5265e4cd41fe81ce80bb01742b287070e3e4c1481786bb1e3609e432e997120ce41b437487630f92329473f8db48cbb09e4383930501721aec31084d91eaa0e0438297e505da519c83385f5192a324c32a865d1922325c31e92548e3f1c1c982810d09f62edcc0488f311021c7c5d088a18dd241b238fd06d0b131ba438f405d81721594450902f260a419c2fa88b1133e402cb6b8f1b1fe241b4014827902021d8c02e858911822172458c621273e13fc3c888b1133f14ec7f848b1a0165b5c78d8ff120b200a413c810102da0e4c659805c914315940488343044e1c1c98286bb09f63b0c5db80373012192c31e93b70486047c70487e3098a41b40e783fd20cd2216b4e88850bd915966b780b88a83142c81a40b1a98615045874091816215942cf82a5114222c449684f7004a011c8ff8335274609e442b920b197a4de47f381a7246e3bc404848b1a5fa3da2450c59f10871b0415245658162167c15285650c3a062c0208547125a522497e93e32cde53ac27b9463108600945898e9d1d5e559a421d2fd008218749f194630316151cb2794eb2cde3644c999489125a1aec7bd88431cf6641435486af2ace1cf44268dd90fc23782421d2fd1cb915962cf82a50c3a062cb4b8547125a522497e81f7326636449f194eb301e13dc354858d28ba1b8c501896b0ab2133cc26856504125b9c0d393e5302620b47bd8b111f663e343e48812905b00949114801a84e1dac06c47cf820226dc1178e0110c908be16f89b710d22194450887b1a1a20b411747b78c3a149a117c22f13b11416287922081631edc058859f054a14147a0802509f22c4c8aa47218a1e4572282c0b10f6e0a3c2cf82a50e421f3c02384f902021a64a6f885910ae218c9bc926104f226dc96e8505022e288a282c7b91d5a18740c890492fee27d4716816b09fa14146ff8bf28f9f167c15280b10f6e1c843e78f69051e1aec30e880103221ee482497f713ea05ac27e850510860c8413b82d5177627cc5de48439d5a37347d08f53036e37fcab048019bb23e6c7d383210dd609dc9da89b68f9f3ddc7b283210dd618743e790492fee3e040b595931ea11f3e30e8f791a7612a42578f870f5a1c0c42147218e4213e434c8e9c8e4300ac390850f1f460c84375827705aa0afcb1b835d1f2a069c4588d4b2db11ede3db880122621c1c35d861d260a59f427e84ff0f9e45bc4ed917490031edc058899f0b3e0a945088047066a13e49d1885910c626dc4009227202e482a400c7070d761874982967d1d8a4c4c27e84ff0f9e2002508cf690e0e1aec30e93052cfa13f427f87cf13bb1aec7d98fb913b71f242fd8bcc936f00b4b7647b78f6e167c40b82a48f6f02c44cf859f054a1b0430e802d1cba011c19a84f92746040428792231dba4ae442c81a70f6e218c04182df136e4c524ecc02d1ab126de0c89106933f167c1528f7b227e13e40808b1d06360c9c92b850f24fa214e383956905da31f2390c50f1f0502c62cf82a501621c84429859f054a00b4761863324320c8437582770cd634c2429c6bb0c3a13ec4d48527133e0644429499f9bb22edcc9788811d8613ec30e8527006e267c355870311b25b424cfc61d09f61484280852700ce1aec761863326de26a401b831903ba122c38d8629133e54dc15c82b52b4a05e4ba0840d001e657c0898f8a933f376435d899d0a1e3be24ced2dd22aa265494e47218e421aec8ff81910c3a13ec4d4852710a725344fa47219aa247fc30e84fb1d862edcc97852711021c0c35593b71bc65b42058c0b10e4226742cf82a50686089c360859102ee21fa390c0b10b3e0a9439088530d760a0601b859100f613ec7618bb7325e1c1cba98fe90a4e31fc30d876b0b6e0cbc1448281043e2a9c3379519306d1c8642986c08163167c15280b10e4226763dc830312c71774383940c8e431b0439088178a1e45c2390c191099e00dc35d816b0c3a13ec7618df930166024a0e81dd2ea606ec64780a90a0218a422cd8e3177d02c640b859f054a1c840cd86bb006e13ec7618bb71e0664bcba980b10bba1c1c27f85011fd2149c63f86b50c361dac15e8633232a00b4898832f02d6026c13982890502087c337806f008a258c22c920892c70e4c4ca8b0d242902c68ca91310a1e4c540ab850f072649340588bea8f9f1eb426c87cf1e0a4fb4aac884707021d2c74148018e7a4c6437487630bf63662390c61d0d7613ec7618bb7325e1c84c0488f30a4e14e444085bb171e1c1c0fd848b0fc6200498c80fb22ea00b428791f702a64d8240bc343044e167c15291ff102e164442981770c3a3b1443fc03709f6077438d8e08902f205c26781910c3a3b146fc980b006e13ec7619809283a077409181bb276e140431480a931c62efc0b5913e90a705e43904817902e1c8630e84fb1d8626a4293980913ea50dc3909962902f187435d84fb1d862edcc978527301223cc29f85bb0ab21c1c5c7848b03f61f8c400928086b312b416983588e934a148d3878722811d0615280b301711cde014804704ea55c22b9c1032bea51942b98e968e1f057caf7468f820603fc79c467d81fe2d3a244c4ad064206a424495f10b0229b2260c41f03a206a453282fd93d22aea059c0b305f90d7e04d8efa81670eac87d868f0e820eacbc8835f011a) (q (ReplayFast.packedGroup 6 0xe5ea6284f70876054c35d86210e12149427f8409067b1364c0684e5042653bc69f87a3108e31e463b8f0b070109261228153260a60443e6870909ee0924273833d081245b219ed5db1e9e22243bd94dc8493604438493050a22185c12280430d7610ec3b5824922da53bc7a7858b072e0cf40c885bb0832094e129955104ad10661b9837506d2095424883a904160ed42f28a49123a12ec1939150849310ec3e684f730221c24982824502a6010c35d824908123d3c2c58397067a094c12b81912aa1102638e83e7864e4ad2124d8110e1210ec3b593050c2e09140a9804305f60dcc1ba836907ce09543a784910752082c10683b9076e04cc3a9948b00a2092448e84bb064e4af21f3c6bb0a22185c442816b0876139441a8397842e007c28894ef1e9e14fc2c5875931621422122c153008601f41738215048a10646dd83e7298a13bc1578397050610221cbc21505ce01f49c48441072e102647b840888831244204c441171d0f9e35d82e70086085403e8dbb07ce190c15784e708120a0c47b8b97088318748b64409888223821f3c21505ce38fc02195b50876095c63c95510d06239c267840906da04941f3861d2d92073c8c243e7899e10a41f39184883338fc35d98110e122f948b64245842a0b9c03e815300861aec30f82af083236ec473824509de259407388f72e6e0a0c9c449658d762e3c30e811f133e1f8c4588101145d091610a804300fa36ec17382af0c8638fc27b84e7048a133c220828311ee2e5c30e851d30be1c72220c21505ce01f49c497fb072e147447b8b96848b13dc35d82e7055e239c10a807d1b762384141827d048a23dc5cb861d0a3a1f0438e831b29e21bdcbf0837f0a0613140ff967908825d0476448f781ce046a473c62109b21c244e5982091c30b9c9c495e92876301c5cb4419842a0b9c71f815300861aec30b851130221f3483a870909ee25945f28419099e100cb9287e50e3a0c6ca7889ab0a062f2414195b10bd91c763828fb0883301f4a9b81a3179203c426880232fba014420c825e8c3f085417380430d765314ada843b04ae13dcaa8861f0d060c6c3828fb10c3a0f9a341c2150806133c173807d0dee5d8c1bf845b1aca1474104461faaa210243a7861730220f9c384836d0a9a391ca784153808664d427d8ec3176e038c4c486430c3e205c015828509f6003c0219809199e27440278bb70a721aec7619753326a657c07181531ae20d04706816b0a1e2efc0c8933082a703ec287931502d22efc998933702f2054c8ec461f850a003ccaf8f09099e604c704871d048610fc30e968d09475b9c104417783160b9cb308ea70b86187c470996e812f017435d80970aca038c37d904b1c0e3c6c388817711ee25d20bbd00b2001025e05c859f0d7608942b2864101c60bfc71f954d260a1c1c29c86b911ea5954a9f96d70f1e1a0c9cf85f30c4254cc26795d12ff6343c13e831b1dce0d041e38177094638c408d90670406051c2d488e726f2292c04b498989f60a14c024885837a165c4424965837a165cbb09906906f06dc41b45e38d0a5a4417685e2900313ec38385dd0a4e13fc3c886228a83143c92440918a16409202ec54100ba02442c0c50d2469150602e901c8a671c0cc0841139002351406b405d812201742a081130b0214cc481c6c7005a14344cf8b131f611b1e7bd865d804a15ee27c8b128a671aec27d8ec3176e15ec11f888111e6197416a850d0d765d4c19093350dda1d8c29986ab1561197628692788b03024402e85411be6044a11fc7033001044e81781131e3626248254113a05e02e435d84fb1d862edc01b874b2ea6220482583210af618dc08985f30c421dac83686ed1c0a419c70387c90d8e40f4342853332c6146c11f8d8113de401c02288068a671d8c299832f2d5a344211fc037023e15343f1852d0a12005c4fe820100dd044e3a585270a424dbc0338703276e1aac2808b8f021a044c121854d0a5e123ccad807129c208fccaa8ac08af72edc44080371d8613ec54d848b021a27bca8c800f002e013c24793f12b2e0ed41f28b8f0fd60354c228621031252d4385831912c91506c9a861700ba19742869935051e185c2a0902f0e3e412c13d8737118e16142c0857b09ee325c64394530ed51c7ec9a8f1a8a83150438f89890ffb142c829471fb26a3c5c3d98f208cbb144404880b907a219747d892eb008e0c8416a88c72eee13dc371851e8cbb49947bf871f091b0094589405d80ba0d0c11380910cba143424647fb960a255c28b884d0ff61ff4267890294073a0c4e549f38c7a152ca7f49cb908a272c42349db836e0b244254589a67614ce3b186e9174235ea246c6bb0a6616246a7870710fe0bb44ec848d265e549c99a49d98c4213647aa963e90ff49e47d88335256916269828d4e8a670434c9a84fb1d862edcc0493b7110214cc38393350b121ba45d045899d864edc27d85888a6713ecc048ec3276e0434c9a8bb711022e3c29980170a86152c35d887f327e122c1e384c50fc61eec0b9859d0a12146c3aac1cf266919761a182270a1a19743aa899f89f23ec23aacd4f260a49e44cf8335008e00b413c8cbd22da4cbc95a81a7036e1f3c8ea87552621267e32e8fb091633f146bf8fca8e3f13e47bf470582022c7232ec6bb153664d427d8ec3176e00dc383980911e6) (ReplayFast.packedGroup 6 0x1b44078802300a2097c15e808310ca220ca6f915481ef20b4080872081e7162c76640cf9662257459240cbb26a3972010c09700ba0d0c113802081832c04b758b2881771df43dd40a98ed64edc21d40218a1a010c35d80a9019e008405d810f087613bcaa6864301e613dccb880cb266a03040838559117603b42af872301b603dc3dd823d0f96008a065c43b0c8618740c581f72fda032c4d3966f29d61df42678e3930c5043e35d80bb02a6151c2a5899f021e139c079933532e25d3a087c6bb0a8e267c440854b298a533492a88e7021e030628e86bb0181043e35d88e7020e1c1ca9f939e820f1aec99a96d1020e133c0c48437101d041e172933081771aec0a9804305fe0bec05d843b09de190c12584f701963ec407987c1266a041c07d997101b2043c28e81ff1005041e58e83270a1e4b2a079c62103e9032e30e818b1fc607d44b540bb82a6010c2a3854b133e3ec405d88670ed631dc92a862109b234a410540bb8a8e02ec27398092e9e4cd205dc54b0a8e0bec17f86bb298a0a543e080bb0a3a030699a86e90ff502ee05d837506e219b205dc0bb01f6032cbff882c8177083410580d309e654844954021819e02a40a980430d76185c288930530221f34c99870909ee65c4079975309ce04ec7d88021099e13141bb80bb00c607ec3ff80dc817765c448b99330086044c5cb810f018207c411e80bb01ee05c426840bb8eba157443b855a804365c4079863b0c8664cc021815b01f60084099882d2ffe64cc0c48579017500860838043004208f411b821301ba0de40f783412fae12920adc91702262e5cc26820b021e03043ae87c1037e070461083791c7615f425d857705ca4d7209dc0f30c76190cc99804304820bec125823b289a0dd41b4810f01f604cc25d80bb041203740d381c1003220b41388dd7286102ee08381ef01765f5c2ad805102760f0c52441338a1e4d72087cb9701e2036a079c9173266010c21d80f3299a26d408784cf098a0ddc3e0825101a2034c10281bf1d920f3c6b98ae30fe63bf2087c10f01f604ca087d84d041a082c3e080d3037e070427984231d9103ce17d944d06e60dd4079825501a2034c10640f3842608e407980fb021e04ce0658209034e4d8c4168dd681e7083410583f7037e070427980691d91033e054815300861aec03e82e7042a03cc32182af026636ec47398ad02ee267c06781e309de145c28e884d1f62009410784cf03f207fc10096f3281e2c8c0ad876312dd083e1c1837f04e60c6c3b641e385ce010c15786bb09ce150c0f187e911622c0c5838aff161615c43618b1c83c70f1c195868c819f0854021807d1b760b9c07982af019e2e5c087810703c6133c262806303f603749c4809f04fa0daca0d96790ded078e083821500fa5c9402883a701760824b73995d093e1bda067c07d09ce4dbc5c79595020e014406741779c7e18742a3818b03ee269c0bb8b97078e133c251413381e6190c10a82e71c7e01f402186170a226044c99891720ea1c243dd97112a6e2f2407884d10046014413183291d7d03ce10a82e700fa010cada843b04ae09f42a180c501a2034c0118051079a03ccac5868c8153054c1228249026602a4320881683b3011c7a040a98152267c20440a98c82190c35d80430c3a078c05484ef09ee07d446c820f03b208ccb3e850129d636ec0c88b9711ee57a4b1042338466133c1bb90e2846718742f241d98c3a1aec12082332cfa1404a758dbb172e54b40fd81d9070108ce30e861e841f446c3f187850b7907d626c87091406608412083808153078c30e86bb2ea6190402184e7110214fcc04941d0ed614044b2952d01ce23dc0ec8051076a135414189ab00461fa4054817903ea13e45df81691f4d07d622083271a0a33f42b48cfe83c7187432086bb004208dc11d821303b226ac1bc81e306fa6084266896b03f62e5c2ac853115d62cb20f1c6bb2ea6139c440980913521dac4b281fb03ea04fc0b58bbe83b3519c75241338d76054c0ec916d0266084c35d843b298a1874a77853f087e083cb3e84ff067a1dac0f1823305063a941bf97cb088e45d2107c61d003e083c44084f70d761c2438385190ed6213446192df0e3a0a7c128836d06ee10d41cb83271e822c742b58abe853f0af41ba8397064e0a7c45588732a823d021cbc80f22a10766a6284f70d76054c1cb8409026710ec021861d29de14fc21f8253083259f428081d9050609f41b888f704160834a9181332981076612a83a903b221d220cc37306ea095424897fd0e390a56021862109b21c2429284ff11ce2114423829505fe0bec6054295b01a272c422884707021dec14a8d3e872f531427b843b02a6007c1cb841905fe1c1c35c953f0e8e1df4b3e87bf1f62343c080831b1639106621d876b04261aec44094c509ee102430e94ef0a7e10fc24181e304660a0c752837f2f961064193870513b9106620c8101105a111c0d385c925a908ce12881d90705078e35d84e50466078a241c43b0c3a53bc29f843f003e531427b85190d06120a21fc4cf2ba210fc6fc980b0235120e35d884d0c3a1dac44088c325be1c741288377086a120c20c8101105a203c2e592d48e3b12441d481d91b911a0e35d801f298a1464426861d08761dac27b861f86ea17962208483864e1c1472e4441901e120a20cc50f1f29)))) (q (q (ReplayFast.packedGroup 6 0x188c3d08e07234102de3a5992d00fa010409182250916543c38d8629017e0ba405b840330d2062414485a5279d02fe03e859f000e068425a953714fa601c05f8458816f604c08840a5809a049c05c404d809a029448d8f1b000e1aec2cf8285006a246c76184fb0c86048c4e8800f32b631dc00b866f05de06945568bbe814b246c05c404d814a013478d954f17d901362cf80071d862edc27d80210e9614e412199730a9a0174322852f0a5a177438385010a22149c400902f0c460694ac1804d1fe201744e7865b20b221f481e404d939e180c01b82ed18fe1e3c41985a906fe0e0c475832b06de21ec02696af004604fc15684251fde321480240a5854a02e43a080211e8a3dfc01e82eb279203fc7c883011f562654a858c5e80435aac661400783f60744010800681431bb472d400d807e01f434282f3284a4ff410a8b27093a259c31c863f055e0cfc07c824f07920f2c1db826b1036237c43580a1018a0e2c597891317ad001e35d826303f6074402e9555067664040c38007008e014c12c80a5007a0a3ca7980b725ba00348aa8837237502de19082e4801b4a8c933915b001a4702003c1fb03a2001c010c0890041001e00380b703f6074402e95553202061c01e94f318c63dea05bc6bb04c607ec0e8805d2aaa0cec0fd98f90d76061cba495a10062640412c859f014a3b0c5db84fb0c9618cc35586a50d5e047c5c9823f0e7a1f8c0ff81f3039e4c6495e825d036e44ac4ca91ac800f07ec0e8805d3202061c1318259014a1aec9899555067607f47c08f471f423e4c72a82110a7600bc1c9816d06420b4c45388a910f6232c68a80b7021e3d740038fd102ea4e5c3108be12ffd07f60fd81d100ba0294ba495a11d862edc27d86ab0d4a22045c9823f0e7a07f42c4426383a2098c48d802084c707ec0e8954f00b909660e882a500fe0082129c68505e650949fe82152b4a127463a41fb84c6094c0fd825927920af47da871125dd096612982eb1236098c05e9315007a53cc0c381fb1f6a011c13e424b8d7620220fdc26304a6061c018818d262a63e40e8807f054a5d24ad093e1014a3b0c5db84fb1536190c120824b023e4b8c3e1800f0eb6106c0fd84870bea4cda052c1d10d7664d4129807f00f20a9412c85110c2e061cc088283260a1d94044853332020a3c1388321053e0cec18480a505cb09ec54040a58d7602941728f5686134c646be860118b90b96097844b01363d3214fc68505f24e1ca9b40a5807a4f2456686ab06763e6427a876b014909c60e8825300fe0a9412c930532024b7429992f30f2e18043e684f7326a3e6c138853b020205b42d488eb109e3022138c25304b24c140c3915484b3094cc9a825904c64f2415e87111f6909661298271017a074403f82a504b2246c14a425983a201fc1528259052b142c9774283830e185c0de859702ea5d04bee4259830e011c1758d0904b24c5413ec4c924f909c6c9a8fb504c7094c12cc1d100fe095628582a483eb01f43429075271e07d2129c1d10041094603c8a84849314446c9424580a6254211ed71d0d6d08e616b8dc082871c640a142338c06161a10ccf071559085e5fa8cf28427014c693420f89ee2e82102c1572f79043e257810e83f3144cb9541f585e633920f7c3432059078e1a18992837f140c5ce4189843256520bbc6f9061105c6289962882b73fdc03d816b1fb601e40a4900d035e3f62099c75104b1044e2a28928821f05b422740a58c02341a04bc0f12bad008602e809700420294089810f01c656bc0998153ab5e37ca087ce9d021e2edc44084fb1d8627bc0868019001e2f6c1208d5f144a2aa42b78aa482270294c9a9933022604ce32e813a822764cc6f940f38a1a267a052c6bb014a03cc07194e50df613dc0898133091a04ee2868fb08267038ca7284f730721904a778d3706421bac2468f411ba23ecc4cd8fa71b0e34ec7ab84af02f22d047dc41139f36041e8aa81070e0903ce08984fb1d862edca018643110203ca089ce9d021f043c2468e5c821f13e472e40f3a4aa03cc07bc50d1a9d03ce27d861d10f203042bf85671641029628699350c2e1aec05280a901e6539437d84f70676043c08980f722d9044ec9a98392a9a1904288861700861aeca77858b1a6e412475995890a12007c12981130d5a250c3e58d68821f1aec37d833b1f6260e428894ef0b1634dc7599589021e1422089c6b10f4a2acc5048d3e821f3e6c190894281e702a407986bb0c2e1444385851f09ee64d419d8e5d004a2c4c35d870b25e61ba43b18d11020f0c9c94e40f38a221aecc9a804320ea353c7a7847311461f92052d9350a22185c052864129ca5534c1c870309ee03cc8b68fb101ef104c97540f38b1632dcaac40a5b26a144430b8043014a03cc1d9871700ce35e492a851f062a13dc60284091ca503ce3e680a501961aec19d85110c2e010c6a7858b068e51dc82f83150f1262b4079843b2bb6415c319863b0f1e1e8c0a3869117e6142443489bb139217bc19086bf0d364bba079c58b1d660d1ca77804309ce14fc129801f042e142439687a30f0614f43bb40a5b26a010c03e8d1d0a22185c02180a509de03cc6a740a58196009410a807d326a144430b804309ee353ca77858b01e63acc2df85bd0a1225fca3b9653028e130c0528b13004a011c03e80f7034e) (q (ReplayFast.packedGroup 6 0x405c3d28d490b7259e4214413fabde461c2b991ee81df03bc66a40f3818a0064081824d009a01fc00386bb0286045c10780f3123e067414186850e0e178c50e8791027e2d6c5ac87e50d7a2d7a079c20f018a0064081824d009a0a0c699831b01e62c72141c0f70099083e0a1804d000e1f6c06280190206093408b807f041d09c68b887cf24f9050e1a18227018a0064081804d004a001c020814304e20a0c27b850d244606a48ea4283800e0d0c1138041028609c400c807d018a040c02684ef09e21d2c2a1992d050e1c1c09f82832bf2052c0b28e6a850f1d2cc96950f0c5261a418d827d89f22c720a1c0930686089c03e80c50032040c0268025000e050c7ff95ef04fa13dc2869223035247a473591e70d0a02fcb48427d808200640498143009a001c7ff807d018a13bc278874b325a0a0c98a848b2a1e18a4a9b82bd28e621849bc95f323b1050e00c8093018a040c026824d028613dc2868b1d0636214c99841438686089c0208019012601f4026807f000e13bc278874b0a8664b413e86370506051c2d0814323410a0e02084f10686089c02680c52bde143476a80bf265d09f602680c5000e48bcaf793371dba306a138c2e9013e5a3cc1694ab02fa101c281859906560e1434b82b9079a58e2088c6030221098e38483de849b014c00c82850d763b0c27d8643001e31dc126425d850a656c007803505ce4e241438c60834b1434026413f860634d200cc25d000e013400c813f034a04ea12ec007009a031400c813f034a0d0c1138547291224b431b825d184e09c47bd425d8e0e01f43428fe71d5231fc6e889dd0a2e54f20d2c7070686089c35d8ec30bba2edc27d92fd0c6e5d4c28885431102149c04e8623034a258c12e825927e20dc441f8bd92c961f5c3cf425d95222c1441098ea834b26cc415883315fa143476a413f8d76001c0268019027e04ec383807f006e177427d864b0a2220043ed81a514b6293c32f8a58827f006402680c5027e098c7bd802d1e823e340ae825c84c7098c2c88007003204fc08b8707009a031435d82ed2d22178c7f38ea9202e31fc50a863d075a3dec13e8fb9119e277213ecf4726260b7c2374263803204fc02680c5000e1aec7bd826304e33e34ae581a91ead098e3838343044e01fc34282ed2d22178c7f38ea9202e31fc0c493b73066066c3d2829b05220ee41dd855f2bf214fcb79413f8e0e013406280070d7600dc2ee8bb709f60a0427f85110a4e04fcb3f88810c3616dc88e8a5311b215b452e425daaf60b24c4540198032013472e804d25fa024c037c50d2661006600c804d000e1aec72e80371d862edc27d8a9b325e048cc46950f110218a40379807049a0a24337894f12e62562126cec309f600dc0918bb704b22a24b69996680df13ec5db803700de003c00b9683049a2e3c2d585090a362c7c32f8a90841f069450f4019809a083c00c8e5d00fa013400380371d862edc27d8a9b325e048ca878881327e18a415c82b5080e04fc12c82891bfa0dacb41866f187a2e3a12ccb39001e2a4cc038663152d04fe27d8bc5223e293a00cc20f009a031400386bb1cba0d0c11380371d862edc27d8a9b325e122ca87993f0e3618a40c482b92a6e1034aa28591154e0734483836f079e0064022800f07da0fd409f80fb0706051c2dd95c70e1227fc99d420f809a397403e80c5000e1aec01b8ec3176e13ec54d992f0916048ca8788810c520964144837306ca5a0c337971f1522093435f820e84b33b0c31484fb006e048cc978bb705d201f4038995f001e011407d866f300e0ed41f68923065e1fac3848369286e39244ff93f7028e571c99d40c5809a01fc02e8007018a1c1c2c086b90c82553417f8bcb2d2662842da83bb078e1d5c3ac8e8503fb137c21440c5809a001c36040938a1e0136026954f03f901360fe8225009a096408180070172180c383809305fe539435c84f7018a381c71840c58172167c0298117018a03e43d788a0812707f40268259008e097481780290fba024a12ec7070d0a0bb40c4902f0052011c029959d20160c6c36795aa8127024c437888309f256aa12cc1fd2a9e0956003901c83fb15940268047000e00f448d81272bf654249e48147060207f45fa931504aa09642cf93c906024c54003812717ea014c08b803d2bf6246c35d864b147249f40038053022e4ae42538655132a45c212cc741251e315c9654255800e0a9489c9205242614ec31541fd8a16013412a8127007a57ec48d87411d22011c029899f2b56215c9bc83e7012507eeac183ad0e9e5c120f9d4fd298904460a78e9681f328ec517851d146903160d28aad143d02969579318809b029448d804d044a03146de80f90e0e043e17f8e3081f3029448d80c51cae02e2062c91b0172038c6b740b78a2241d2052c04d014a049c05b8f1a817f14443998064816f0894093859f000e3b0c5db84fb0a8602dc05f80c50bba1c1c28885271102188c04e8e072bf21e7c3d087d708221e32062c1271add02fe02e859f000e35bc2ee8511100240f477f900720b2419c454888b2f8502de27d80411d862edc3a58225024e167c00380b7013e02fca8785dd0e0e13f42888c7f0a4e220431187a11c0e64da05fc71b0c522a9c3cf832b081a3aaa05bcbb70a8613ec7618225024e167c00380b70bba1c1c2888c7f0a4e) (ReplayFast.packedGroup 6 0x45c40d78ad502ba11fa09fc0610a1a419c56a8871112e3fc40b08d8e8213013409f8e5d0171025e68d87d50e15018603080970171024eba6833f00cb0f141da8118801b042404980650019095646b817b013e0e6464f40658642005435d825500ca054c13e97491d8613ec17c86ab2ea60cecb8f427d809a3ec212ac51104aa5d2476184fb326109564f988d7007201e435d8d1d02fa064c044824d809a3dec15f8f8c832714443b286850c4a1ccc05f97c482fb01346e8406591ae0c8400a86bb00ca5d24ad08bb709f60be42c988810676289c55f856f15790196026820f15ce3e9a006c09302120034026806501c656bc7d8406593e602e40c992fd1d862edc31b854302fa144476992791daa0afc032807d256905f60038c0f0bfa06bc56a92792b9621b4438802d05aa218c44b80831bce052c8ea92b502fa4c420c9c04101720c8402680150d76064c68e8f7b05aa09341478dd11f6262a413b8fe71bf509360208d1d009a240c10785fd035e2b544388dd1112e62a46f38fa6841f01347d9400d812604243018321002a1aec107800d29ca0cec560851d3301083e4f98321002a083c7618bb70c6e150c375850d205e38147038ddf04ee5624b2580b720ce06bc56a8ae72c6e21cc82c82bd11c61e9c7ee846720d9083e02681f58a1a3c6a0c9cc151285024e0fa81090642013404997cf075606940c98fc7262a180c2568ae702ce57c47e68f5f0a222ad20c9c1a507560134066c50b1f61024e0fa807f02120c840268015000e1aec049820f019a3f1cad084fb028e05ec0c991e9262a122425683d305f903360fa81090dce0934ba495a109f60af42c9988f001e011413980cc849b04240fa820f00fe024c02687b31efd083e190850b03fa5d24ad084fb057a064c2c9988f262a003c02284ad04e658d49c941fd809a2fb20fac1f50172143c0fe92fd266107f60268fb483eb142c5fc417d813e05f4203962d096e0f341e38384827f013472c4109821204fc00a813b2e92568427d80e3057a0be40bd988f008a49848dd929d0352212a09fc109027e0054975815380fe1d0209fc10902a604fc0d2d7491d862edc27d824127ae003a0a9c59f002a072c09f95a11d862edc27d817b03264f5c06980c325ba003c2b0848b27de0a34acb83b5296a01a209fc04d002a142c7d14109821204ec00a92fd25d504ee00a804d1f35042600a850d2095003634282f3001a0854ad285111fc207d2083c511271d0316bf88ef12bc2027c0bf840d016230b2030c0150a1a1ff2026c0c5009a041c03084f9118e022400391fe809b041c0268061054a001c388850b070d041e0308015000e4862062c061009a0952030c061020e03140448015020e031427c804d01264bac0298015051e040c0038109022e498413c8a228213040cc888603008e005405588d725ba059caf78349034e328c9d1885910ba229444b8c6d0e1a12c43818109235e592495141099d5a01e41cc86850d66397c05f91c0820f13e4062810900c20eac00a92eb0206014c00a80070c0604fc08199110c060054be7810725b9042606284f902060134049813b0642541c39b841310da21cc4378871114a22dc44188972b56017c0028109228a142c8a1410982a64a3c3738c9b0212496cbe0927082a7339c1a8938b0a1649740a1d7c1262904ee0818053002a001c9758603027604fe08b80f90dca4bba09dc103002a644409d98c125b904ee3018103002a041e0b395ef0692069c2858830818b018402680152095024e2cf8740809b013406284f900fe01740298015000e024cad79014818b0134012810309f2652c58e83270642025c00a92ed1fce4a7204bc0151d39013602684f900fe01740128053002a1aec04986fb0af6054c0834093804a0054003857b0a0901360128015020613e4286994b163a488c190832703524bfc95091bf0a22165c50a8db280331c1c1cf4015809a006400a824d0686001c113809305fe1904aa68d370e0e26bc47a86b9314262d434085b5136602a46f083bb078e07f2049c24d0032024c7da404d8032093409d804c8033013406281030286025c00c80c502060134012801509f2488c0d491b3004a488c0d3994b0b22143c95b85111d6a0f5c95c40978032013428692b48033005410a807d018a040c0268025049a0d0c00386bb044e010c71f801906f636ec27c8b1d3296488c18d81a923ae3b64624868c8033005471f8282802b013400c80c50206050c00a9257009a0064062810302860054012809709f212e49114097812604fc0268019018a040c0a18015004a011c2c884f93296488c0d38097030a4fdc0a080a70816069430797f7257106961a182271d424b44afc8707309d025e7788591034a183c2889785012e17a20d2d3130f9e452a0a1c32704f904fe00a804d049a069443f40f3a29a23349684015818a0064081804d0686089c04980f302860a24107901705d2449c09f858b0c1e14447598aed2bb6305c46e84612bd613b427a84f7002a632c58e428981e60d0c1138007041e03be0c2968d01de0a1e0538b0e841f093400c809301e6050c0628103009a083c34282ed0e0e062427c8b1d04e30c6cace420f808e09c498a4143818a040c02680250d7624b427b8b1d3296488c18d81a703523bc48ec868505da1c1c7548fe70d6a1ed4cb884a123e6))) (q (ReplayFast.packedGroup 6 0x49c288860f1402013408b945d0a1200f417593c911b262341b980cf147a19c45114261867a07f405282611236049cb52811732d20724003874d2a12051c1a095ef065206a48f84341800e3f3c7c28fad1e9606bc21042619236098219ec1fd05120ae2198c4f932950c263808a0082ff5b5c7878f1916663c5206cc51300f616440bf8ef12bc258240e693bb079a271413e80d92f3e186c22e41fd83fa049c42880a503fa045c38085130a4a2804a2e96a5123600f4a8482eb11b258442db81c92e0a06ec2ac82e9061203fc10b81030d1e3cec79f8f4711a63cda184cb7116d2158c5b542e9835206bc8eb41fd90a207f41848513014a0a241129489001a07244ad8f1b05d20cc4a77863b01da381c49e8d40866300344ad832982062882006c5470a2616440064309814a07f417ec58b0c1e1c042898547291239c45e095db0e8a4ea417e8bc70bce1f7ca6e42fd81ea071c2ae833115d507f6144906903fa0a2480541fd851202940fe828905f90c0607f81031e190bf678d90072bea3fc2157c607175107f603d859103fa0aba169c6ef01f10abe28985090d0e3c6c7f88e071c0a3c9c82c8103004e618408995ef10b2419c42d889b0c1e576c157902f29de615c9d441fd8e023c6c0fe8ff10206340483341fdb18a07f2119c32d0d1661a431693ac814b08cc05292ea852b13ec289937d049a5e82119c295014b0a240528233000e0084428907c8467029414480070a16008442890868043049c48d8020814b029499880a50466049c10b81171236001ca8493c905d6051c18082fd2bde0b4c27b893505ce4d7a17ed3151fa63e547c18f490e020e4c29d887d17122c645cd42d3a62a54240a386031d2a28bc51a95a90a2e21741288897147e1c342138439145628a41d2878884670294144906883db180c790810303ce403c03d8007210e045c7fc8e6f01f2058429d800110b2217484088e9112e230457a81070b524e043868233034e202c2a786d50c5e4222052c28905a6144c380850b05fa246c0938935007a045c04393b10a4a13dc0a3830104a23ec42f981031d2257bc51d8a3f2b521a5442e8a37112e560c0f68a29101610e405242fd8512142c83242f3947e1a5451b42ef8f321e4c05241e78352053c23e81e700063a1c44a42e9820640bc805875e85a7001c16982e70a1641f2173c0791236049c01e808727620bac180819f05c3041c02e988d2e090b4e003850b20fa3f249ab803d2f1a57ba15cc00720d50abe31a82e0855b14542cb817b2a2a328214fc15d02110a2674e850f0512214414142898a1e0a2412a8fb5053706a4cb6428981ee143c12a82830e02089c7da80252b56216443182890c1e162ccb091d9257207f47389167262a0a461668bf285130094081994b266d0a0e003933c84fb164403d89c5328d095627c8fb4849b1bf43114213800e17f48ed8fb702062b6a107c50d26ad07f603d81850c1e530c64e948682fb03fc1098f3c818b001c6a995ef1f910176cb98e42809b3bd407f8f4a802b01042a388ff018a5962006c8ff23f65962003c007001a0054152807f00ba038c0264007800e00344218015802a05f4026800703fa00c450b8089041e0034761863323fe44c49058995244d083e026817d03fa034e17c9748802b05f410781fd009a003400395a102f65d2415e808911ae005401c80791d862edc27d86af0d564f5c06980c3311e148c2b0800f008a1444247959723fe0ed4645824d04224e5c0348528849b0034003920a809b001c026800d1ed1083e0be8039159a07f6285800d000e48e20bec00d009a001c02e817d0a1a038c788417d800e0034048c50d012104fe2cf8165155d04ee25684c08173144412a40618dc6666a006c00d002a1aec030803d027e02e4ba48ec309f6038c18682f90d56048c319833b02760c84b8f413b933a498205cc061009a02e40598fb08173001c08b80610c0604ec05c80ff0002083c288817d279613dc37580f882fb00f403c8d1d02fa1904b0d89190499000629d816101fe58040008108827f003403080070d7604fc0598097976e3b0c3a580970e56153209fc00d00c207f4059827c817301347a04097976e3b0c3a584fb2b425d2401e8079198665cc121811f0a9a4b8c183823b048214bc39a819f001e144433783b51246105cc014061802a018404b8511017204fc27d80e30a6a28546ef413f827e02e635d8015012e1444030828309f614d450a833b28a63b0c31e87692ea6038c05c83210a1a315468d869d327a277c2e0866313c50a0e05c832100c2001c00a8097009a1aec7a081170a2203fc0ae8a27143e0cec7f38a150b2e067205cc061002a025c28881cb02763b0c27d85350a121a7468d8df2812f018404b80b9027e2edc0718539205e3fc48338161005e042209fc04d1e35025e0308097176e038c29c813f06422444141815d021249ec375827705aa5572141c321227e45bc16a86eb138504fe04b8bb70a7200548aa802b02ba4bb4084c0ff140d025e030804d0276083c0be85fd035e2b54286886d10e209f443188971bce025c3638641307253bc69b899b1931025e01682d5010605747a040618aca04fc08480610642005435d850f0a1a0a0c27d93311db6025a141c4fb0a6a144401b81dd327e2374c9e833b12420c4c4dd413f80c204fc05c850f266e) (q (ReplayFast.packedGroup 6 0x25521b7c401071a3d721b4c1c906863c6c4ad832904f6665c9ee8a6086af01ac97e933100d6143c1ab424d8a261484126937c86af4bf4832431594e6147453b42f38ab203b4b6342618352242211cc6f10471078e13a88d50461076653b8a6106ae29aa067c31503c62a8a035c0a5068601ac06781d9067a096408b917104c20bcc130810306d2180c8b6436989ee0dd21a0c27b058a5de219ec03d00f2144c2c582350c1e3acc1b441d980d645c419e806b03b10cf606780a500d607b408b996903920cf48c38f49035e0ca219ec03d00f2144c68e834106de13dcb4d8f41020639348b7860b06790dbe7a0810306f645d21a0c6fd0c363d04081833d224a1bc40d48b6e85e7040cadf41ed8a2608d414a41d98a1645b20b2c1d91fe245bc7a081650206571a067c06b019d04262898d2c80d7029407f806b021207b417983410c06058429d83a304b2045c518997314360dbc9e5933f09665fac5618893112a1e5c42d8883262a543c12a8be92c163d7a1b7c3a309ee03e437a8fd523ee011c01380592a2a215c68b92d8868307b4035933085e707b403582db97f24cc20f6c10900d603fc05281ed00f22bd412c811705b6180c0b0853b074607f450d8a3103964c641798b5703020de47b142f3b2e65b241b782f306810dbebb7931885e713dc27382f301f10b6e07f8a1b06de181c99a4259807a0d0cba48ec3176e13ec50d8a9b02460904bb7825915dd07b6084806b01fe029416d811703da180c287900b06e907b616d8a1b022e03fc4cf81ed02ba41fc1bdc6f10c0e03e20f6c0ff03da287ca8a819c85b713ec29a992532c2142c0f6815d20c907b607f81ed0a1e41020f6c2c5063a07b4b8b88b5245907b6287907e821301ac07f80a502120b6c0f6837b1f9a4d54c4081610a7647bc1be931519ce224c44a885b110613e4b05437b80024cc20f6c25500de07b483d410980d603fc05282db022e04241bd932f0c06058429d83a303fa4c4c8eb837d830254221bdc0a501fe01ac16d8117000217f41b7c99f06e9042607f836f06f6180c084437b8a1e41e21b7c0ff0bfa042651a86230dfa042216dc06b052903ce287906480d702941a1806b0a260b6c079807906fa65a41b780ff1f9a3d7c2fe8c4086df62041bd91ee81e70b6c289806b022e03fc052893901e6162c30796671402286c8fd8a350d96181c513831d25b103ce03582db022e03fc079859103923a2451040f380d6029416d851323f60dbc18e8f9501e6410a1b7c2db00d6095483487051f690b6e289806b022e02941a1836f00f20b6c1bec58b0c1e3acc01e8369b2d23474a4394852e0a0bae3a280792cce1a1c57a860f0b160a249d482eb0f790b6e0529969039203fc1a19509033228841b481a91eba4c4c37884f904f612b416d949130c10dee01380ff06610de627c83758de203e21b7c51300d6045c07f80a512720dbc2c5860f1402286cb3391fb146a1b2c3038a27063a411c1ba8f9886df01ac052811701fe0dbc0e48a21035206bc4ad8f5d06eb05741b8c2dd12490dbe07f83430b2265841b7903d02ba0b7450f8a25030a0c521b7c9390a261644284831d144e1b2c084436585862492084c6f1147501ae28982350a2602941a1806b0b16183c8fd8eb31d862edc27d85450a7e5fe468d876900ce521c1a887df29fa0c4c21789c7139a15fc4e0406b80d6042407f9069266e47640ae8478821313ec5db8ec30a2601ec2c88509021264fa035c513046a0d9427b97f90a2602941a1806b0b16183c68d91fb1d66019c7618bb7006e236429f948706a21f7ca7e8313085e271c2bf89cc86a3183c2c5947f2f0901ae1b280a506a2072427b97f9176e3b0c289806b141e6582035c03711b222041a18c25035e0dbc1b5810900d50dbe440803709ee17f40d7836b021264fc0ee8313162e1ca43058c3a821314fc29c863b02121c64392811286d726942b689ac86a32edc29f85391d8613dc289835086cb144c11a851301fe0d942c5860f1d663b0c5db84fb0e9614fc68d8067290e57344b4941317de17a21b2c0a50a263b0c27d8bb70a7214fc1a881c92ff21d2c3b48881006e0d94c9f81dd0e520dac38d836f00fa12e44d0436f976e144c305887886d70d0c14b82c506262c5c4e0860b16110d9629f85390c76042438c87251296044a1a8c07b0b221424344993f02130c44015815d02123b5c76c94fc8623381470394fc84c3142c7a241fd895a1e6456141cb89661e4c56140cfa2e2143c7f840a5800e033c05292f082fb001c97840a5814a033c0fe817d0396599c3438af50a2a162c756826119c2044c30797052bb60a24a6e874527520bae37e89e90fa24954bdb4261acce1a1c57a85150b160984a43860f1d6505f60fe80a527a2033c0fe82eb014a0c441b281c9022e05f41a88369835e0cf430d84b109c22d9a1b2c1992a110d467d091c13102456a19ec5fd035e2db2188c0cf05d605f40fe8513014a0cf42c891fb0306072c75692dd01160c44a7783491c9637343878eb886931644284868723f6044c3b39442867b072c28985910a121a1cbc89155067a13dcb4d8341aa1e4f2a19ed261005e4bb4ca58f9a85d702940fe851304690a260cc97912bd6170a130d70503065944bd286112bd65daca6e41fd819e0a2482540cf814a001c0fe833d00f209842c5992f1236) (ReplayFast.packedGroup 6 0x20a439c87ed07fe2902051c0cd018211a422a803f0192029403d8343022e4dac0498cc1014603ac0a28ec3176e00dc27e874b056e2b4439a40c5800e4ce400093328183029401f80c9018203340a580ff000e107c51684b30956031408f8135144206bc1079082826b048409a965f145629043bc86df287d07be76184fb001e22049f88a2f146615b451e40c581fe001c5db8a310a764d5c062907c81830334003803f019202940c2807b0686045c0498cc11d862edc27d88810e9665cc2a685990a5e051420384612a8a1cd40f786230b4603020f7c1ef0a36601c06041ef9bda0d2a0f0c32530c906162fe860326ad0336003803f0192052c0bf80ff019a56f20bfcd5302c241f20a5c0070283460c2868ffa819b58b406480cd1d862edc3a5824332e615342978618819b58b403d892319823b0c5db84fb006e1d2c121854d0a5e338c2b08407080a0734b5994e1154e091c10f40c9819203340cc93d4819b03240cc803f019a14442c5860f0596530c3d88ab30a5605fa066c0cd01920664ad08117000e00fc02680f58392053451040cd81920664ad08117000e00fc0269791014a0d0c482871501ea12cc30380cd0c1e2e2c1928140819b1c540648199014a0d0c0668325111e5d449fb8453002632fa066c0a5000e00fc06497910332568402689050e2a03d42598117007a236406640f5a5323f5c0f192da819b0d0c482833b0e2a001c5c68b87063a1d8c96d40c9807e02941a180c9019a06140e4814b000e05340cb8a4301ea143c841908b0bfa1bcc0efc3151259052e0a580c8830b065c16587b10e1628020bfc58b0c1e144455983512ae6522a0a5c7b10c3639d207ad087029647d2066c0c9032e02941a195e11de21c54066845728960b2c49140cd819252acbf895e100f6065c01f80a506860334307810705961a44158845f0c4e647c2178a471556078455140cd807e02941a180c92fe20cec0cb85912c121c5477880071a421fc49dd8923085e0c4c07a946b019a05fc25981df25b60c745e8417f999a15c466940cd86860cec5bd8b7709662b12064c03f000e06b401f8007267a001c01f80cd01fe032425481fd02fd0336064803f014a0d0c0038591030a1c54192890d30ca050406680ff035b3fec287918a82831c540c285910a22183c16594c329162aca066c325030a16442cf841f2f96223cbc1814127ee1014229845708a2138c1f587ff085e2e045b08b83170a1cc40d68322819300fc003933d007e001c06480cd007e07bc0fec50f2e3213dc00390112bea64bc79141ef807e143c0f2c00701ee03fc8088479210505fe07b814d03ca2244287901127a6420a0a6c1a9035e47c207bc15d02924042064c03f014a001c06680c909661c54287908a819b143c7fd40c9807e029407f80c902ba0614c628343145a5ea4049811915763534bc1968d050e248a064c185149901ae0b3860301fe14ec0fe403f814a0d0c0358357007e0324066837f0686138430a87d90ee21bf45ef8e1b261a136c1db83e307de20f407b8af5117903de1a194a1073607bc18c87f8819b033412640f3829a0794067c0f711290326052806b06ae05fc01f8a1b019e0ab41b4807915ea1f04641810300a64f5451680c92dea52d403493152632181c3798af109f25272067c0a506ae00fc50d8c83019e1a2c4a495152cce03ca0bfc03f06ae144c03580a506860b3c03c82ad06fe2b9419c8c83070605fc578851315ca01e419c85c70f822beccb883630ec62be21c1d5a109f6164ccb88aef145a161457c43398dfa185419c437f8a2613845fb89e90fb218541ec85ea86fb0bbc69c436980f2065412443639faa0bbc7e54329807201e437e8615067206541c48cd8859f00fc1ab806b014a0d0c50d8c8309c2033c4a495150d4603ca067c343019d093627089e911a105fe30386031f9503ce0d084b5149900fe052806b06ae00fc079824d059e4f44081817f26aa04448ec417f83924c4c2568329035205fa194c50b23cd0b3e01c93d12626040c0bd8085057a13e413d82cf00be4d5442e82db912e339a167c4ad020613e413d805f10be22dc1b1424d807e040c0528981023b21bc07bc88309f2532a079c03f06ae01ac05280f3262612b408e824d001a03da08ec03f00a6047207bc0f720f1093602980a503920da40bf81a90a1e22e20bfc053068629aca5e832881e700fc052810306ae17f40d7898110e2225c0f584ad262a143c82c403f80d600fc0f693d117da3ec201fc03f06ae01ac052834303de0c64079817f1f020a3c13b8a7e81e701ac97e82db01e601aa0bfc343035e298c0e494b1019a2a8c2568e2a819b144c0848ec0807f00fc06681ed1f69033601f806b1f6a4bf416d403f80d600fc0f693d1019900fe1ab806b01e605fc03e9961042a00fc08ec50d049900fe01f8dbb1a3a3ec42a3800d0b1a163c0e48f1b17a60b3c1dd87570b5e04720bfc0f30a163ec4006817e81e74bf428580f285470bc410a808d23f605ec151436f8352347a0bfc50f02fd0b3e167836e86af0d5cc60806a83c7011c0f1437b863a58ac6c1437589f2079a126c0a50686180c2cf824d20163c6c081827b00be215c9bc837513021bc4840437581f2665c9ee8a950a3a2a3a1abc3570a1a35bc1abc35701ee41941abc0a506ae01ac47f81970a8e530c0e48369059e))))) (q (q (q (ReplayFast.packedGroup 6 0x56cc056803f02ce030483395ef03e900fe00d867f00f6144c284859b2b661be4042809f007e235c1cc803902f638546ba806bae7605bc616403f810a006c33f807b0a2614242c885990b361be4b6195b3015a01040358d1d1b021ac405293130f5e00fa052c50d20b23c6c05287af026a3cd4825406b8082027c28986f900f6038c2ee84fb00d60ecc1df8115091e0eba056c01b0cfe01ec28985090b2256cc06080ad26fd030628986f901c6177427d806b01630ecc1df81151b55029633f85130df25b0c3c88303309e06fcb3587452c3d021600d95b3010a029401e8a57262600048b040a5810a029400d867f00f6144c28485910b321be4b6195b30a46607431180b126261ebcb668ad709d6518a058c00102c9021605280850686006c33f807b0a2614242c895b30162030401e8d7514ae49c46be8fab22ca13e4017973481833f149898ca702062fa496481e3251902c6052801b0cfe01ec28985090b2256cc37c8523015b13dc832932f1f62040c012994a814b006c33f807b0a2614242c8859901273b0c5db863d0a99021600d80851c3e553c96e4085810a006c33f807b0a2614242c895b3012602949898aad2bde000479f40a5803619fc03d85130a12166437c96c32b6602941138d81309e075a052c01b0cfe01ec28985090b321be4b6182271b02613c09f95ef1f35024e042801b0cfe01ec28985090b2256cc0499313155a57bc7d54093803619fc03d85130a1216442cc86f92d8656cc1138d812732613c15e8f9f209e4bfc8ac80471b71021600d822700d719fc28986f92d863604761403f8c46607200dc007014a00fc00d80ad012601ac04280b10182033407486030a1647d47e980f382060dd2074c5c7095a001c7e491eb1902040c07940cd895a033428581448183029401f801b015a024c03580b1000e56840a380970c06142c13091f4812f001c999408580d6024c056801b007e02941a18007033e56840268117010a12b4074814116a213844f4861516962d5c0d4860323d50216003932323a237ac8b4406b815a01e400d806b007205ec04280970a22165c0838ca10556577a04bc097014a052c2568093007e001c0a2850b1fa604d49af406b812600fc00380c1014a00fc049814b012e001c026806b26b63f4c067c0cf19cd01ae0a580a5007e024c04b81410b2e001c02684ad003601ac7e48027000e3f242888117068628b427086153336209c4cf85ed04f6069c65e4141895a001c060814500d605020a2c0071f9204d49ab4097812602b401f95a102f6025a0a0c00126bd02c600399512645024e056801b0126144457280b0823b0d0c19d84ad1ec23e5c18e84c081d3057c5f840b1814a0d0c00d80ad012600fc0a080b101d212b4003804d022e280451681450e1503a628880071f5a4744c408ae522d1024e05693d1007e02c4003814d039205040268092816305040568079003600fc0528343000e631c2c8818301d2144430782cb04923acc058804d022e0564256817f03a62d440af8f4b023a51ea0bfd4c30c1e14445fb881f2916179a0acc0071f5a4c540ac91688163060cc6380b10cc10566003808b182e0af43788c19256103a60a080ad003600fc0528343000e03a40268117029612b40ac815f231204d47a5415983062d442708bf72962186c73384cb16ae2d541f0856916b9052e003803f00364c5a0a0d92f028105164f488272f090506052803f003602b4ba195a1032a05042568343000e07240a68a6b00ca28342fe8a2101fe46220a0c007262d04d608185fd035e2604ae081ea819b001c98a91f506de4d7a064c00703ca3fea056c03f000e032405690868193143c01f82b8815b001c01f850f267901961a18a730c36320c6e1401b8036630403240a3800e3f240818fc92522078c9664065807e032400380cd0a1a001c285908680bb20a44128a6b069e29da00dc03f000e45cc064801b00ba00fc052800701fe019428880ad014603143018deb23ea0de47b040c59d323f22051c079014502b6064801b00ca144402e8079007e045c051d7231d862edc3a599730e69024e08b8a2080cb00fc062405d807e001c0a0803f000e05640ce80ff00ba287c2888159033a56f45f78ec3176e13ec3a5811f0a6a153429585f10bd2185403287e480bb00fc0038159033a07240a68a428037032401f807b0146006c4828be905c1006e01f8007035a024c05180c9007e029400380ff02fe04d400d95bd08d2289402e86030a7628d430a850d210e072c845405da6b60b7483e401b80f60d0c7618bb709f602b4083874b0486017422a84690a9a2ff42978c710ac212640e19193079e0acc1f5801b142504d6003803f019205fc07f8093014602940a28a2d0966052c3018a350c2a04d20a5d35b20fa0dc47e441458b2e01ec1a18ec3176e13ec083874b00ba1534203852f0ac205140e2833f2ec62a6a049c0a3007e02941a18093022e01ec0648ec3176e041c3a5805d0a9a5d8c0dd41358a1a422a066c59526b502b603d8ec3176e041c3a5805d0a9a101c67140a3819200fc0528007014624140c08be92b42013408b80ad0183460c285918a815b0d0c19d8007015a05840008b4d063a4b4a056cfc9259a4a4402380ac8147001c01f80c9030a02940a580ff019a0304236846508aa11a40518a35147e28a45158a250c46) (ReplayFast.packedGroup 6 0x59940ca93990d6205fc0c184b502c9065631b9665003a01044f9867f0a261be4b61937f09ce2b843ef85db326e630cbf34183860611ac056902282ff02940d040e180be006c018800101c20456c0e85130cfe01e428486f92d86389c1ed89f3024e235c01c8d1d2a8e36a46d28da70c9a59ac17c8115027f09a4a0841158dae1b6c6c48da904d6099c6d3802281c3006c070981c81ef27cc33f85130df25b0ca4485470c6e53542de87ad02b1038600d8031008227cc00081c900be19fc28986f92d86038409f8623127a142468e83db2a8e1f4c410964b0e5a29e453785310ac629c2070c0310036038428986f90cfe5224ad7861b02b22b7c6bb81152cd637dc0fc40e1803600c400081c90cfe038409f86230f22068425a8a4281c3144c37c867f2912186c07040f5890a05c2064c985130e158c4c740c5802e00740bf898a815b144c37c867f0bb21784284896d02e1029637c867f273211d4358404da5fa00c60008007014a03240a380ad0062013407a80c5230644a47a586031d2d031600380c51bd6476a07ac001015a00c403c801b007a03d468e80f6823b3e9408e8fac81eb000405280f5006302b40648001003600c4c93819e806302b4018801b2d5601e4052817d2e922b3419d81830a22162c6b18a008307000405280c9015a066400381c9029a2994032831d0bfa4b4a056c0c9014a000400d8007033a066c3dc80ad022e01340c185110b165c64aed8ce109d224e42848d1d2c85060e00080a5015a03d6003804d022e03d2056c01b000203240ce80a501c62edc29c992f01590326a8480c881ef14442c5860f19c22b3c28440c9800e0294064800101ee06540c181ad8a1a001c8f58fc909f20a6a064c001014a001c07b81950036024c76184fb01c62edcba9852b03060324288945313f61dac0d6850d230506b607b80ff035a2d4c5ae856d16a906b6ba69385177d03de07b9470832b065400d8ec309f6038c5db80c905961aa468d40c98a72029400080ad800e02b40644195814a001c02695bc8307001c8088ffb1bd641f2052c001003619fc37c8513014a01e4284817b2a12037c0cf814b061a64a4b8281592cd505ee01e902b0cfe144c03c85090df25b0c2c5814b2e0a518c47d414b8a5a027a06fc67f0a2601e428485af3039029600d8001014a067406f817b0306045c50d883b032a052cc0e41958df219fc04f852b17321cca0c1c6f90cfe024c76184fb176e14ac3998c4f13061dac0bfc9870ada263a0bdc0010392029406f819d003605ec08b813f169603fc08183010a1a3d120bdc5130df219fc0498851006e3b0c27d80e3176e1c8c56f8d77177214b49ef8d9b23f61424b35830f083a005c154847a829724ec289867f029614220b2ca9f2a8e17842ed85df20462f745cc414b8baa5bca09fc1a9035e256c28691e6814b006c37c8a010036000402f80b9022e144c37c867f039204540cd80a509c2607481180158a1216b42c780150d61029628986f90cfe20ec09f87a5029600440ac939909ea02942da882e82b32b7c6bb96688297144c33f85090b5a16342d88559172d04fe1a182270cfe144c37c96c30d6218dc31e94d50b86139c9bf41158002072400d85130df219fc3dc86b101c32b7c6bb82e9127a07e205cc5130df222fa052c6f906a60d9c0b8405fa056006a00ac01515bd00fe4c1815b1341005620a81bf07865042000c01b007e005401e8a5700020f741cc817b2b3e20e4ad080b9000e05f40a28c1d014613e4081800701c2017c014885d05b649d2051c0071f6d000600d8015007a295c01f8007014a045408b804d2a9e00042cb8511142a04fc02384f9014605640a59169229e09ec0b1c4ad058265320a5c00730c2052c98b4159800e4b748af814b30c1028e19d800726064c8c05192cd12620c2c2e6413f86763e947cb831d144d0006003813f02fa13e40a29173000261840a59312828b001c99184ad0289052e301853b02c2216442e88e910b6225c2d480b508721c3208ac0a50036005401e8a57007e01ecb5580e31d862edc27d9749012618f435286ab0d5e047c5c982f90a5e1ccc311833b02fa04542b0800f051a4efc1d083b52a090456ba69385141a0d2a052c01b002a00f452b803f00f6001c2c88183328a0294acf838f132e045c026814b1d1613e408a80e082973d2c7d6867d1f0904fe0038f4b1f9e00047e44115820e183c49740e1808e001cca594bb2612235496940a5ae86005608a8015003602947f38dc4814b00542cb8007007e029400d807b022e0134083860f2fee0ae4b8c813f01c2347209fc5110c1e3acc7f39643027e576cb1e88ad0d4e096c3fc4015807e00540744135800e033200ac01b028204d4ad78014826b00fc0528007009a04d20a0c3c1077a0734b67413fa9de1904aa694e51a6e266cb2181630a121464bc08a1e826b001c7db933922e651f419840a5814a045601f80e9800e0ae4066c50d2665029600d807b014a3b0c27d81070d3a346a052c01b007e001c05280e3176e4bf429c80ada672001c8b98911053d029601f82b8810b164403d8a150a121524613403f80f6006c33f86f90a265b0c28485990b2200fc20f8085205600f46ba806b013e13d468e8ad6813f5c3c579854c80d719fc03d85130a12166cad986f9013e0e640bd8e1500d50216056850d0036)) (q (ReplayFast.packedGroup 6 0xc430b85150fb21bf4825827b0de2013481e807d0d161ccc13695470e26067492a8c7707e60ee45ba8c950aba15ac646419d8fb210f441e84d327fd0136162804c803701740009935030a006a0cac50b20fd0616287800100ba286c2c59961326600c4c9a96d7033a06540d086f3030a0d047f54185830a40f20d0c05d000200c48254195a5e63ff43788194833b017438f8000832b4bcc8238185858a3062078c6170a2a01ec0de85972a2a5a7457a860501e261ba0c1c16b0056011c27c94df10b2215c382884910c60a645f9417f87f60dea0b2c53b06bd017602e933702ca0174000817f0306065403785130c3a06120cac4f9004a4bbc8ec819384f6591a0c2cedd02e1060e000808f00dd05fe02e906882cb0174289906900023ed41a2806e80bb143c02e415b806e13ec1a28a9b327e077408689ef001e005c027828d0a120f94c2283da823b144c30e811c828313e4ba7405d8a16419c000815b1e36419480585130282000430e816520960174a44854703164f8c8368c11132217ec0bf827b051e2a3a0bfc58d062101760008e0702e23fc4013810100b905c6c5c811c82cb2e54000415b8a2613eca0e90648283142c0a0414d8e02144c345832d029a4eb4a51862d088a0aea0a6c7010a26658419693ad07b62d1c1328380828b4f94a7141418a1e00040479064823b01ecb2980f3aaf21a1c08940e19656096c594404d863a0132048c61d04f901765fd900680631c04c08401b8a163c7a000c0070036000491d401b81e619fc28986f92d860174070801b00f200f4aa78d750a120a3c04882f90d66076cb3596cb2a6a18dc3be81592a8e1cb40188819103a14b429896e8812303cc00d954f01c213e4000809111b64862048c0f3003600046ba91fe8037006c000809081c3017407041118c12033ccb040f38002006c0889234819f1a2c03c803d1a3a0bc49de8215294e0234199878b0272110c22d92e104ae141c149863b0c8653f4028838b0a5a14c429b40b18ec61bbc5d5405d80363b0c27d8bb710a21d2c067868b32c214b42a6805d0df2038c05885130df25b0c5db852d09f63b0c8d0878515bd017600d8bb71d861d2c06799610a5a1534345807d0a72214427d80370a26000402e82952b425d24b9197a127ae171cc9285df028e148c09182bd001e1b84139831b246a1b8c2f980f3243216a428588ed24a622dcb7f835a819f40ac42884fb003601740678d2b19b9033e27d851300ba148c00d8295324a23ccba4807915ea2edcad08acb1d861d2c4288001034a0c1c2a687330d96033c088c50b247103ce1be82ef24a5033e00d8001241e492490e924b24560c743b194af1a25024691a850d2039017600d800101220172061d7cf054501762a09020809b0d7445788b326f2220ccc796be803701740268079003663f4184833c80bf1b241a885e715d614acaed401b809a4f44000805f009a65a427c9237008e006ca6f92071ce502e606f950880bf013400081ed1ed1017600080072475013600380012476000402e804d00be02e402380c30a2a162c8fd860f14026074371850f2442484c335827b2ef1030e026805d00be02e40008513018619fc37c937f2af222fc27b883b0392009406792368187013402e805f0172011c00084f901e6465490c827b1432215c9bc850f2dde493205cc0010172183cc0e8ebc81730004289850f1ee219fc37c9579117e030a02fc30900020d0c113804d00ba038401284f901e60724289870100be19fc32c80b901ee522430d81591aee2b8441d8c7f1916307c067919b128d02e60009195009a017408b801b0172066c0b581011b6e20ec5ae876324a103ce02680010a2655e433f86c081d35c1caab40e180023da2067cb35197a29dc33b8a78818707247b78f671ee62cd437a8a7680bb0004026805d0a263b0c27d8bb710a21d2cbfc853f0ed6030c2c5860f19c2346c8fd8bb900ce5dd458d80cf0fbe53f418982e30721033e3b893c4818713ecbfc8bb70ed64bf428980370392017c33f8bb90b5616dc4408509274200fc062815b06d5017e00086c080bb0134000807b0b22030428984fb176e01743078d1b1d66019ca43405daaf21a1c03d814117ce044a026c001203900c60009218803744c4000c00700360004018805f009a017406188d72a9e038406780970c0603ccaa788d700f227cc0038ddb1bba064c08e40cfa3d63d848e891c50206033a070c0072a9e235c0c2817d028a028c08184f903ce476a061c00100be013402e81ad000e404479180e120f9017601893d10062006cad785472912017c003805d0b16576c5e085112c7a3f9c30786af2aca096c456843280bb00c4000805f009a006cad7892d09ee0174003814d04264a547e7802d305d017602f82b8809b00c4020801b00be0004003804d01d201e446b96ab2b423b0c27d80e3176e5d242c980c317262b3400785430d561abc2b0833b051a148c1dd83b3076a1f4428895f9191605340be86230f1a017453240e980be013407440e18206044202fc01b303a038400d867f0a261be4b6180310c1e18544f9805f00f2235c0938af50bbe1efc0b8826d2cd61ac417c98e12b01017e00d80e10c2a00c441d860f00be144c37c867f000205942eb826d0dae10c432793990d622a7c0bb8303051e19b20b2c6151076183c28986f90cfe) (q (ReplayFast.packedGroup 6 0x1c1c00080a31fc6025a011c06f0036001c011888d00ea028c00084fb176e64d4086823f110265c40f780a515fe15c4583402381464bf401140a58b0a15bc59040a3800e000400d807500de032402380bd019a014c37d80a31dbe3b8405287b9032225e2066c0cd0036001c8b940cd819213e402394df10ae4de405e80c90036001c97898df257502f603780c9008e01d400d8001000e02f4066861d1d8a02968b980a524fd033603a8707000201bc32082ff2a7e59f405140c9800e032400d8fb700de006c00380cd09f6000403a823f11e664d45db88811d8618744d48527171e1aac35480fb13ea064400d807501c601bc0038de315ee626a064c01b000e3edc00084fb00ea1c1c3db80bd803604d4037c001017a061c03740bd81920354023805300ea006c000800700de553c01e8089017a5554a7984f9051e3a2c19d80d704f60b94b5f831d10b2453c92f8d972561035e8af926b25ba404c8e240d58036000400380d5030e41aa06ac00700363edc064859f000e000400d80751d8613ec5db9935047e1dac08f87e320d602f4ad093c9172654cc0ff86ab039e4d02064c0070002006c04b807720d501d600d828300ea00f4000992b0a16025e00d8096814b1f3c98b40a3803604d203ac01b000e4cf400d80070a1e41aa037c01b0571014600d817c8047028c00dc001003619fc37c8513004601e4c08860d026e05ba011c01b00460004c0e86f90cfe188439e402380366074000801b0cfe1be428980230c2e1884028815912a6255c334895880a301449bf40638a261be433f881080a3188437c86170cfe144c28481bf0c3a056402880a5153e551c32783c32cd1014633f86f90a26187430b86210a1205649cc8063037e18b427d877d00a201ba031c5a708d6018a028c14b2a66535c2748da708e221ac13480d501d60142037c0750c42185c28986f90cfe05649cc811b09f61874a7f84f500de004c36c826d2a8e2a7c1ed82f728ea04f203ac6210a261be430b867f02b24e6427d861d2a760514181966900c72a7caa340238036607400d937f004605d400d80010c42185c30e867f0df21ac4b35851309f6139c56f8d77298e1054391855900c607fc03a40638022007400080c90366060c06e80d700c6368a0c1c07b0856255ca2b8958804705d400e801b0002188430b861d0df219fc35886412cd6144c2ee8935028a0c0c56f84e7082a1c8c2ac8023158e07fc4fc93350a1a41b2011c07b003e004400b8023122a03220bac01b0002188430b86f90cfe05be3588513102104dec8086f90a2659f430684773022061c03c867f0efa5104a228e150cea4e64a79817531f20c140098137027a01bc0b789a30db100ee01d883a826f314c24b411b8e761f9c36c407593f2155a037d6691c060f141da811b0405008e0d1807b0a1204dc011403b8f56144c37c867f1032495436c826d1b59006e000801b00f200ec0c38513172a00f403b9509017a53cc98a87c10102061412a81830c2e00c403a806f25c607ec1478195033a09ec0b2419d9faa3d247c187970c020e4c691419584aa45749348fa323865b04809406f8f824c547308195033a01bc3cb997c80df463403791f6833b1f0498a92f3254a31bc8e186012fa906567d18f951faa372c7af407580024d748c08fc7260212bc080876300ea28f20c1c00100362e540408077017a1f0401d93152a124cc4070818325dd061603b818702aa2a6a0c1c001267e1e5c30084af303505569e495091d8613ecbd082410eb5038603b8b95017a1f04a84851300f2246c3808851267e14940a281ff183e073a040c76b276e5c1201dc50b003600040c3803b00ee2a6c5ca808106860a3c1e880e10c2e05543b5816482ab5c149db816481c300ec000801b01020d0c6789961007a53cc03b818701c23872040c01b007600040c380bd03f65424289807704a22a6c5ca808100620a3c63792dd07a2060c9324081803600ec0008187017a07ec03b95090a26094454d803d29e62e54070970527961dfc29c99730ed6055404085250e020a3c63792dd07a2060e2499158810300040ff851d266a073c20a83c327ca02020aacfe51efd038600d800100ee00ec0c38a9b2a12144c05e8251007a53cc5ca80790376122c9db859d32c233c438081450a4a307c0ff8754815309ec026403b803600045ca851300f2246c01d93db25c65db4bb794f332560af473080a90a161f040a38001030e05540c18185302264d43718195033a4b3c3b180e0833b0c7402e918519d63f2a0cad123236e30647ad4185828e00040c281950f2a12bc02e92c90bf61d8c6cf81ff1ab501761fd805d11922dfa0cad359230a4b3c0db809b07f604aca698d82830b47b48f38795095e17ec3b18d5b036a367a0c1c001030e4c649569165239a1bcc18e809b1b0a4c4cc9a8ceb1f5505563e092dd18de385c69e91bf07f64a82078c799238d01be13d815480bb0c74025401b80ba065400d806e80bb06540c2805d0002006c07880313266162ccb0818322e24ae40b583648307470c8ae92a50136060a0cac01b20d1061602e8001326a3ed400dc50f003503863ca8b448037065402e80010c2e061400d876320ca1e4c30080e0832b006c0c2819482cb2a3c54b85750ad2160c5458a8d2826288a0aac10102aa059200dc01b00ba0004c9a900b030a) (ReplayFast.packedGroup 6 0x3403e868b2cce01b2013c05b00de003434980010a260234013803d0c12029402e818d010e2e54128828f023602be54c80a98d2626e4674934880bb000402e850b26850176052800d0c1201bc000805d015e07244998e7310da221c147811b01525f0417a8c2f05ae1d2490040af814a0174006806f0002241408d80a98a160004941923d26360b5c3788981095a0322052c00d0c12000428592f4804f02340134097800241bc83885130d160cb438086dd0f8e025480f8b95029902560d7809713010236006805b00de01d40468095007a0a3cc95800100de003408d8109039224cc5304095811a0034084805b00de0004818907120123c7416b96ef036e011c014827510da21bc65e889b110613dc118892d1fe6026c3cd80af04550236006805b00ea04240378001209a498c97b8f9d237a00f447c8029261e09e40db80010eea32f4c52915680eb0424289807d00020cb404786090e0224cc838901f20123c749d6947b10da221c3c381311fe6010409f948880b70034345807d00ea599c28a806f0d260004046834332c23b0c27d8bb700b6041c3a58535324a65c405d806d2e465e841bf85df13fe0352046c85125d101d60378693000201d41a1805b03da418a03ac851209a016c0f6406f8a1e0034000806f00ea044483140758a260554026806c80df00340378111004e01bc00699610ba2033c006868b00fa599c00081091266085402180a532c2163c2c694ef0a2601bc03a8e0f1c1641c4a6a8bd329fa1bc453b8dbb0c6216ac36685c880eb17443458001209a486c7ce94a7018602348ab8139310246f2037c00d0a2601f40008ec3176e18ec9718e0f1c16044c036400d8a1e0032026c513068900fe0008998801b1a4c000800d009a144c01f8079007a0634a798087172a01dc678930f04a23984040803110a21c040a28525183e07fc0e79349258e03c48f2405b8a2664d40ad404d801a000401f804d01ae0004026920d0d2630d40008513046a3e3c0939969229262048da404d809a016a032c001264901760008eba80b700042859324809b01340ac82c50a2608d40008f7d2a2e4ebc08d88af0de2373a026c0510a2600f40008701024e65a462c950914021494082930f03f624cc0e485b914f629a42168a66804f0004036401b80023f0c5e19924801b142c006801b008600040c694f3010e246c02d93b1172a47740a392bf25ea4c6c15e805d2691006e2898001207e41bc0378345058a01d478e400d80861a4c000800d0036009c27b84fb007e01e448d8d1d00a20254026891b00f21454021858b2f2253bc67a8eb3290a0d2417584f480a30004974403f8002418a013c00d0a2a148400dc00d0002183c992400d8002003401f8027003613ec0c080652f9e0254bbf804727a205fa00dc5130002147cb58892d0dc64d249a1923d257e006c0ea4027801a00fc000805109ee13ec0728065012a009c026d2bf0de202a2013c04309f613dc0729611000224cc00086f104f6013465e8027229102560008bc280cb00040c18f1c80a300fc28980430d26000428f84f109de5ac43718067276e18ec04a806500f207b40ba817d268648f48bb8051269105f603c97910226230c27087591dd639e477b85ff0fe905d67dd8dd502250196000903f203e41c483b801b858a006a01fc5130002089442887011236147c707903f203e41c48378f1d09ee2604a77817510da39c42a39489110e402431d97c329aa416c2de87a90e85003602180010be6003401f84fb02fa0604032804703065dfc9e897cf02ff24cc8ee92bf02fe4c6a0c1c00102b240fa0c0c001209a4f4497a417d8086003401f851d066e13ec27b85f300020394032817500f24ec468e82bd02fa01d495f417daa12010c9d880790a26000430d96110c165e6449981c909ea09040ec41758002407c8388d031fe501960008fbb1e3a3dac7de97912c2206bc0e4806481cb00048ab92f72436340c7ce403f80860034289800109e213bc31d8095007e151c83792bf03da1bc41628a511f7500fe00080430a26003427784f10c76025401f807903da03947498159257d03967dd8dd31baa182a01fc0010086144c00684ef09e218ec04a8e0f1c1640fc80f907120de044c162831d035e186c2db86f129ea039401f96370cf626b204ac227209a4bd47588079022500362f9851300860004112885112363c7480f907120de26040d7861b10da21bc83b888711061bbc04a84f7062a61840e4800d1fe50256707892d09de3fcc305807b012905be1618a5082b30b1403a413d833e2eb209ac1812b4102f620d83431ba63d647d48f8f017a12b41fd828f023631aa08fc0011f7a3d647d48def1f75046e13d82771ef90246289809081f70004075c50d2689028e34586f903b60be4b6196dd0145035e28592be81ab142c9a440cd80024d1498a8def23c10326b198872817b5ce4cc240a580fa2e8ca9181c680d7235c01c8e11061601aa051c6f927325114b3540978bf2174a04ad071203e1e1c80440758de22942037d04d011e41ba02dc18f2ed9014607e81af13025704bf440238a1e45ea00dc4b30129001e906923d00fa616a000c06f0a1a001c00d80a30002008cc999332804701bc0118047000e006c05184f9004a014413d805b10ae4de40009333267207dcaaf91da80a30144037850d00ea)))) (q (q (ReplayFast.packedGroup 6 0x3f0c15e87b912c502ee02b80a70192016c01580350686089c00980ef0a1e000496080931f7a4d2c0719284814f029c00091d28057016c0158001017613dccc89326817700d404087070192011c07e80570002539493b822f01264c3c49b92b280b7015c05d805b01fa015c06480010a1e2c7499483271fce4aca02dc057325e016a064c057006a0574009807f0192035c05581170b1600047d7932b01fa003499496650cb256cc06cc19b12bd035e01a80130002009c99540c9806a0004428932a806b00d402bc0011bc900d600092e9006a144c02b867f2af200048e981a9019236fc95940c98df2144c49b8ecb1bc6558202bc03500a300340434035819202a4028832102ba00ac0558001264e2b54287886d2652218c44380830f0e0b5416180570069032602880a90642000428793291fce37d407180571f5d02ee27b9718806b00047d7927723a64acc01a971d04a5015e07e804700564e5458e887310de243c44180570cf2199c36240a78352624cadd4093864e4e44abd406d8f921ba4be68b430952446cb458802802700046f280bb0126000430e80c90a1e01b400981a728f621b443180d7014e478206bc09301b202ec064850f00da004c0d3947b10da218c30e800131724b7c0bc81b901025fdc3d2826f29ca31249878169136e2fcc74782d900ea57e4b48926280db1874000851317723bbc0b891e08027143c06c80c90c3a02ec0498047000201b400991e1014e21849bc939301ae46f2053ce691cca05ac5f982bd014e472c0c887b912e1029e4db94e5234d004e30e98b925be05e4ba5969f2a8a1e0400980a7117613c40708eeb2bf24d2a070c781176205a407097f72f06117c77792c3187207cc98540e1a62a3b1cafc406da3c64d3c9a697f702f25d2cb4f931f2a8a22ec03640d981761f32064c0bb012600046db815101922fcc28787cd2696036416a94e5250903262878093017636dc430937901c2048430e80010f9a4d2c5dc80c881d34bec37c92f881c3011c00093930a1e1f3406c40dda53e3f9c97c40d9a5ee4d2c06bc7070f6d0326000934d1b6e478a05dc081017613dc06480012656023c6f240c98126011c00080c91d9e4cac768927725d2662c16a850d10b24c94431811d124d0326029802b00fe0004c1c932b1da24ba437c851302ee09ec9878ad912ea5afc0b48dae817713dc04980bb00021a6497440bb8d76024c02380010e0e02ec06495412565032643788830a1a4e8c768927717964c9205dd3050e0e024c02380530d0a38fc17681890bc62764ace873d06364e54437888309022862049c05b09f602ec040805b20561f3411f80c90a4e18740498ec30c7a5d4c00080d707fa4e9206bc00101ab14349a140938192020402d852309fe1ad400080ab20561f3411f85270c3a035428088f301c62edc01b80930a5e035c0e793a481af08040078ad307d6123a06ac7e30e46024a067c23f205623cc76186eb014b5d4c05240c980b6020405d80c3847e23cc38387cd2056000476180e30d561aa4974800106424cb493b82d5153a04943f740bb8102016c057d02b0153000499540a595222cfc3318b36812f13ec11f8ec30c7a00dc5db80e305da1c1c70489630f6e28742079532811b597c420408780024ca2040c00130d901be0008fbe80db05a45d8400985b251ca002c27b00120014c774009863e1bac13d835d31de22cc004894480bb05240d58b4a8053000471e40278052017400088510a2601b433f86592af2009c987893312ee01bc03a8bf310c24de49ba8e73258208148ef407585be61da037c0011efa3ef47ac8f75005a03a2036c00d00024d2c7df92872482011c01295b710de220c13c93a300ae13dc496821680530004014806d2a9e418a036c001001a2e54839808101c100a60368001001a2144037804700ba0d0c11387010a2601d433f954f2d8640c4838901f012e41bc0148e192b6e09e481f8ff310da5cd402084f7113613bc28f84f10a86188c3198d2507aa0b1c82d407580020034428806f269641cc9209345024e38648bd406d80020034428806f00ea023c03680870cb2553c82d903f20e2407c80497c326e639ca043c001001a01b4047885100de41cc92091e1024e62048bd406f9f7e553c78e406d8a2665a4abc867f20e50176000800d2a76246c83980fb00020034428953b1f7e011c48d90730ba24b0c9a58043011e4904adb886d110e01748f097c31b6e1554987917b01320e742a3819701b9017600680012a76023c601891b20e621447df8eef00860d0c113851300f655e406c8687042e044ca15882c80b700047d740278a261c04a5193ad0d160cb4084802726da3aacc23864e804f1c042898232801b143c003c06f001a1a2c03e86930002016c01385152cce017401e860900da0a3c08d80073022063404386fd04a202ba003c50b00b601b4006805d0c12009c345807d020e599c03782970d2600049418fbb000e4774c4091772f820dfc98d8329095a02a411c406d801a0174304803d004e1a2c03e96670a2a016c03786930002498c7ce828f04f201b4c088187031a021c37e915703f64c3c12880a9092501b6037800d00ba1824000926300b63e74345807d004e09e431a8029020e46f4b3392f50d26486cc4081a922ae5f041bf930f0f3a0ca43cc890130324bca02ec001004e) (q (ReplayFast.packedGroup 6 0x4c000915705861c42014c02710de220c4368863004a011c00e80090b1614443078eb30102006c0098001260a1c1cb8c84f700b200a419a802b22662f2c5be402b8a225c04c91930f1d8225dc148402981020074004860f0b161c1c2888eb32e02006c009800122923a7c087802924b1009e00e80090b1614443078eb301025c04349801b00260004aa095072292037474f8085260a00048da95f32419006e00e800900260004054800d003600c4013809105fa03aa00dc0a9001a00740048001003603a4500803e8037006c054801d0012286c00680130002009c9a880910dea05bc961807d0d4603aa013c01d001202a4c0e860f00ad006e00e8027001202a400680011ed601bc7ce801b303a02b437c95b30dea29dc0d48f58804f14340009325003a00240098001326645aa011c51b1099007602486bb003a00040538033004e3b0c5db84fb25fa5d4c01180751aaa0a14007995b0b26601c068824f05f62efc287922e8047029c0198ec30c6613ec011802d059255ec453889d2c7609cc03880450125009e053801d004600044c484fb25fa64d476889ef301205cc02280d5004e4a2c4ed91e4804f029c27d89ef008a007400089891da205cc011832700261f2401388070be617dc2878527018600d2013c001234e1ba44094023814e0074000802325fa3b4442a8ec3176e152c4c4992d021a13ec00798090ed2607c4f7993525fa00cc35d8343044e3824a4980970656100c24587c1056a1f8c1b981cf1cc5008e27d80a7176e4bf4011801d004e2744015801704b9009e0098001004d01d6009800101c6009e28680268047029c5db85430a96007476192fd0686089c03a85dd0e0e18dc28885271102008c311809d2bf21e7c3eb83b5098e495457e407584421aec0538033003a3b0cba98001327e077431480750a22148c13193b7014a0db41b982b5062d029697e803300e2003c00b8593020e48a45df4075814e00cc11081dd0e363b0c2458075176e152c35d801d2ea64bf41a1822700fe220404e879f076a495405287090c461eec3f189a9015e12fc1bb8499092a0864b8d8bbe815f00044ff8e62814b1aec0524075814e2edc2a1854b003a3b0c97e8343044e1b8c37285270a4614444408623013a008c3cf83b5098e495403a95f90fae342a011c0010045029e009800122d5007600e8049815e0122048c001012100760098001003a455c97e8998803b00740248013000213ec07180a722f245042888535057e28548a440a780024bf46f2401d8026000400e915725fa00fa050c001001a40ac97c4091a2fa00348bd401d8a1a00742e38013000202442878035014244cc97e923c814313ec06180ce81233b0c27d800101224bf49a3923d001a27bccbc8035002e018a048d17d22ee0134899401d8b8e004c00081d1003a0244006851300ea13ec7618bb70df219fc5dc86372d86143406081c90142393c8bb91210c1616dc47e40a18a265b0c5db8ec325fa3b8c311964b0fa62b82048c013000245f497e80c680eb004c0008074803b007402440758a1a00d2024c013000214342878035a2f64bf49a2401d8026000400e850d04ee038c013401d8dd60072013d14125fa4a0a00ecad510e622dc19081af000258dc6338361057a0b5416c84b301c64a2c92c926f0e061a1436940098002002471e800100263d0c5e1892c80130204013800124ee00740128027001213dc01486851626000497482790e0e0bb43b6818904e1002600e8009125a015a014c001066a4aca013d4e5307200740048001004e13dc012800116264ba2013d5af0e0e043c011c50d1dc900260098001248a004c00080230002004c8bc800922ae394435d87071796450419a9149202e3aa463f82ed22c645fc88d86e905be552a004c01300020094a83850f064221b4439917b10c6243c286917700124484c899163154245fc38189af126e450419a91488013541c439890f0002004c287917b0b2200248b18ae90e2a4524050917e8013541c439890f10da218c0008013004a143c8bd832105b200240419133028e563c550917e803b00a405480130002009c01a801d22f23ba402d80d4803b024401380350df2144c01280130002007489081b70a1a45dc04789b100ea455a00ec027006a19fc2898001014e142400e80492dca3792053c50d0082518c01380350002016c99240918a26009c01a867f000255e46f24035801a0004012934b002645ec075800d00023bb4777808f012224b497c91e109ee064a013c00d004a004c000803524824d2c8bd80fb125a009c27b865125f100d601a805680eb09ec68c40358cfe1be428980012af224cc0e4981d127a005645f80148053004c000850f00de00d42898fbd1e86374c6ea80751ed606bc01495af004e02147be828f1f3a072413b8a6080eb143c03780350002004c7a18dd31c7a016e30e80f6806b00047e0402b80022152009c01300560004919402b802602ac000805b005600d40228bc3264e3ebc0d78ec3006e048c038949f2d0629b453a866314f100d628780350176000498780a700f600ac02d805701921aec00980ab00ea3ef49a580e3050101d6009800111de36e416f807501ae3efc94384fb04ba2eda06bcea91c7e4a2a03ac2cd00ea4b0c0718f8e8177015c053802b019200d400087150a1e02ec4778db926a2) (ReplayFast.packedGroup 6 0x33600090dc819300047ef40c780024252061c0011c6903060008f32817f000487d40bd800238da05dc001218d02e60008f30815f000486240ad80024322054c0011e55029e00090cc814b000479440a18002430a04ec001217902660009096812f0004877409580024462049c00121bd024600090f4811300048794087800242e2042c001217d020e00090d48103000485a407580024362039c001221101be00090fe80cb000488a40618002439202cc0012175015e000910480a30004870404b80023cb2024c00121b5011e00090d2808b0004859403f8002432a01cc001221500de0009116806b00048674033800238ba018c001221900b60008e32805300047224027800238a2010c0011c49006e01b96830e7e31dc039401396761e1a006c5fd28b5002600090e8800f000487e4003800e1422000c01b000600243a08001001a02a2000c01b0026000c00480010e824caa009c01b010e02e4009401b80060192005c67f0df21ac46978bb8800f086c5e44003800600049958013000e049c01481d100f2167c000851300a201ac815867f0df2235cb61850900162bd4399837f01460084023801a804302f47ce401b8026144c005807900a219fc284859f000e235c57a80a30052049c815803300024ba4959930f0236058a005c01300f2144c028867f0a121be401481d1000e01ac2cf800107b6551c3e3800b012a4c9a005c013000e014446b902b0052074403581270b3e000408f8f9c800f0024000801b000e4ca4009801b007a144c00580330052074403c859f000219fc0bd86f92a9e5b0c284828f02965a6cb8284f71a3a018cafe80e5325224cc0e4811b005a04f200dc00b0006004c000917d1f82006c010954f25f500860008003005238649a6804701fa00cc944801300f209d40f18231258a215c3429379020e56ec8f1401b8052002c00180011f82011c8be80fd00664a24009801b25f609d40f18231258a216442b885b11364de4add91e3007a2c5437f401b8002000c014800b1f8245f470c934d03a2004c2cf82e68017004c2cf802100060004005932b00520744009859f2056096414a400b8002028497d40038b3e004c01381210052074401a8029004e06a40a781210d7600cc0e8801300f200042858df10062000c7568eb125f23e7402395f331765204096886d22ae02641fc88e9110e00e446b930f16926154979929f0e061a1417c8c5b0ca6097c7ee821d067e1e3c3d587a1076a5bd439683e90e66036c97b85390bf216a2001c027005206a40a78df10066004c03c80012c2a07a44368887007e000c6f7985500163a3c746928b24b24a143818685017e1aca005c0290006000401980270352585443988b7064200c408d83588007000400980330052009c0a781a91be207a4b0a886d114a221ca8e803f003604ac001800b013251e41fc889b0062048435d81d11f5249bc8b1931904ea231cbc580390e0613dc95586b328a60be4329825f0c6607241459193045a30dc1aa8c308037235c8a0917f2f16006c8a4403f804e00a40d4961510da221ca8e88a50062142c019801300024a1c8bd8fbf2f1601140a192c28063009c01481a9029e37c428581210066004c2cf800100620c84b0a81e910da21cc44388b72a3a00fc943935122f6630498a80cd2f2601849a5403f8052009c0d480312c2a21b445280132e920af40a788870256002c9c5832102421aec000992701a64aac19d813a8063004cba482bd0052009c28581a90066000493192f90762034c94f4027806200049748027006200cc01481d10026000401f850b250e4be4093982922f64c3c1c98049042e045c0fd8a288093004c2cf8020807f00c401481d10026167c00091bd006b049c32b4031800200fc018850b23c100c601f80350066004c0008031008a012448292590ce64b0a024c001262a19cc9374045aa0e21cc45b8321005200cc000850b250e09d41ac4031807e00d40008031148a004c482803f064200a4019807900025d24bbf8045095a2b9c285934b250e45ec0838393054e2adc6558aba808b654401fc03506420d0c35d80330026000401f80450092012c19d8f8f026a5dfc95591490726371c55b404b86861aec014801300f200041cc823d0d0a034c7d4810715ce3ef2024cf5901a646d2022c035007e0c8401483430d76004c00095070e6e09d443980fd116e0d6402291cb11ae4482022c001008a452411e9162808b235c1cc92aa807f00cc014801300f200048d3925907321a140699141020e3df470c9284806b0a5c1a18033000237d2019c0130112142c04340318002142c961402d82ce05848b140298a1600049948029000248cc0098001265600ae0c38079026e144c37c867f02f62e5440886b08053004c00080872a9e0224aaa8df4804f553c00940258dda12bc67c401d89f608fa00dc7030d0a0bdc36940138002418c004c50d00024c94040801d0012144400d80130002162cb80860f1d6600947a18dd31f1e648c04283271f523d6475b82cd07f6012c1508861115621cc013930502523daa013c01d00023e74cc78082804b0074004858b0a22183c75980812e021a4c0098001004a009c4368863005200ac8a480dd1d3e648c04292ab322646d2015c029004e21b4431801d001202042889701000200acc918a0b17e6051c619402b8036))) (q (ReplayFast.packedGroup 6 0x38425783fb13ce26f424d84dd08c6513cb3e4033804a41240148e810a22184c9cf9785038200cc023803b01d5011e37c80f48077025404b80e1095e28141fd81f113cd00ce012904900523a042888613273e162cc7e8095012e03ac6a380e107f6055c02a805d121a1f12014c51115721e2424f9784804b41242888613273e1aec19d80470eca00a40128ab91fda06f4bc240298a22162c02385092092184c9cf92dd26321bb4161831f005232d4658869f059632e409d805d100a203467d40298066162c2888eb30d421a943538bce804b3a042888613273e1aec19d802502424bcc1fd8157063e00ec0148be2804b0b3474085110b16184c9cf86bb0676011c284802507f6055c02a805d13ea1a9c5ea405d8a22162c0f8967d2f0a126c52440558b16184c2888055198e331440a880d19921a7c66540558a22162c28486a13021009616685110b16142435d8613273e037418f84af00aa00943508cac80ab14442c585090c26015434f8bb30d4e0f843f0405581ae162c30985111d66012eb2195da808f41242888613273e162c03d804700960b3402e806901ba1bb418f84af00aa27844dd89d728722cb416589e5118a10b44e94069859a4e7c1fd8055137a27ac03489e704461ab4b3e4069902a20344f6943913e101763b783952f09015618f84af13aa50a44eb404ba5ba024418f813b0ec6278a023c07b02424c649798157063e00ec4be802983160422001c007005204fc2878fe7024a000a014c5110b1647ec014800380fa185c288858b23f6000c05b8eb31fce305c0c880450aba0d441e287e4808b2bac6ae40138356004a01dc3fb02d2239201ac50d000d00be3d687030c3a08fc29284fd32ea139c782402b8012008628680c8801b064430e870b129a242cb1884d30b1e00340468208801b0644a11820d191e601ca284009816a144c03c867f0a1200342cc95790df20024055809f007a02d428980790cfe142400685990b361be4b61802f2e0a3474afc400d801a02d400480ab02f50036be480b50df200bc00480ab00420744015800d2b3e650c3199583007602a406a8035017602b407e8cd6807707440e480ab0076057c1c98baf008a5bec677404583a2045a01dc1d103924b7405c80e9262609d407e8149035625045b183551769003601081d100560724be480b50df219fc017800901564e643599985060a00ec08b800d008a02e4074931301fa0172022c1d10392057c1c9867d12662eba015d7c9016a002405580df033d003605780d5006a02ec056800d014d0086be480b50cfe1be4017800900421acccc286b1026e0112010c02b016a144c03c867f0a1216342c786f92d8600f4afc992b004100ae05a851300f21be4023877d0055011e05a86f9008e00aeb35830b05f25f2405a802f001200ac022c0a5232a021c02280550101011ebe480b50df2144c00480ab0d5e5114306819f011500be004804b2e925684b5580d3057a0c2c18681472056025c049804701d600bc1c9821100d6021403483f904ee08a444c889f275e232c14e8449089a0d3c257878f0fee1c0c04a4085a0565d2418695a11d862edc27d8b932ea61aac2e281ff07420cba035c0ab03f501a676186af00d100ee37c867f061a0c2cc4b95830d61002601d80b50a2601e433f85090df201acb3387652b66604407d8085023e235c09380d10146002425680cd020a0fec1bf8adc807700ec035c06b00dd00ee05a86f9302256cc03c85130eca167c33f85092a9e40ac01e817b11ae27cc051837f28c61be433f87330a261d94b6188fb0e5a1ac454f803b0c2a595a05ac04b01dd01ae02580ef016a031c2e381d100d640ac08a40b5816a00ac07b40b5830e0162025d54f0095026e03c80c880974f2418682f90616012c0c3809b01764b7404180f1016a043cc7c93e1001203741fd8135313902d6185809b0176012c0c380f1005e0be40418211061a04c496e81d1057a01fc08682a50a7604040b682791de602d204dc04b03a201fc152804b030e0c2c17c830d007a050ca79807501b604bc04d80c68097012c02c84fb0096052c3558ec28287050c056414b82965dfc291851100de018417c8075061a0be41858511029a036cb5e8142829b02b405780d52d7a00d20a5c30b007e012c185830d18d20184ad082f9029a1c0c291852709fe1aec19d8143095a052c5fb883326d61ac41d0800e829b018435d82f906760c3427084b10286052e03a831f19ee0e4c06341458b3e054a025c6bb05f20cec185830d0096011405d80ad015e02a4256831f157623c4172404b85f20c3402592dd02870afc067404b80c209dc18582f9061a050c18f8081009612b41478a870dd61384381824482871aec17c833b06160a3c540413f83a20a9209ec50b016701fc15280b3000d04ee12d876b2bb504e62df846d0b7900161618004826b534ca1940018002336a098c0011c2504b6000909282570004c2541298002081a092c0011c81048e00090a882430004858411f800242aa08ec0012201046e00090ec82230004860410f80023cba086c00121cd0426000909c820f000484d40fb8002426207bc001211d03c6000909081df000488140eb800243e2074c0012149039600090a081c3000485740dd8002428a06dc001214d035e0008e2281ab000484f40d1800243da067c00121ad) (q (ReplayFast.packedGroup 6 0x3600598a5000100160038009019200d40038001000a00343838fe2801b0004002818b0c3a000c003804113e656bc73d92fd0a8e0bcc3b4828f017e008406040058002001497e80c0800b02fc35d80070012032402984f9000a0034375801c801b02fc02c806f0bfa040c029800101f25bd49dd8ef101b606ac0ef4007823a143c014800700024f4406440018002002e003802b0051000606380010026030427d97f900162edc440800f002e3b0c00d8851009a026c03d801f002201f40b58015018a16ec2db8b8f001a078425d401580e60124091810d013a0b0cc4f401380a6003c04d807b00fa000406380bf00ea04040b58013011e0d940304013801e01ec06d800b00de045ca7a805903562582007c001001e004c76180c1004617cc30d8015018e02fc08e8057020213e41694023818e00040098ec3001e0304017800b022e01bc06180bf023a016401181010bfa10ec5d28635007d008e29c8513017a01bc02c80f322a6036a009c00f0026186c0118bb70182009c9db803d09d60324c36814100ad009e00980010c364edc0118bb70182005400784ef0a3a02fc0638057023a040405840238002144c29f85450b56142434486870255005630e8513022e2edcc1e860b07820ecc08c4013801e002c000851300261c0437e93b70a4213ec27384eb018200540768117069a64ac064986d0043322413d8060802b0004289852109d6139c27d800b00261bf49db8701001e00545cb85590ec257b46dd80450e4e06ec8fd813904160a2411d80c90ff2009c10b803702210056060809900720434287827b019201dc9e4809d298e63a2009c0010a261492007c0010016607437c867f0a260052006c07b0016028408480650062048409480128003003402c800f018203bc006800b0002045c0a280c9018201bc05f84f90bfa03e437286eb023a00760198060801f031c0068059017e03fc005806f0bfa2edc440854509f63b0c07781452ea603240ae800f003a16dc010980718f22e445d3866716e50086006805909f603bc5db800b0a8a02fc03785fd018e03fc0a280c902ba22047619753001e00742db85270b6615442a980c3017a00b429f8b8f2e9a3304010856d0ec6359c62280570c92191c33281b10e1231ec09993850ee607ca010ccc1017e016403785fd1ad6365462686670356173c64b80db1b420fc4aa297a70231007605f801d18022d5c2b68c7718250076037861b0ed6015c3b187c90dd2263c61580231845003e05f800f003a186c2db876b181a015a00ecb9f1b1631dc3318d8c801f35842db8bfe801b03bc010861d003a018405e80c3007e010c006827304f6003c060400d803a00fca77802100c21bac05f80c3017a031c005803b277e00340608507069a040427c8a3d0abe28cc2b480f8801b007401f94ef0042031c05e80c3017e00ec9df80430c3a002c5db8ec309f60d14071827f0a7e22046fe82370482149c0f98501171e039c385800d0f46135c6b68088807753bc021861d0076003e5db84fb01c6500c00780710a7e601c29381f30216013ca70870b0f46135c6ce403b818204045118c7702c90076110859f03a20a94010861d00160184063806f017e1bac13b82d50a1e0afc08e8075007624dc125808900ae05a400e8925018100ee05f870300ae17ec3b1803b01820a3c08093cc80773b0c3558aaa80430084017c07700760322010c61d00161c1c9cf802f0f6e13fc010873d2236111c02b403b8a1e0472005c047007601fc025860f0b16000cb8c84fb0182045c000805131fa56cc00587b9025a0362028c03b008e5c6427d8003022e012c060800100a100de01c82af006d0146307858b0a223acc5008a1b146a24e4033813b290e28f4518850f0aea00e2023d92f000900ee28880c9007608d4002403b81920024023858b0a22026c28486870c1e03240048eb3007a3474089803b2985012e0018058808f01e4ad0803b83322804307858b0a2212f402f4033817e1c1c060800501de13e405e805917960064754806f00da015a010c4fd0b7a139ccba4005804203bc00280b301910016010800701de03042878033023a5c6427b8fe7000a0182019c50f023a5c6427b80c10006183c2c585111d6601647f387071796006605f803f00ea09e4164949910b2218c44d803307aa00640444033859a51ca010c02101de04f4004811c804b09e413d9260800b001403a4003804a032400480030053142c08e40258a1a000e00380250a1e00cc00195d30052046a019c0330052032a019c0330052001c00183470a1e357c98a9933020e05a44924033b0da00a62998003800e000c012c0770191000e0018024804f0b741688082804b143c08e8025004e011c0494027804e412401280cf0a22184c9cf808305b200a474080e502ae0144257858b0d761bb4019803b137e27dca1c813b097500ee30981f12f0a2ecc41187ca806727d44c686ad12f5009e8248025019e1444309939f01060b6402884af004e162c759850931fa1d945e4868101261bb4019805d298614acb0640338a22162c28480271d66012c34f8cd0804b41240148e810a22184c9cf8025006600ecc7e8765012a025c0758d4701c21f941fd849b00a900ee01290490076011c075403b8c2614449cf904900523a040128033303a00ea023c613303900ee1668095012e) (ReplayFast.packedGroup 2 0x501de002c0048003000e0004061805a8013003c1a1800d0a26001c37c867f2d86002c00480c9000227ccad792fd291218dc11380590182535450a8018801f144c005872f000e002c37c8001001e030450095af2912018c1478025127d003e00592fd0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39108 : (runProg 6 (evenMask 217) (s39108,get4 s39108 0) p39108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h35 h38 h52 h71 h72 h98 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s39108 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3274,Z6919,(R u1 Z3 1)⟩,⟨Z822,Z4614,(R Z7404 u108 108),Z822⟩,⟨Z1470,Z5150,Z1470,Z1470⟩,⟨Z2447,Z6058,Z2447,Z2447⟩⟩,⟨⟨(R u38 Z267 38),Z3434,Z7028,(R u38 Z267 38)⟩,⟨Z1021,(R (R Z4785 u8 8) u72 72),(R (R Z7538 u35 35) u99 99),Z1021⟩,⟨Z1553,Z5378,Z1553,Z1553⟩,⟨(R u101 Z2732 101),Z6340,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z580,Z3810,(R (R (R Z7142 u35 35) u71 71) u99 99),Z580⟩,⟨Z1135,(R (R Z4861 u8 8) u72 72),Z7675,Z1135⟩,⟨(R u101 Z1897 101),Z5545,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u104 Z2895 104),Z6686,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z705,Z4146,Z7280,Z705⟩,⟨(R Z1252 u72 72),Z4963,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2241,Z5789,Z2241,Z2241⟩,⟨(R u121 Z3138 121),Z6801,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3296,Z6940,(R u65 Z31 65)⟩,⟨Z883,(R (R Z4734 u8 8) u72 72),Z7431,Z883⟩,⟨Z1501,Z5185,Z1501,Z1501⟩,⟨(R u104 Z2481 104),Z6100,(R u104 Z2481 104),(R u104 Z2481 104)⟩⟩,⟨⟨(R u65 Z441 65),Z3495,(R Z7055 u71 71),(R u65 Z441 65)⟩,⟨(R (R Z1066 u5 5) u53 53),(R (R Z4801 u8 8) u72 72),Z7572,(R (R Z1066 u5 5) u53 53)⟩,⟨(R u91 Z1592 91),Z5408,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2783,Z6432,Z2783,Z2783⟩⟩,⟨⟨Z618,Z3868,(R Z7181 u108 108),Z618⟩,⟨Z1158,(R (R Z4880 u8 8) u72 72),Z7720,Z1158⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z5606,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R u121 Z2939 121),Z6728,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z721,Z4214,Z7306,Z721⟩,⟨Z1352,Z5032,Z1352,Z1352⟩,⟨Z2341,Z5851,Z2341,Z2341⟩,⟨Z3186,Z6824,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3313,Z6965,(R u98 (R u65 Z70 65) 98)⟩,⟨Z922,(R (R Z4750 u8 8) u72 72),(R Z7471 u108 108),Z922⟩,⟨Z1517,Z5231,Z1517,Z1517⟩,⟨(R u98 Z2586 98),(R Z6158 u71 71),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨Z491,Z3575,(R Z7079 u71 71),Z491⟩,⟨Z1097,(R (R Z4819 u8 8) u72 72),(R Z7613 u108 108),Z1097⟩,⟨Z1635,Z5436,Z1635,Z1635⟩,⟨Z2815,Z6491,Z2815,Z2815⟩⟩,⟨⟨Z668,(R (R Z3990 u8 8) u72 72),(R Z7208 u108 108),Z668⟩,⟨(R Z1200 u71 71),(R (R Z4899 u8 8) u72 72),(R (R Z7796 u35 35) u99 99),(R Z1200 u71 71)⟩,⟨Z2150,Z5710,Z2150,Z2150⟩,⟨(R u121 Z2975 121),(R (R Z6755 u35 35) u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z760,Z4330,Z7338,Z760⟩,⟨(R u91 Z1385 91),Z5078,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2379 u102 102),Z5966,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3208,(R Z6867 u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3372,Z6990,(R Z167 u8 8)⟩,⟨(R u91 Z967 91),(R (R Z4768 u8 8) u72 72),(R (R Z7503 u35 35) u99 99),(R u91 Z967 91)⟩,⟨Z1536,Z5337,Z1536,Z1536⟩,⟨(R u52 Z2654 52),Z6252,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨Z512,Z3718,(R Z7106 u71 71),Z512⟩,⟨Z1113,(R (R Z4842 u8 8) u72 72),Z7637,Z1113⟩,⟨Z1656,Z5478,Z1656,Z1656⟩,⟨Z2858,(R (R Z6596 u35 35) u99 99),Z2858,Z2858⟩⟩,⟨⟨Z684,Z4054,(R (R Z7239 u35 35) u99 99),Z684⟩,⟨(R Z1226 u8 8),Z4922,Z7847,(R Z1226 u8 8)⟩,⟨Z2224,Z5761,Z2224,Z2224⟩,⟨(R u52 Z3066 52),Z6777,(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨Z793,Z4406,(R Z7380 u108 108),Z793⟩,⟨(R u27 Z1404 27),Z5102,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2418,Z6028,Z2418,Z2418⟩,⟨Z3257,(R (R Z6894 u71 71) u108 108),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3278,(R Z6925 u108 108),(R u1 Z10 1)⟩,⟨(R Z827 u72 72),Z4646,Z7412,(R Z827 u72 72)⟩,⟨Z1482,Z5162,Z1482,Z1482⟩,⟨Z2458,(R Z6073 u108 108),Z2458,Z2458⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3445,Z7035,(R (R Z296 u72 72) u102 102)⟩,⟨Z1032,(R (R Z4789 u8 8) u72 72),(R Z7550 u108 108),Z1032⟩,⟨(R u27 Z1560 27),Z5387,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2740 101),Z6354,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z593,Z3817,(R (R Z7153 u71 71) u108 108),Z593⟩,⟨Z1139,(R (R Z4866 u8 8) u72 72),Z7680,Z1139⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z5572,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R u104 Z2905 104),Z6706,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z709,Z4162,Z7285,Z709⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4987,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2249,Z5809,Z2249,Z2249⟩,⟨(R u121 Z3149 121),Z6806,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3300,Z6946,(R u1 Z38 1)⟩,⟨Z904,(R (R Z4738 u8 8) u72 72),(R Z7437 u108 108),Z904⟩,⟨Z1505,Z5190,Z1505,Z1505⟩,⟨(R u121 Z2523 121),(R Z6118 u71 71),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z455,Z3522,(R (R Z7061 u71 71) u108 108),Z455⟩,⟨Z1073,(R (R Z4805 u8 8) u72 72),(R (R Z7579 u35 35) u99 99),Z1073⟩,⟨Z1606,Z5415,Z1606,Z1606⟩,⟨Z2790,Z6450,Z2790,Z2790⟩⟩,⟨⟨(R Z639 u5 5),Z3876,Z7186,(R Z639 u5 5)⟩,⟨Z1175,(R (R Z4886 u8 8) u72 72),(R (R (R Z7779 u35 35) u99 99) u108 108),Z1175⟩,⟨(R u57 Z2067 57),Z5659,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2943 121),(R Z6733 u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z726,Z4230,Z7314,Z726⟩,⟨Z1356,Z5039,Z1356,Z1356⟩,⟨(R Z2352 u45 45),Z5857,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z3194,(R Z6832 u108 108),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3317,Z6971,(R u1 Z99 1)⟩,⟨Z926,(R (R Z4754 u8 8) u72 72),Z7476,Z926⟩,⟨Z1521,Z5292,Z1521,Z1521⟩,⟨(R u52 Z2601 52),Z6182,(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨Z497,Z3598,(R Z7084 u71 71),Z497⟩,⟨Z1101,(R (R Z4823 u8 8) u72 72),Z7618,Z1101⟩,⟨Z1642,Z5450,Z1642,Z1642⟩,⟨Z2834,Z6510,Z2834,Z2834⟩⟩,⟨⟨Z672,(R (R Z4006 u8 8) u72 72),(R Z7220 u108 108),Z672⟩,⟨Z1205,(R (R Z4903 u8 8) u72 72),(R Z7822 u108 108),Z1205⟩,⟨Z2162,Z5729,Z2162,Z2162⟩,⟨(R u121 Z2979 121),Z6761,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z772 u71 71),Z4350,(R (R Z7344 u35 35) u99 99),(R Z772 u71 71)⟩,⟨(R u91 Z1390 91),Z5083,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2388,Z5980,Z2388,Z2388⟩,⟨Z3219,Z6872,Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z182,Z3378,(R (R Z7006 u35 35) u99 99),Z182⟩,⟨(R u91 Z977 91),(R (R Z4772 u8 8) u72 72),Z7509,(R u91 Z977 91)⟩,⟨Z1540,Z5350,Z1540,Z1540⟩,⟨(R u52 Z2658 52),(R Z6268 u108 108),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R u91 Z544 91),Z3743,(R Z7112 u71 71),(R u91 Z544 91)⟩,⟨Z1123,(R (R Z4846 u8 8) u72 72),(R (R (R Z7653 u35 35) u99 99) u108 108),Z1123⟩,⟨(R u98 Z1753 98),Z5491,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u52 Z2864 52),(R Z6634 u108 108),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z688,Z4082,Z7246,Z688⟩,⟨Z1231,Z4928,Z1231,Z1231⟩,⟨Z2229,Z5770,Z2229,Z2229⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z6784 u35 35) u99 99),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R Z801 u8 8),Z4478,Z7385,(R Z801 u8 8)⟩,⟨(R u91 Z1424 91),Z5116,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2430,Z6036,Z2430,Z2430⟩,⟨Z3262,Z6902,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3282,Z6930,(R u65 Z20 65)⟩,⟨(R u1 Z836 1),Z4670,Z7418,(R u1 Z836 1)⟩,⟨Z1489,Z5173,Z1489,Z1489⟩,⟨Z2464,Z6080,Z2464,Z2464⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3469,(R Z7041 u71 71),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R Z1039 u116 116),(R (R Z4793 u8 8) u72 72),Z7555,(R Z1039 u116 116)⟩,⟨(R u27 Z1571 27),Z5397,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2748,Z6380,Z2748,Z2748⟩⟩,⟨⟨Z605,Z3825,(R Z7164 u71 71),Z605⟩,⟨Z1143,(R (R Z4870 u8 8) u72 72),(R (R Z7699 u35 35) u99 99),Z1143⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5581,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2931 121),Z6716,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z713,Z4182,Z7295,Z713⟩,⟨Z1307,Z5014,Z1307,Z1307⟩,⟨(R u101 Z2311 101),Z5832,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3170,Z6812,Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3305,(R Z6952 u108 108),(R u65 Z62 65)⟩,⟨Z909,(R (R Z4742 u8 8) u72 72),Z7442,Z909⟩,⟨Z1509,Z5197,Z1509,Z1509⟩,⟨(R Z2537 u97 97),(R Z6128 u71 71),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z480,Z3546,(R Z7067 u71 71),Z480⟩,⟨Z1086,(R (R Z4810 u8 8) u72 72),Z7586,Z1086⟩,⟨Z1622,Z5424,Z1622,Z1622⟩,⟨(R Z2800 u102 102),(R Z6468 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3882,(R (R Z7193 u35 35) u99 99),(R (R Z644 u5 5) u45 45)⟩,⟨Z1183,(R (R Z4891 u8 8) u72 72),(R (R Z7784 u35 35) u99 99),Z1183⟩,⟨(R u121 Z2102 121),Z5677,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2947 57),(R Z6737 u71 71),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z734,Z4250,Z7321,Z734⟩,⟨(R u27 Z1377 27),Z5065,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2361,Z5868,Z2361,Z2361⟩,⟨Z3200,(R (R Z6850 u35 35) u99 99),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z3325,Z6977,(R (R Z139 u71 71) u99 99)⟩,⟨Z931,(R (R Z4759 u8 8) u72 72),Z7482,Z931⟩,⟨Z1527,Z5314,Z1527,Z1527⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6208 u108 108),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩⟩,⟨⟨Z501,Z3613,(R Z7092 u71 71),Z501⟩,⟨Z1105,(R (R Z4827 u8 8) u72 72),Z7624,Z1105⟩,⟨Z1647,Z5460,Z1647,Z1647⟩,⟨Z2840,(R (R (R Z6576 u35 35) u99 99) u108 108),Z2840,Z2840⟩⟩,⟨⟨Z676,(R (R Z4022 u8 8) u72 72),Z7226,Z676⟩,⟨Z1212,Z4910,(R Z7831 u108 108),Z1212⟩,⟨Z2171,Z5736,Z2171,Z2171⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6765,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z777,Z4366,Z7351,Z777⟩,⟨Z1394,Z5088,Z1394,Z1394⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z5996 u35 35) u99 99),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3236,Z6877,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3386,(R Z7017 u108 108),(R Z190 u72 72)⟩,⟨Z985,(R (R Z4776 u8 8) u72 72),Z7516,Z985⟩,⟨Z1544,Z5361,Z1544,Z1544⟩,⟨(R u52 Z2662 52),Z6298,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u91 Z554 91),Z3756,(R Z7117 u71 71),(R u91 Z554 91)⟩,⟨Z1127,(R (R Z4852 u8 8) u72 72),(R (R Z7658 u35 35) u99 99),Z1127⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5503,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u52 Z2872 52),(R Z6645 u108 108),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z694,Z4106,(R (R Z7262 u35 35) u99 99),Z694⟩,⟨Z1238,Z4934,Z1238,Z1238⟩,⟨Z2233,Z5774,Z2233,Z2233⟩,⟨(R (R Z3103 u108 108) u116 116),Z6790,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z806,Z4506,Z7390,Z806⟩,⟨(R u91 Z1428 91),Z5125,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2434,Z6044,Z2434,Z2434⟩,⟨Z3266,(R (R Z6908 u35 35) u99 99),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3291,Z6934,(R u65 Z25 65)⟩,⟨(R u65 Z868 65),Z4722,(R (R Z7425 u35 35) u99 99),(R u65 Z868 65)⟩,⟨Z1496,Z5178,Z1496,Z1496⟩,⟨Z2471,Z6092,Z2471,Z2471⟩⟩,⟨⟨Z406,Z3488,(R Z7047 u71 71),Z406⟩,⟨Z1043,(R (R Z4797 u8 8) u72 72),Z7566,Z1043⟩,⟨(R u91 Z1585 91),Z5401,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2771,Z6398,Z2771,Z2771⟩⟩,⟨⟨(R Z614 u108 108),Z3860,(R Z7172 u71 71),(R Z614 u108 108)⟩,⟨Z1147,(R (R Z4875 u8 8) u72 72),(R (R Z7704 u35 35) u99 99),Z1147⟩,⟨(R u104 Z2043 104),Z5594,(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨(R u121 Z2935 121),Z6720,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z717,Z4198,Z7301,Z717⟩,⟨Z1345,Z5023,Z1345,Z1345⟩,⟨(R u101 Z2320 101),Z5847,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3178,Z6817,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3309,Z6959,(R u65 Z66 65)⟩,⟨Z914,(R (R Z4746 u8 8) u72 72),(R (R Z7458 u35 35) u99 99),Z914⟩,⟨Z1513,Z5214,Z1513,Z1513⟩,⟨Z2574,(R (R Z6141 u71 71) u108 108),Z2574,Z2574⟩⟩,⟨⟨Z485,Z3564,(R Z7071 u71 71),Z485⟩,⟨Z1093,(R (R Z4814 u8 8) u72 72),(R (R Z7602 u35 35) u99 99),Z1093⟩,⟨Z1630,Z5429,Z1630,Z1630⟩,⟨(R Z2805 u102 102),Z6476,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z654,(R (R Z3974 u8 8) u72 72),Z7199,Z654⟩,⟨Z1196,(R (R Z4895 u8 8) u72 72),(R (R Z7789 u35 35) u99 99),Z1196⟩,⟨Z2117,Z5700,Z2117,Z2117⟩,⟨(R u57 Z2953 57),Z6750,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z751,Z4298,Z7332,Z751⟩,⟨(R u91 Z1381 91),Z5072,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2371,Z5872,Z2371,Z2371⟩,⟨Z3204,(R (R Z6855 u35 35) u99 99),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3352,(R (R Z6983 u35 35) u99 99),(R Z163 u8 8)⟩,⟨Z935,(R (R Z4763 u8 8) u72 72),(R Z7494 u108 108),Z935⟩,⟨Z1531,Z5327,Z1531,Z1531⟩,⟨(R u52 Z2650 52),Z6234,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z508,Z3618,(R (R (R Z7098 u35 35) u71 71) u99 99),Z508⟩,⟨Z1109,(R (R Z4835 u8 8) u72 72),Z7631,Z1109⟩,⟨Z1652,Z5466,Z1652,Z1652⟩,⟨Z2854,(R (R Z6584 u35 35) u99 99),Z2854,Z2854⟩⟩,⟨⟨Z680,(R (R Z4038 u8 8) u72 72),Z7232,Z680⟩,⟨(R Z1222 u8 8),Z4916,Z7836,(R Z1222 u8 8)⟩,⟨(R (R Z2217 u99 99) u108 108),Z5749,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6772 u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z783,Z4382,(R (R Z7367 u35 35) u99 99),Z783⟩,⟨(R u27 Z1400 27),Z5093,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2412,Z6018,Z2412,Z2412⟩,⟨Z3245,(R Z6885 u71 71),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3413,Z7022,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u52 Z1005 52),(R (R Z4781 u8 8) u72 72),(R (R Z7533 u35 35) u99 99),(R u52 Z1005 52)⟩,⟨Z1548,Z5372,Z1548,Z1548⟩,⟨(R u52 Z2666 52),(R Z6324 u108 108),(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z560,Z3762,(R Z7126 u71 71),Z560⟩,⟨Z1131,(R (R Z4856 u8 8) u72 72),(R Z7670 u108 108),Z1131⟩,⟨(R u52 Z1838 52),Z5538,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u104 Z2888 104),Z6656,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z701,Z4126,(R Z7273 u108 108),Z701⟩,⟨(R Z1248 u72 72),Z4953,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2237,Z5780,Z2237,Z2237⟩,⟨(R u57 Z3118 57),Z6795,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z813,Z4542,Z7398,Z813⟩,⟨Z1447,Z5135,Z1447,Z1447⟩,⟨Z2439,Z6053,Z2439,Z2439⟩,⟨Z3270,Z6914,Z3270,Z3270⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3275,Z6920,(R u1 Z5 1)⟩,⟨(R Z824 u72 72),Z4622,Z7405,(R Z824 u72 72)⟩,⟨Z1475,Z5152,Z1475,Z1475⟩,⟨Z2448,Z6060,Z2448,Z2448⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3437,Z7029,(R (R Z268 u5 5) u8 8)⟩,⟨Z1026,(R (R Z4786 u8 8) u72 72),(R Z7546 u108 108),Z1026⟩,⟨(R u27 Z1554 27),Z5379,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z2734 101),Z6346,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z583,Z3811,(R (R (R Z7143 u35 35) u71 71) u99 99),Z583⟩,⟨Z1136,(R (R Z4863 u8 8) u72 72),Z7676,Z1136⟩,⟨(R u101 Z1901 101),Z5546,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u104 Z2899 104),Z6688,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z706,Z4150,Z7281,Z706⟩,⟨(R Z1253 u72 72),Z4964,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2242,Z5790,Z2242,Z2242⟩,⟨(R u121 Z3142 121),Z6803,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3297,Z6941,(R (R u65 Z34 65) u97 97)⟩,⟨Z894,(R (R Z4735 u8 8) u72 72),Z7432,Z894⟩,⟨Z1502,Z5187,Z1502,Z1502⟩,⟨(R Z2484 u108 108),(R Z6106 u71 71),(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R u65 Z443 65),Z3517,(R Z7056 u71 71),(R u65 Z443 65)⟩,⟨(R (R Z1067 u5 5) u53 53),(R (R Z4802 u8 8) u72 72),Z7573,(R (R Z1067 u5 5) u53 53)⟩,⟨(R u91 Z1596 91),Z5409,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2784,Z6438,Z2784,Z2784⟩⟩,⟨⟨Z621,Z3873,Z7182,Z621⟩,⟨Z1160,(R (R Z4882 u8 8) u72 72),Z7721,Z1160⟩,⟨(R u104 (R (R Z2060 u72 72) u102 102) 104),Z5636,(R u104 (R (R Z2060 u72 72) u102 102) 104),(R u104 (R (R Z2060 u72 72) u102 102) 104)⟩,⟨(R u121 Z2940 121),Z6729,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z722,Z4218,Z7308,Z722⟩,⟨Z1353,Z5033,Z1353,Z1353⟩,⟨Z2342,Z5852,Z2342,Z2342⟩,⟨Z3187,Z6826,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3314,Z6968,(R u98 (R u65 Z71 65) 98)⟩,⟨Z923,(R (R Z4751 u8 8) u72 72),(R Z7472 u108 108),Z923⟩,⟨Z1518,Z5234,Z1518,Z1518⟩,⟨(R u98 Z2587 98),(R Z6160 u71 71),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨Z492,Z3589,(R Z7081 u71 71),Z492⟩,⟨Z1098,(R (R Z4820 u8 8) u72 72),(R Z7615 u108 108),Z1098⟩,⟨Z1636,Z5441,Z1636,Z1636⟩,⟨Z2824,Z6492,Z2824,Z2824⟩⟩,⟨⟨Z669,(R (R Z3994 u8 8) u72 72),Z7209,Z669⟩,⟨Z1201,(R (R Z4900 u8 8) u72 72),(R Z7818 u108 108),Z1201⟩,⟨(R u98 Z2152 98),Z5714,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2976 121),(R Z6757 u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z763,Z4334,Z7340,Z763⟩,⟨(R u91 Z1387 91),Z5079,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2380 u102 102),Z5968,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3209,(R Z6868 u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z175,Z3373,(R (R (R Z7002 u35 35) u99 99) u108 108),Z175⟩,⟨(R u91 Z970 91),(R (R Z4769 u8 8) u72 72),(R Z7505 u108 108),(R u91 Z970 91)⟩,⟨Z1537,Z5338,Z1537,Z1537⟩,⟨(R u52 Z2655 52),(R Z6265 u108 108),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3727,(R Z7107 u71 71),(R u27 Z518 27)⟩,⟨Z1114,(R (R Z4843 u8 8) u72 72),Z7638,Z1114⟩,⟨Z1657,Z5481,Z1657,Z1657⟩,⟨Z2859,(R Z6630 u108 108),Z2859,Z2859⟩⟩,⟨⟨Z685,Z4062,(R Z7241 u108 108),Z685⟩,⟨(R Z1227 u8 8),Z4923,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2226,Z5764,Z2226,Z2226⟩,⟨(R u52 Z3069 52),Z6778,(R u52 Z3069 52),(R u52 Z3069 52)⟩⟩,⟨⟨Z796,Z4410,(R Z7381 u108 108),Z796⟩,⟨(R u91 Z1421 91),Z5103,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2421,(R Z6030 u71 71),Z2421,Z2421⟩,⟨Z3258,(R Z6898 u71 71),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3279,Z6926,(R u1 Z15 1)⟩,⟨(R Z828 u72 72),Z4658,(R (R Z7414 u35 35) u99 99),(R Z828 u72 72)⟩,⟨Z1483,Z5165,Z1483,Z1483⟩,⟨(R Z2460 u40 40),(R Z6074 u108 108),(R Z2460 u40 40),(R Z2460 u40 40)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3446,Z7036,(R (R Z297 u72 72) u102 102)⟩,⟨Z1036,(R (R Z4790 u8 8) u72 72),(R Z7551 u108 108),Z1036⟩,⟨(R u27 Z1564 27),Z5390,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2742 101),Z6358,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z596,Z3820,(R (R Z7155 u71 71) u108 108),Z596⟩,⟨Z1140,(R (R Z4867 u8 8) u72 72),Z7681,Z1140⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5574,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R Z2907 u116 116),Z6710,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z710,Z4170,Z7290,Z710⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5005,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),Z5818,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3150 121),Z6807,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3302,Z6947,(R u1 Z40 1)⟩,⟨Z905,(R (R Z4739 u8 8) u72 72),Z7438,Z905⟩,⟨Z1506,Z5191,Z1506,Z1506⟩,⟨(R u121 Z2525 121),(R Z6122 u71 71),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z459,Z3524,(R Z7062 u71 71),Z459⟩,⟨Z1077,(R (R Z4806 u8 8) u72 72),(R Z7581 u108 108),Z1077⟩,⟨Z1614,Z5417,Z1614,Z1614⟩,⟨Z2792,Z6452,Z2792,Z2792⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3879,Z7187,(R (R Z640 u5 5) u45 45)⟩,⟨Z1176,(R (R Z4887 u8 8) u72 72),(R (R (R Z7780 u35 35) u99 99) u108 108),Z1176⟩,⟨(R u121 Z2093 121),Z5661,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2944 121),(R Z6734 u71 71),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z728,Z4238,Z7317,Z728⟩,⟨Z1357,Z5051,Z1357,Z1357⟩,⟨Z2356,Z5860,Z2356,Z2356⟩,⟨Z3195,Z6833,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3319,(R (R Z6973 u35 35) u99 99),(R u1 Z100 1)⟩,⟨Z927,(R (R Z4755 u8 8) u72 72),Z7478,Z927⟩,⟨Z1524,Z5294,Z1524,Z1524⟩,⟨(R (R Z2641 u99 99) u116 116),Z6188,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩⟩,⟨⟨Z498,Z3602,(R (R (R Z7086 u35 35) u71 71) u99 99),Z498⟩,⟨Z1102,(R (R Z4824 u8 8) u72 72),Z7620,Z1102⟩,⟨Z1643,Z5452,Z1643,Z1643⟩,⟨Z2836,Z6512,Z2836,Z2836⟩⟩,⟨⟨Z673,(R (R Z4010 u8 8) u72 72),Z7222,Z673⟩,⟨Z1206,Z4904,(R Z7824 u108 108),Z1206⟩,⟨(R u98 Z2163 98),Z5731,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2980 121),Z6762,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z774 u71 71),Z4354,(R Z7346 u108 108),(R Z774 u71 71)⟩,⟨(R u91 Z1391 91),Z5084,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2389,Z5982,Z2389,Z2389⟩,⟨Z3232,Z6873,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z187,Z3382,(R (R Z7007 u35 35) u99 99),Z187⟩,⟨(R u91 Z979 91),(R (R Z4773 u8 8) u72 72),Z7510,(R u91 Z979 91)⟩,⟨Z1541,Z5352,Z1541,Z1541⟩,⟨(R u52 Z2659 52),Z6272,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R u91 Z546 91),Z3745,(R Z7113 u71 71),(R u91 Z546 91)⟩,⟨Z1124,(R (R Z4847 u8 8) u72 72),(R (R Z7654 u35 35) u99 99),Z1124⟩,⟨(R u98 Z1754 98),Z5492,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u52 Z2866 52),(R Z6636 u108 108),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z689,Z4086,(R (R (R Z7258 u35 35) u99 99) u108 108),Z689⟩,⟨Z1232,Z4929,Z1232,Z1232⟩,⟨Z2230,Z5771,Z2230,Z2230⟩,⟨(R Z3100 u116 116),(R Z6786 u108 108),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z802 u8 8),Z4486,Z7386,(R Z802 u8 8)⟩,⟨(R u91 Z1425 91),Z5117,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2431,Z6038,Z2431,Z2431⟩,⟨Z3263,Z6904,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3283,Z6931,(R u65 Z21 65)⟩,⟨(R u65 Z859 65),Z4710,Z7420,(R u65 Z859 65)⟩,⟨Z1493,Z5175,Z1493,Z1493⟩,⟨Z2465,Z6082,Z2465,Z2465⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3470,(R Z7042 u71 71),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R Z1040 u116 116),(R (R Z4794 u8 8) u72 72),Z7558,(R Z1040 u116 116)⟩,⟨(R u27 Z1572 27),Z5398,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2753,Z6382,Z2753,Z2753⟩⟩,⟨⟨Z608,Z3835,(R Z7165 u71 71),Z608⟩,⟨Z1144,(R (R Z4872 u8 8) u72 72),(R (R Z7700 u35 35) u99 99),Z1144⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5584,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2932 121),Z6717,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z714,Z4186,Z7296,Z714⟩,⟨Z1324,Z5018,Z1324,Z1324⟩,⟨(R u101 Z2313 101),Z5837,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3172,Z6813,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3306,Z6953,(R u65 Z63 65)⟩,⟨Z910,(R (R Z4743 u8 8) u72 72),(R (R (R Z7454 u35 35) u99 99) u108 108),Z910⟩,⟨Z1510,Z5199,Z1510,Z1510⟩,⟨Z2541,(R (R (R Z6133 u35 35) u71 71) u99 99),Z2541,Z2541⟩⟩,⟨⟨Z481,Z3547,(R Z7068 u71 71),Z481⟩,⟨Z1089,(R (R Z4811 u8 8) u72 72),(R (R (R Z7598 u35 35) u99 99) u108 108),Z1089⟩,⟨Z1626,Z5426,Z1626,Z1626⟩,⟨(R Z2802 u102 102),Z6469,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z645,Z3883,(R Z7195 u108 108),Z645⟩,⟨Z1187,(R (R Z4892 u8 8) u72 72),(R (R Z7785 u35 35) u99 99),Z1187⟩,⟨(R u121 Z2106 121),Z5688,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2949 57),(R (R (R Z6739 u35 35) u71 71) u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z735,Z4254,(R (R Z7323 u35 35) u99 99),Z735⟩,⟨(R u91 Z1378 91),Z5066,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2362,Z5869,Z2362,Z2362⟩,⟨Z3201,(R (R Z6851 u35 35) u99 99),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z141,Z3326,Z6979,Z141⟩,⟨Z932,(R (R Z4760 u8 8) u72 72),Z7487,Z932⟩,⟨Z1528,Z5320,Z1528,Z1528⟩,⟨(R Z2646 u99 99),Z6210,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨Z504,Z3614,(R Z7093 u71 71),Z504⟩,⟨Z1106,(R (R Z4832 u8 8) u72 72),Z7625,Z1106⟩,⟨Z1648,Z5461,Z1648,Z1648⟩,⟨Z2841,(R (R Z6578 u35 35) u99 99),Z2841,Z2841⟩⟩,⟨⟨Z677,(R (R Z4026 u8 8) u72 72),Z7227,Z677⟩,⟨Z1214,Z4911,(R Z7832 u108 108),Z1214⟩,⟨Z2177,Z5737,Z2177,Z2177⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6767,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z778,Z4370,(R (R (R Z7363 u35 35) u99 99) u108 108),Z778⟩,⟨(R u27 Z1395 27),Z5089,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z6002 u108 108),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3239,Z6881,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z191,Z3388,(R Z7019 u108 108),Z191⟩,⟨Z989,(R (R Z4777 u8 8) u72 72),Z7519,Z989⟩,⟨Z1545,Z5366,Z1545,Z1545⟩,⟨(R u52 Z2663 52),Z6300,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u91 Z555 91),Z3757,(R (R (R Z7119 u35 35) u71 71) u99 99),(R u91 Z555 91)⟩,⟨Z1128,(R (R Z4853 u8 8) u72 72),(R (R Z7659 u35 35) u99 99),Z1128⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5505,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2874,(R Z6649 u108 108),Z2874,Z2874⟩⟩,⟨⟨Z698,Z4110,(R (R Z7263 u35 35) u99 99),Z698⟩,⟨Z1240,Z4945,Z1240,Z1240⟩,⟨Z2234,Z5775,Z2234,Z2234⟩,⟨Z3105,Z6792,Z3105,Z3105⟩⟩,⟨⟨Z807,Z4522,Z7391,Z807⟩,⟨(R u91 Z1429 91),Z5127,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2435,Z6046,Z2435,Z2435⟩,⟨Z3267,(R Z6910 u108 108),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3292,Z6935,(R u65 Z26 65)⟩,⟨(R u65 Z872 65),Z4726,(R Z7427 u108 108),(R u65 Z872 65)⟩,⟨Z1498,Z5180,Z1498,Z1498⟩,⟨(R u104 Z2475 104),Z6094,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R u1 Z411 1),Z3489,(R Z7050 u71 71),(R u1 Z411 1)⟩,⟨Z1044,(R (R Z4798 u8 8) u72 72),Z7567,Z1044⟩,⟨(R u91 Z1586 91),Z5403,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2775 u53 53),Z6402,(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨(R Z615 u108 108),Z3861,Z7173,(R Z615 u108 108)⟩,⟨Z1148,(R (R Z4876 u8 8) u72 72),(R Z7712 u108 108),Z1148⟩,⟨(R u104 Z2045 104),Z5596,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R u121 Z2936 121),(R (R Z6722 u35 35) u99 99),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z718,Z4202,Z7302,Z718⟩,⟨Z1347,Z5025,Z1347,Z1347⟩,⟨(R u101 Z2322 101),Z5848,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3180,(R (R Z6820 u35 35) u99 99),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3310,Z6960,(R u65 Z67 65)⟩,⟨Z916,(R (R Z4747 u8 8) u72 72),(R (R Z7459 u35 35) u99 99),Z916⟩,⟨Z1514,Z5215,Z1514,Z1514⟩,⟨(R u98 Z2577 98),(R (R Z6142 u71 71) u108 108),(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨Z486,Z3566,(R (R (R Z7073 u35 35) u71 71) u99 99),Z486⟩,⟨Z1094,(R (R Z4815 u8 8) u72 72),(R (R Z7603 u35 35) u99 99),Z1094⟩,⟨Z1631,Z5430,Z1631,Z1631⟩,⟨Z2806,Z6482,Z2806,Z2806⟩⟩,⟨⟨Z660,(R (R Z3978 u8 8) u72 72),Z7200,Z660⟩,⟨(R Z1197 u71 71),(R (R Z4896 u8 8) u72 72),(R (R Z7790 u35 35) u99 99),(R Z1197 u71 71)⟩,⟨Z2130,Z5703,Z2130,Z2130⟩,⟨(R u57 Z2955 57),Z6751,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z753,Z4314,(R (R Z7334 u35 35) u99 99),Z753⟩,⟨(R u91 Z1382 91),Z5073,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2374,Z5954,Z2374,Z2374⟩,⟨Z3205,(R Z6863 u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3353,(R Z6985 u108 108),(R Z164 u8 8)⟩,⟨Z936,(R (R Z4764 u8 8) u72 72),Z7495,Z936⟩,⟨Z1532,Z5329,Z1532,Z1532⟩,⟨(R u52 Z2651 52),Z6238,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z509,Z3619,(R (R Z7100 u71 71) u108 108),Z509⟩,⟨Z1110,(R (R Z4836 u8 8) u72 72),Z7632,Z1110⟩,⟨Z1653,Z5470,Z1653,Z1653⟩,⟨Z2855,(R (R Z6590 u35 35) u99 99),Z2855,Z2855⟩⟩,⟨⟨Z681,(R (R Z4042 u8 8) u72 72),Z7233,Z681⟩,⟨Z1223,Z4917,Z7840,Z1223⟩,⟨(R Z2219 u108 108),Z5750,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6773,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z784,Z4390,(R (R Z7368 u35 35) u99 99),Z784⟩,⟨(R u27 Z1401 27),Z5095,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2414,Z6022,Z2414,Z2414⟩,⟨Z3246,(R Z6886 u71 71),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3415,Z7024,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u52 Z1008 52),(R (R Z4782 u8 8) u72 72),(R (R Z7534 u35 35) u99 99),(R u52 Z1008 52)⟩,⟨Z1549,Z5375,Z1549,Z1549⟩,⟨(R u52 Z2667 52),Z6326,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z565,Z3763,(R (R (R (R Z7138 u35 35) u71 71) u99 99) u108 108),Z565⟩,⟨Z1132,(R (R Z4857 u8 8) u72 72),(R Z7671 u108 108),Z1132⟩,⟨(R u104 (R u98 Z1857 98) 104),Z5539,(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨Z2889,Z6664,Z2889,Z2889⟩⟩,⟨⟨Z702,Z4130,(R Z7275 u108 108),Z702⟩,⟨Z1249,Z4955,Z1249,Z1249⟩,⟨Z2238,Z5783,Z2238,Z2238⟩,⟨(R u121 Z3132 121),(R (R Z6797 u35 35) u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z815,Z4546,Z7399,Z815⟩,⟨Z1455,Z5137,Z1455,Z1455⟩,⟨Z2441,Z6054,Z2441,Z2441⟩,⟨Z3271,Z6915,Z3271,Z3271⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3276,Z6921,(R u1 Z6 1)⟩,⟨(R Z825 u72 72),Z4638,Z7408,(R Z825 u72 72)⟩,⟨Z1476,Z5154,Z1476,Z1476⟩,⟨Z2451,(R (R Z6066 u35 35) u99 99),Z2451,Z2451⟩⟩,⟨⟨(R Z294 u72 72),Z3441,Z7030,(R Z294 u72 72)⟩,⟨Z1027,(R (R Z4787 u8 8) u72 72),(R Z7547 u108 108),Z1027⟩,⟨(R u27 Z1558 27),Z5382,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2736 101),Z6348,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z588,Z3813,(R (R (R Z7144 u35 35) u71 71) u99 99),Z588⟩,⟨Z1137,(R (R Z4864 u8 8) u72 72),Z7677,Z1137⟩,⟨(R u101 Z1902 101),Z5548,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2900,Z6702,Z2900,Z2900⟩⟩,⟨⟨Z707,Z4154,Z7282,Z707⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4965,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2243,Z5793,Z2243,Z2243⟩,⟨(R u121 Z3143 121),Z6804,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3298,Z6943,(R u1 Z36 1)⟩,⟨Z896,(R (R Z4736 u8 8) u72 72),Z7433,Z896⟩,⟨Z1503,Z5188,Z1503,Z1503⟩,⟨(R u121 Z2516 121),(R Z6110 u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u65 Z447 65),Z3519,(R Z7057 u71 71),(R u65 Z447 65)⟩,⟨Z1070,(R (R Z4803 u8 8) u72 72),Z7575,Z1070⟩,⟨(R u91 Z1597 91),Z5412,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2786,Z6442,Z2786,Z2786⟩⟩,⟨⟨Z624,Z3874,Z7183,Z624⟩,⟨Z1162,(R (R Z4883 u8 8) u72 72),(R (R (R Z7776 u35 35) u99 99) u108 108),Z1162⟩,⟨(R u104 (R (R Z2061 u72 72) u102 102) 104),Z5648,(R u104 (R (R Z2061 u72 72) u102 102) 104),(R u104 (R (R Z2061 u72 72) u102 102) 104)⟩,⟨(R u121 Z2941 121),(R Z6731 u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z723,Z4222,(R (R Z7311 u35 35) u99 99),Z723⟩,⟨Z1354,Z5036,Z1354,Z1354⟩,⟨Z2345,Z5853,Z2345,Z2345⟩,⟨Z3192,Z6827,Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z88,Z3315,Z6969,Z88⟩,⟨Z924,(R (R Z4752 u8 8) u72 72),(R Z7473 u108 108),Z924⟩,⟨Z1519,Z5270,Z1519,Z1519⟩,⟨(R Z2589 u116 116),(R Z6162 u71 71),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z495,Z3591,(R Z7082 u71 71),Z495⟩,⟨Z1099,(R (R Z4821 u8 8) u72 72),(R Z7616 u108 108),Z1099⟩,⟨Z1640,Z5443,Z1640,Z1640⟩,⟨(R (R Z2829 u39 39) u53 53),(R (R Z6500 u35 35) u99 99),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z670,(R (R Z3998 u8 8) u72 72),Z7212,Z670⟩,⟨Z1202,(R (R Z4901 u8 8) u72 72),(R Z7820 u108 108),Z1202⟩,⟨(R u98 Z2160 98),Z5716,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2977 121),Z6758,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z766,Z4338,Z7341,Z766⟩,⟨(R u91 Z1388 91),Z5081,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2381 u102 102),Z5974,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3210,Z6869,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z176,Z3375,(R (R Z7003 u35 35) u99 99),Z176⟩,⟨(R u91 Z971 91),(R (R Z4770 u8 8) u72 72),Z7506,(R u91 Z971 91)⟩,⟨Z1538,Z5339,Z1538,Z1538⟩,⟨(R u52 Z2656 52),(R Z6266 u108 108),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u27 Z522 27),Z3729,(R (R (R Z7109 u35 35) u71 71) u99 99),(R u27 Z522 27)⟩,⟨Z1115,(R (R Z4844 u8 8) u72 72),Z7640,Z1115⟩,⟨Z1658,Z5487,Z1658,Z1658⟩,⟨(R u52 Z2860 52),(R Z6632 u108 108),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z686,Z4066,Z7242,Z686⟩,⟨Z1228,Z4924,Z1228,Z1228⟩,⟨Z2227,Z5765,Z2227,Z2227⟩,⟨(R u52 Z3072 52),Z6779,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R Z798 u8 8),Z4414,(R Z7382 u108 108),(R Z798 u8 8)⟩,⟨(R u91 Z1422 91),Z5106,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2427,(R Z6032 u71 71),Z2427,Z2427⟩,⟨Z3259,(R Z6900 u71 71),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3280,Z6927,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R Z829 u72 72),Z4662,(R Z7416 u108 108),(R Z829 u72 72)⟩,⟨Z1487,Z5169,Z1487,Z1487⟩,⟨(R Z2461 u40 40),(R Z6075 u108 108),(R Z2461 u40 40),(R Z2461 u40 40)⟩⟩,⟨⟨(R Z298 u102 102),Z3447,(R Z7037 u71 71),(R Z298 u102 102)⟩,⟨(R Z1037 u116 116),(R (R Z4791 u8 8) u72 72),Z7552,(R Z1037 u116 116)⟩,⟨(R u27 Z1565 27),Z5393,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2745 101),(R Z6374 u108 108),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z602,Z3823,(R (R Z7157 u71 71) u108 108),Z602⟩,⟨Z1141,(R (R Z4868 u8 8) u72 72),Z7686,Z1141⟩,⟨(R u38 (R u37 Z1914 37) 38),Z5578,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u57 Z2929 57),Z6714,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z711,Z4174,Z7291,Z711⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5009,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),Z5820,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3155,(R (R Z6809 u35 35) u99 99),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3303,Z6948,(R u1 Z41 1)⟩,⟨Z906,(R (R Z4740 u8 8) u72 72),Z7439,Z906⟩,⟨Z1507,Z5192,Z1507,Z1507⟩,⟨(R u121 Z2529 121),(R Z6124 u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z462,Z3525,(R Z7065 u71 71),Z462⟩,⟨Z1079,(R (R Z4807 u8 8) u72 72),Z7582,Z1079⟩,⟨Z1620,Z5420,Z1620,Z1620⟩,⟨Z2794,(R (R Z6458 u35 35) u99 99),Z2794,Z2794⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3880,Z7190,(R (R Z642 u5 5) u45 45)⟩,⟨Z1178,(R (R Z4888 u8 8) u72 72),(R (R (R Z7781 u35 35) u99 99) u108 108),Z1178⟩,⟨(R u121 Z2096 121),Z5674,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2945 121),(R Z6735 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z732,Z4242,Z7319,Z732⟩,⟨Z1358,Z5057,Z1358,Z1358⟩,⟨Z2358,Z5863,Z2358,Z2358⟩,⟨Z3198,Z6837,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3321,(R Z6975 u108 108),(R u65 Z116 65)⟩,⟨Z929,(R (R Z4757 u8 8) u72 72),Z7480,Z929⟩,⟨Z1525,Z5295,Z1525,Z1525⟩,⟨(R Z2642 u116 116),(R (R Z6200 u35 35) u99 99),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z499,Z3603,(R (R Z7088 u71 71) u108 108),Z499⟩,⟨Z1103,(R (R Z4825 u8 8) u72 72),Z7621,Z1103⟩,⟨Z1644,Z5456,Z1644,Z1644⟩,⟨Z2837,Z6526,Z2837,Z2837⟩⟩,⟨⟨Z674,(R (R Z4014 u8 8) u72 72),Z7224,Z674⟩,⟨Z1208,Z4907,(R Z7825 u108 108),Z1208⟩,⟨(R Z2166 u108 108),Z5734,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2981 121),Z6763,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z775 u71 71),Z4358,Z7347,(R Z775 u71 71)⟩,⟨(R u91 Z1392 91),Z5085,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2392,Z5984,Z2392,Z2392⟩,⟨Z3233,Z6875,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3384,(R (R Z7008 u35 35) u99 99),(R Z188 u72 72)⟩,⟨(R u91 Z980 91),(R (R Z4774 u8 8) u72 72),(R (R Z7513 u35 35) u99 99),(R u91 Z980 91)⟩,⟨Z1542,Z5354,Z1542,Z1542⟩,⟨(R u52 Z2660 52),Z6276,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R u91 Z548 91),Z3747,(R Z7115 u71 71),(R u91 Z548 91)⟩,⟨Z1125,(R (R Z4848 u8 8) u72 72),(R (R Z7655 u35 35) u99 99),Z1125⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5493,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2868,(R Z6642 u108 108),Z2868,Z2868⟩⟩,⟨⟨Z690,Z4090,(R (R Z7259 u35 35) u99 99),Z690⟩,⟨Z1234,Z4930,Z1234,Z1234⟩,⟨Z2231,Z5772,Z2231,Z2231⟩,⟨(R Z3101 u108 108),Z6787,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z803 u8 8),Z4498,Z7387,(R Z803 u8 8)⟩,⟨(R u91 Z1426 91),Z5123,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2432,Z6040,Z2432,Z2432⟩,⟨Z3264,Z6905,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3284,Z6932,(R u65 Z22 65)⟩,⟨(R u65 Z862 65),Z4714,Z7422,(R u65 Z862 65)⟩,⟨Z1494,Z5176,Z1494,Z1494⟩,⟨(R u104 Z2469 104),Z6084,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3471,(R (R (R Z7044 u35 35) u71 71) u99 99),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R Z1041 u116 116),(R (R Z4795 u8 8) u72 72),Z7559,(R Z1041 u116 116)⟩,⟨(R u91 Z1580 91),Z5399,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2764,Z6390,Z2764,Z2764⟩⟩,⟨⟨Z612,Z3854,(R Z7166 u71 71),Z612⟩,⟨Z1145,(R (R Z4873 u8 8) u72 72),(R (R Z7702 u35 35) u99 99),Z1145⟩,⟨(R u101 Z1998 101),Z5587,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2933 121),Z6718,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z715,Z4190,(R (R Z7298 u35 35) u99 99),Z715⟩,⟨Z1330,Z5021,Z1330,Z1330⟩,⟨(R u101 Z2316 101),Z5844,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3173,Z6815,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3307,Z6956,(R u65 Z64 65)⟩,⟨Z911,(R (R Z4744 u8 8) u72 72),(R (R Z7455 u35 35) u99 99),Z911⟩,⟨Z1511,Z5201,Z1511,Z1511⟩,⟨(R u52 Z2554 52),(R (R (R Z6134 u35 35) u71 71) u99 99),(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨Z482,Z3548,(R Z7069 u71 71),Z482⟩,⟨Z1091,(R (R Z4812 u8 8) u72 72),(R (R Z7599 u35 35) u99 99),Z1091⟩,⟨Z1628,Z5427,Z1628,Z1628⟩,⟨(R Z2803 u102 102),Z6471,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z647,Z3886,Z7196,Z647⟩,⟨Z1189,(R (R Z4893 u8 8) u72 72),(R (R Z7786 u35 35) u99 99),Z1189⟩,⟨(R u121 Z2109 121),Z5691,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2950 57),(R Z6743 u71 71),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z738,Z4258,(R Z7325 u108 108),Z738⟩,⟨(R u91 Z1379 91),Z5069,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2367,Z5870,Z2367,Z2367⟩,⟨Z3202,(R (R Z6853 u35 35) u99 99),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z149,Z3339,Z6980,Z149⟩,⟨Z933,(R (R Z4761 u8 8) u72 72),Z7489,Z933⟩,⟨Z1529,Z5324,Z1529,Z1529⟩,⟨(R u52 Z2648 52),Z6222,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z506,Z3615,(R Z7095 u71 71),Z506⟩,⟨Z1107,(R (R Z4833 u8 8) u72 72),Z7626,Z1107⟩,⟨Z1649,Z5462,Z1649,Z1649⟩,⟨Z2847,(R (R Z6580 u35 35) u99 99),Z2847,Z2847⟩⟩,⟨⟨Z678,(R (R Z4030 u8 8) u72 72),(R (R Z7229 u35 35) u99 99),Z678⟩,⟨Z1216,Z4913,Z7834,Z1216⟩,⟨Z2193,Z5747,Z2193,Z2193⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6768,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z780,Z4374,(R (R Z7364 u35 35) u99 99),Z780⟩,⟨(R u27 Z1396 27),Z5090,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2409,(R Z6004 u108 108),Z2409,Z2409⟩,⟨Z3240,Z6882,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3390,(R Z7020 u108 108),(R Z192 u72 72)⟩,⟨Z1001,(R (R Z4779 u8 8) u72 72),Z7520,Z1001⟩,⟨Z1546,Z5369,Z1546,Z1546⟩,⟨(R u52 Z2664 52),Z6308,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R u91 Z557 91),Z3758,(R (R Z7121 u71 71) u108 108),(R u91 Z557 91)⟩,⟨Z1129,(R (R Z4854 u8 8) u72 72),(R Z7667 u108 108),Z1129⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5507,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u52 Z2877 52),(R Z6650 u108 108),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z699,Z4114,(R (R Z7264 u35 35) u99 99),Z699⟩,⟨Z1242,Z4948,Z1242,Z1242⟩,⟨Z2235,Z5776,Z2235,Z2235⟩,⟨(R u57 Z3106 57),Z6793,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z809,Z4526,Z7395,Z809⟩,⟨(R u91 Z1430 91),Z5129,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2436,Z6050,Z2436,Z2436⟩,⟨Z3268,Z6911,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3293,(R (R Z6937 u35 35) u99 99),(R u65 Z28 65)⟩,⟨(R u65 Z875 65),Z4730,Z7428,(R u65 Z875 65)⟩,⟨Z1499,Z5183,Z1499,Z1499⟩,⟨(R u104 Z2476 104),Z6096,(R u104 Z2476 104),(R u104 Z2476 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3491,(R Z7052 u71 71),(R u65 Z434 65)⟩,⟨(R Z1063 u5 5),(R (R Z4799 u8 8) u72 72),(R (R Z7569 u35 35) u99 99),(R Z1063 u5 5)⟩,⟨(R u91 Z1590 91),Z5404,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2780,Z6406,Z2780,Z2780⟩⟩,⟨⟨(R Z616 u108 108),Z3863,Z7177,(R Z616 u108 108)⟩,⟨Z1151,(R (R Z4878 u8 8) u72 72),(R Z7715 u108 108),Z1151⟩,⟨(R u104 Z2054 104),Z5601,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 Z2937 121),(R Z6724 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z719,Z4206,Z7304,Z719⟩,⟨Z1350,Z5026,Z1350,Z1350⟩,⟨Z2325,Z5849,Z2325,Z2325⟩,⟨Z3181,(R Z6822 u108 108),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3311,(R (R Z6962 u35 35) u99 99),(R u98 (R u65 Z68 65) 98)⟩,⟨Z918,(R (R Z4748 u8 8) u72 72),(R Z7468 u108 108),Z918⟩,⟨Z1515,Z5221,Z1515,Z1515⟩,⟨(R u98 Z2584 98),(R (R Z6143 u71 71) u108 108),(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z488,Z3572,(R (R Z7075 u71 71) u108 108),Z488⟩,⟨Z1095,(R (R Z4816 u8 8) u72 72),(R (R Z7604 u35 35) u99 99),Z1095⟩,⟨Z1632,Z5431,Z1632,Z1632⟩,⟨Z2811,Z6486,Z2811,Z2811⟩⟩,⟨⟨Z665,(R (R Z3982 u8 8) u72 72),Z7203,Z665⟩,⟨(R Z1198 u71 71),(R (R Z4897 u8 8) u72 72),(R (R Z7794 u35 35) u99 99),(R Z1198 u71 71)⟩,⟨Z2140,Z5705,Z2140,Z2140⟩,⟨(R u121 Z2973 121),Z6752,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z754,Z4322,(R Z7336 u108 108),Z754⟩,⟨(R u91 Z1383 91),Z5074,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2376 u102 102),Z5956,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3206,(R Z6864 u108 108),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z165,Z3355,Z6986,Z165⟩,⟨(R u27 Z941 27),(R (R Z4765 u8 8) u72 72),Z7498,(R u27 Z941 27)⟩,⟨Z1533,Z5333,Z1533,Z1533⟩,⟨(R u52 Z2652 52),Z6244,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨Z510,Z3620,(R Z7101 u71 71),Z510⟩,⟨Z1111,(R (R Z4838 u8 8) u72 72),(R (R Z7634 u35 35) u99 99),Z1111⟩,⟨Z1654,Z5474,Z1654,Z1654⟩,⟨Z2856,(R (R Z6592 u35 35) u99 99),Z2856,Z2856⟩⟩,⟨⟨Z682,(R (R Z4046 u8 8) u72 72),Z7235,Z682⟩,⟨(R Z1224 u8 8),Z4918,Z7841,(R Z1224 u8 8)⟩,⟨(R (R Z2220 u99 99) u108 108),Z5751,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6774,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z787,Z4394,(R Z7377 u108 108),Z787⟩,⟨(R u27 Z1402 27),Z5099,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2415,Z6024,Z2415,Z2415⟩,⟨Z3247,(R Z6889 u71 71),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),Z3417,Z7025,(R u101 (R u65 Z239 65) 101)⟩,⟨Z1016,(R (R Z4783 u8 8) u72 72),(R (R Z7536 u35 35) u99 99),Z1016⟩,⟨Z1550,Z5376,Z1550,Z1550⟩,⟨(R u52 Z2673 52),Z6328,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z576,Z3764,(R (R (R Z7139 u35 35) u71 71) u99 99),Z576⟩,⟨Z1133,(R (R Z4858 u8 8) u72 72),(R Z7672 u108 108),Z1133⟩,⟨(R u101 Z1895 101),Z5543,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u104 Z2893 104),Z6672,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z703,Z4134,(R Z7276 u108 108),Z703⟩,⟨(R Z1250 u72 72),Z4957,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2239,Z5785,Z2239,Z2239⟩,⟨(R u121 Z3136 121),(R Z6799 u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z816,Z4550,Z7400,Z816⟩,⟨Z1467,Z5141,Z1467,Z1467⟩,⟨Z2442,Z6055,Z2442,Z2442⟩,⟨Z3272,Z6916,Z3272,Z3272⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3277,(R (R Z6923 u35 35) u99 99),(R u1 Z9 1)⟩,⟨Z826,Z4642,Z7411,Z826⟩,⟨Z1481,Z5160,Z1481,Z1481⟩,⟨Z2454,(R (R Z6068 u35 35) u99 99),Z2454,Z2454⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3443,Z7034,(R (R Z295 u72 72) u102 102)⟩,⟨Z1029,(R (R Z4788 u8 8) u72 72),(R Z7549 u108 108),Z1029⟩,⟨(R u27 Z1559 27),Z5383,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2738 101),Z6350,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z592,Z3816,(R (R Z7152 u71 71) u108 108),Z592⟩,⟨Z1138,(R (R Z4865 u8 8) u72 72),Z7679,Z1138⟩,⟨(R u101 Z1903 101),Z5569,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u104 Z2901 104),Z6704,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z708,Z4158,Z7284,Z708⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4968,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2245,Z5799,Z2245,Z2245⟩,⟨(R u121 Z3144 121),Z6805,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3299,Z6944,(R u1 Z37 1)⟩,⟨Z901,(R (R Z4737 u8 8) u72 72),(R (R Z7435 u35 35) u99 99),Z901⟩,⟨Z1504,Z5189,Z1504,Z1504⟩,⟨(R u121 Z2519 121),(R Z6114 u71 71),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u65 Z450 65),Z3521,(R (R (R Z7059 u35 35) u71 71) u99 99),(R u65 Z450 65)⟩,⟨Z1072,(R (R Z4804 u8 8) u72 72),Z7577,Z1072⟩,⟨(R u91 Z1598 91),Z5414,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2788,Z6446,Z2788,Z2788⟩⟩,⟨⟨Z630,Z3875,Z7185,Z630⟩,⟨Z1164,(R (R Z4885 u8 8) u72 72),(R (R (R Z7777 u35 35) u99 99) u108 108),Z1164⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z5656,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 Z2942 121),(R Z6732 u71 71),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z724,Z4226,(R Z7313 u108 108),Z724⟩,⟨Z1355,Z5037,Z1355,Z1355⟩,⟨Z2348,Z5854,Z2348,Z2348⟩,⟨Z3193,(R (R Z6830 u35 35) u99 99),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3316,Z6970,(R u1 Z89 1)⟩,⟨Z925,(R (R Z4753 u8 8) u72 72),Z7474,Z925⟩,⟨Z1520,Z5282,Z1520,Z1520⟩,⟨(R u52 Z2595 52),(R Z6166 u71 71),(R u52 Z2595 52),(R u52 Z2595 52)⟩⟩,⟨⟨Z496,Z3596,(R Z7083 u71 71),Z496⟩,⟨Z1100,(R (R Z4822 u8 8) u72 72),(R Z7617 u108 108),Z1100⟩,⟨Z1641,Z5447,Z1641,Z1641⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z6508 u108 108),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z671,(R (R Z4002 u8 8) u72 72),Z7213,Z671⟩,⟨Z1203,(R (R Z4902 u8 8) u72 72),(R Z7821 u108 108),Z1203⟩,⟨(R u98 Z2161 98),Z5725,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2978 121),Z6759,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z771 u71 71),Z4342,Z7342,(R Z771 u71 71)⟩,⟨(R u91 Z1389 91),Z5082,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2382,Z5978,Z2382,Z2382⟩,⟨Z3211,Z6871,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z181,Z3376,(R (R Z7004 u35 35) u99 99),Z181⟩,⟨(R u91 Z973 91),(R (R Z4771 u8 8) u72 72),Z7507,(R u91 Z973 91)⟩,⟨Z1539,Z5348,Z1539,Z1539⟩,⟨(R u52 Z2657 52),(R Z6267 u108 108),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u91 Z541 91),Z3742,(R (R Z7111 u71 71) u108 108),(R u91 Z541 91)⟩,⟨Z1122,(R (R Z4845 u8 8) u72 72),Z7642,Z1122⟩,⟨(R u98 Z1752 98),Z5490,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2863,(R Z6633 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z687,Z4078,Z7245,Z687⟩,⟨Z1229,Z4926,Z1229,Z1229⟩,⟨Z2228,Z5769,Z2228,Z2228⟩,⟨Z3075,Z6781,Z3075,Z3075⟩⟩,⟨⟨(R Z799 u8 8),Z4470,Z7383,(R Z799 u8 8)⟩,⟨(R u91 Z1423 91),Z5115,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2429,Z6034,Z2429,Z2429⟩,⟨Z3260,Z6901,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3281,Z6929,(R u65 Z19 65)⟩,⟨Z830,Z4666,Z7417,Z830⟩,⟨Z1488,Z5171,Z1488,Z1488⟩,⟨(R u104 Z2463 104),(R Z6076 u108 108),(R u104 Z2463 104),(R u104 Z2463 104)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3458,(R Z7038 u71 71),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1038 u116 116),(R (R Z4792 u8 8) u72 72),Z7554,(R Z1038 u116 116)⟩,⟨(R u27 Z1566 27),Z5394,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2746 101),(R Z6376 u108 108),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z603,Z3824,(R Z7160 u71 71),Z603⟩,⟨Z1142,(R (R Z4869 u8 8) u72 72),(R (R (R Z7698 u35 35) u99 99) u108 108),Z1142⟩,⟨(R u38 (R u37 Z1915 37) 38),Z5580,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u121 Z2930 121),Z6715,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z712,Z4178,Z7294,Z712⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5013,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),Z5830,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3158,(R Z6811 u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3304,(R (R Z6950 u35 35) u99 99),(R u1 Z43 1)⟩,⟨Z908,(R (R Z4741 u8 8) u72 72),Z7441,Z908⟩,⟨Z1508,Z5193,Z1508,Z1508⟩,⟨(R u121 Z2532 121),(R Z6126 u71 71),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z471,Z3545,(R Z7066 u71 71),Z471⟩,⟨Z1083,(R (R Z4809 u8 8) u72 72),Z7585,Z1083⟩,⟨Z1621,Z5421,Z1621,Z1621⟩,⟨Z2797,(R (R Z6460 u35 35) u99 99),Z2797,Z2797⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3881,Z7191,(R (R Z643 u5 5) u45 45)⟩,⟨Z1181,(R (R Z4890 u8 8) u72 72),(R (R Z7782 u35 35) u99 99),Z1181⟩,⟨(R u121 Z2100 121),Z5675,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2946,(R Z6736 u71 71),Z2946,Z2946⟩⟩,⟨⟨Z733,Z4246,Z7320,Z733⟩,⟨(R u27 Z1363 27),Z5060,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2359,Z5865,Z2359,Z2359⟩,⟨Z3199,(R (R (R Z6849 u35 35) u99 99) u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3323,Z6976,(R u65 Z117 65)⟩,⟨Z930,(R (R Z4758 u8 8) u72 72),Z7481,Z930⟩,⟨Z1526,Z5297,Z1526,Z1526⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6206 u108 108),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩⟩,⟨⟨Z500,Z3604,(R Z7090 u71 71),Z500⟩,⟨Z1104,(R (R Z4826 u8 8) u72 72),Z7622,Z1104⟩,⟨Z1646,Z5457,Z1646,Z1646⟩,⟨Z2839,(R (R (R Z6574 u35 35) u99 99) u108 108),Z2839,Z2839⟩⟩,⟨⟨Z675,(R (R Z4018 u8 8) u72 72),Z7225,Z675⟩,⟨Z1210,Z4908,(R Z7830 u108 108),Z1210⟩,⟨Z2170,Z5735,Z2170,Z2170⟩,⟨(R u121 Z2982 121),Z6764,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4362,Z7350,(R Z776 u71 71)⟩,⟨(R u91 Z1393 91),Z5086,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2401,Z5986,Z2401,Z2401⟩,⟨Z3234,Z6876,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3385,(R Z7016 u108 108),(R Z189 u72 72)⟩,⟨(R u91 Z982 91),(R (R Z4775 u8 8) u72 72),(R Z7515 u108 108),(R u91 Z982 91)⟩,⟨Z1543,Z5359,Z1543,Z1543⟩,⟨(R u52 Z2661 52),Z6294,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u91 Z550 91),Z3754,(R Z7116 u71 71),(R u91 Z550 91)⟩,⟨Z1126,(R (R Z4849 u8 8) u72 72),(R (R Z7657 u35 35) u99 99),Z1126⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5501,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u52 Z2870 52),(R Z6644 u108 108),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z691,Z4094,(R (R Z7260 u35 35) u99 99),Z691⟩,⟨Z1236,Z4933,Z1236,Z1236⟩,⟨Z2232,Z5773,Z2232,Z2232⟩,⟨(R (R Z3102 u108 108) u116 116),Z6788,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z804,Z4502,Z7389,Z804⟩,⟨(R u91 Z1427 91),Z5124,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2433,Z6042,Z2433,Z2433⟩,⟨Z3265,Z6906,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3289,Z6933,(R u65 Z24 65)⟩,⟨(R u65 Z866 65),Z4718,Z7423,(R u65 Z866 65)⟩,⟨Z1495,Z5177,Z1495,Z1495⟩,⟨(R u104 Z2470 104),Z6090,(R u104 Z2470 104),(R u104 Z2470 104)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3472,(R (R Z7046 u71 71) u108 108),(R (R Z326 u5 5) u39 39)⟩,⟨Z1042,(R (R Z4796 u8 8) u72 72),Z7565,Z1042⟩,⟨(R u91 Z1584 91),Z5400,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2768,Z6394,Z2768,Z2768⟩⟩,⟨⟨(R Z613 u108 108),Z3859,(R Z7171 u71 71),(R Z613 u108 108)⟩,⟨Z1146,(R (R Z4874 u8 8) u72 72),(R (R Z7703 u35 35) u99 99),Z1146⟩,⟨(R u104 Z2042 104),Z5591,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u121 Z2934 121),Z6719,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z716,Z4194,(R Z7300 u108 108),Z716⟩,⟨Z1344,Z5022,Z1344,Z1344⟩,⟨(R u101 Z2317 101),Z5845,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3174,Z6816,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3308,Z6957,(R u98 (R u65 Z65 65) 98)⟩,⟨Z913,(R (R Z4745 u8 8) u72 72),(R (R Z7456 u35 35) u99 99),Z913⟩,⟨Z1512,Z5204,Z1512,Z1512⟩,⟨(R u98 Z2573 98),(R (R (R Z6136 u35 35) u71 71) u99 99),(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨Z484,Z3550,(R Z7070 u71 71),Z484⟩,⟨Z1092,(R (R Z4813 u8 8) u72 72),(R (R Z7600 u35 35) u99 99),Z1092⟩,⟨Z1629,Z5428,Z1629,Z1629⟩,⟨(R Z2804 u102 102),Z6472,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z651,Z3891,Z7197,Z651⟩,⟨(R Z1195 u71 71),(R (R Z4894 u8 8) u72 72),(R (R Z7788 u35 35) u99 99),(R Z1195 u71 71)⟩,⟨(R Z2112 u97 97),Z5695,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2952 57),Z6748,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z739,Z4266,Z7326,Z739⟩,⟨(R u91 Z1380 91),Z5071,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2368,Z5871,Z2368,Z2368⟩,⟨Z3203,(R (R Z6854 u35 35) u99 99),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3351,Z6981,(R Z162 u8 8)⟩,⟨Z934,(R (R Z4762 u8 8) u72 72),(R (R Z7492 u35 35) u99 99),Z934⟩,⟨Z1530,Z5326,Z1530,Z1530⟩,⟨(R u52 Z2649 52),Z6230,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z507,Z3616,(R Z7096 u71 71),Z507⟩,⟨Z1108,(R (R Z4834 u8 8) u72 72),Z7630,Z1108⟩,⟨Z1651,Z5465,Z1651,Z1651⟩,⟨Z2853,(R (R Z6582 u35 35) u99 99),Z2853,Z2853⟩⟩,⟨⟨Z679,(R (R Z4034 u8 8) u72 72),(R Z7231 u108 108),Z679⟩,⟨Z1219,Z4914,Z7835,Z1219⟩,⟨Z2209,Z5748,Z2209,Z2209⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6770 u35 35) u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z781,Z4378,(R (R Z7365 u35 35) u99 99),Z781⟩,⟨(R u27 Z1397 27),Z5091,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2411,Z6008,Z2411,Z2411⟩,⟨Z3241,Z6883,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3412,(R Z7021 u108 108),(R Z193 u72 72)⟩,⟨(R u52 Z1002 52),(R (R Z4780 u8 8) u72 72),(R (R (R Z7532 u35 35) u99 99) u108 108),(R u52 Z1002 52)⟩,⟨Z1547,Z5370,Z1547,Z1547⟩,⟨(R u52 Z2665 52),(R Z6321 u108 108),(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R u91 Z558 91),Z3760,(R Z7122 u71 71),(R u91 Z558 91)⟩,⟨Z1130,(R (R Z4855 u8 8) u72 72),(R Z7668 u108 108),Z1130⟩,⟨Z1818,Z5510,Z1818,Z1818⟩,⟨Z2887,(R Z6652 u108 108),Z2887,Z2887⟩⟩,⟨⟨Z700,Z4122,(R Z7272 u108 108),Z700⟩,⟨Z1245,Z4952,Z1245,Z1245⟩,⟨Z2236,Z5779,Z2236,Z2236⟩,⟨(R u57 Z3112 57),Z6794,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z810,Z4538,Z7396,Z810⟩,⟨Z1446,Z5131,Z1446,Z1446⟩,⟨Z2438,Z6052,Z2438,Z2438⟩,⟨Z3269,Z6912,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3294,(R Z6939 u108 108),(R u65 Z29 65)⟩,⟨Z878,(R (R Z4733 u8 8) u72 72),Z7429,Z878⟩,⟨Z1500,Z5184,Z1500,Z1500⟩,⟨Z2477,Z6098,Z2477,Z2477⟩⟩,⟨⟨(R u65 Z437 65),Z3493,(R Z7054 u71 71),(R u65 Z437 65)⟩,⟨(R (R Z1065 u5 5) u53 53),(R (R Z4800 u8 8) u72 72),(R Z7571 u108 108),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u91 Z1591 91),Z5405,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2781,(R Z6422 u108 108),Z2781,Z2781⟩⟩,⟨⟨(R Z617 u108 108),Z3866,(R (R Z7179 u35 35) u99 99),(R Z617 u108 108)⟩,⟨Z1152,(R (R Z4879 u8 8) u72 72),(R Z7716 u108 108),Z1152⟩,⟨(R u104 (R Z2058 u102 102) 104),Z5604,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R u121 Z2938 121),Z6725,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z720,Z4210,Z7305,Z720⟩,⟨Z1351,Z5029,Z1351,Z1351⟩,⟨Z2329,Z5850,Z2329,Z2329⟩,⟨Z3184,Z6823,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3312,(R Z6964 u108 108),(R u65 Z69 65)⟩,⟨Z920,(R (R Z4749 u8 8) u72 72),(R Z7469 u108 108),Z920⟩,⟨Z1516,Z5230,Z1516,Z1516⟩,⟨Z2585,(R Z6148 u71 71),Z2585,Z2585⟩⟩,⟨⟨Z489,Z3574,(R Z7076 u71 71),Z489⟩,⟨Z1096,(R (R Z4818 u8 8) u72 72),(R Z7612 u108 108),Z1096⟩,⟨Z1634,Z5432,Z1634,Z1634⟩,⟨Z2813,Z6489,Z2813,Z2813⟩⟩,⟨⟨Z666,(R (R Z3986 u8 8) u72 72),(R (R Z7206 u35 35) u99 99),Z666⟩,⟨(R Z1199 u71 71),(R (R Z4898 u8 8) u72 72),(R (R Z7795 u35 35) u99 99),(R Z1199 u71 71)⟩,⟨(R u98 Z2148 98),Z5709,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2974 121),Z6753,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z757,Z4326,Z7337,Z757⟩,⟨(R u91 Z1384 91),Z5076,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2377 u102 102),(R Z5958 u71 71),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3207,(R Z6866 u108 108),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3357,Z6989,(R Z166 u8 8)⟩,⟨(R u91 Z964 91),(R (R Z4766 u8 8) u72 72),Z7499,(R u91 Z964 91)⟩,⟨Z1535,Z5334,Z1535,Z1535⟩,⟨(R u52 Z2653 52),Z6248,(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z511,Z3708,(R Z7105 u71 71),Z511⟩,⟨Z1112,(R (R Z4840 u8 8) u72 72),(R Z7636 u108 108),Z1112⟩,⟨Z1655,Z5476,Z1655,Z1655⟩,⟨Z2857,(R (R Z6594 u35 35) u99 99),Z2857,Z2857⟩⟩,⟨⟨Z683,Z4050,Z7236,Z683⟩,⟨(R Z1225 u8 8),Z4920,Z7846,(R Z1225 u8 8)⟩,⟨(R (R Z2221 u99 99) u108 108),Z5752,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨Z3052,Z6776,Z3052,Z3052⟩⟩,⟨⟨Z789,Z4402,(R Z7378 u108 108),Z789⟩,⟨(R u27 Z1403 27),Z5100,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2416,Z6026,Z2416,Z2416⟩,⟨Z3251,(R (R (R Z6892 u35 35) u71 71) u99 99),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z247,Z3418,Z7026,Z247⟩,⟨Z1018,(R (R Z4784 u8 8) u72 72),(R (R Z7537 u35 35) u99 99),Z1018⟩,⟨Z1552,Z5377,Z1552,Z1552⟩,⟨(R u101 Z2729 101),Z6338,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z578,Z3799,(R (R (R Z7140 u35 35) u71 71) u99 99),Z578⟩,⟨Z1134,(R (R Z4860 u8 8) u72 72),Z7673,Z1134⟩,⟨(R u101 Z1896 101),Z5544,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2894,Z6678,Z2894,Z2894⟩⟩,⟨⟨Z704,Z4142,(R Z7277 u108 108),Z704⟩,⟨(R Z1251 u72 72),Z4959,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2240,Z5787,Z2240,Z2240⟩,⟨(R u121 Z3137 121),Z6800,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z819,Z4594,(R (R Z7402 u35 35) u99 99),Z819⟩,⟨Z1469,Z5149,Z1469,Z1469⟩,⟨Z2445,Z6056,Z2445,Z2445⟩,⟨Z3273,Z6917,Z3273,Z3273⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39108 ok39108)
