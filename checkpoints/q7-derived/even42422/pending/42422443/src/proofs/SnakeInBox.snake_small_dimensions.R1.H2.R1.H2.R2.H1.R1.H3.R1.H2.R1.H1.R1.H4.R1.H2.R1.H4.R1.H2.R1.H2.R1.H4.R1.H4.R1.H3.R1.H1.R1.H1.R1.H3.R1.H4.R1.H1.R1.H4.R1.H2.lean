import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s16658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 130853897093228) (lf 57349) (lf 57349)) (lf 8560081976655523119240) (lf 12839492374438441861148) (lf 3473723)) (node (node (lf 1319055) (lf 1071978764487606284) (lf 1319055) (lf 1319055)) (lf 417827) (lf 128108541542568) (lf 6346391613663047041048)) (node (node (lf 102265185853586) (lf 127554087092256) (lf 102265185853586) (lf 102265185853586)) (lf 139100906021045) (lf 2023655) (lf 1026906484464451612)) (node (node (lf 10625756967207516225564) (lf 130849266565212) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 581641) (lf 70926889394241) (lf 136347495825504))) (node (node (node (lf 89070240841860) (lf 846751502910849032) (lf 89070240841860) (lf 89070240841860)) (lf 33538393350157) (lf 70925010329693) (lf 3277149)) (node (node (lf 83418980732527781374738436) (lf 693635712649740308) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 93696104730989123072213014) (lf 110621361578709332567834670) (lf 864774697781821464)) (node (node (lf 51131384602653) (lf 127554355527716) (lf 51131384602653) (lf 51131384602653)) (lf 4228341791) (lf 16980598971) (lf 1144006672785342504)) (node (lf 1859747) (lf 14430150867) (lf 3383707) (lf 1466380))) (node (node (node (lf 9597689991) (lf 846761396367736844) (lf 9597689991) (lf 9597689991)) (lf 11879702695) (lf 128108474425509) (lf 3260783)) (node (node (lf 10268893319) (lf 122055723565076) (lf 10268893319) (lf 10268893319)) (lf 4362543145) (lf 62129722695729) (lf 1143997876692451352)) (node (node (lf 34636831121423) (lf 12617220156) (lf 34636831121423) (lf 34636831121423)) (lf 35738221944865) (lf 139105000128700) (lf 1116987273641721900)) (node (lf 11342766243) (lf 1108003719927611542) (lf 3227925) (lf 16577200160))) (node (node (node (lf 106507) (lf 12616957964) (lf 106507) (lf 106507)) (lf 35737416605737) (lf 9076843046387410583718) (lf 3539325)) (node (node (lf 84122774184073) (lf 10335518746) (lf 84122774184073) (lf 84122774184073)) (lf 16845873339) (lf 9224480056518695862450) (lf 783712103512260636)) (node (node (lf 8191210140627843104918) (lf 884828) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9445602264933595545776) (lf 2105473) (lf 1135012667535917120)) (node (lf 57727649128457) (lf 8120967193) (lf 3178801) (lf 2023516)))) (node (node (node (node (lf 155655) (lf 78074452492296) (lf 155655) (lf 155655)) (lf 12550791341) (lf 69825364451359) (lf 3375425)) (node (node (lf 1450145) (lf 87970459942926) (lf 1450145) (lf 1450145)) (lf 1466531) (lf 7315742819) (lf 9297870665461944008728)) (node (node (lf 33537319477275) (lf 999887084515459104) (lf 33537319477275) (lf 33537319477275)) (lf 139101174472885) (lf 141303956283625) (lf 864777996316704798)) (node (lf 106113677910169) (lf 745551) (lf 70926084087873) (lf 1144050653250650208))) (node (node (node (lf 1409392645) (lf 127552476479496) (lf 1409392645) (lf 1409392645)) (lf 59927477723173) (lf 8657838173) (lf 3318163)) (node (node (lf 86321931657349) (lf 87970862596116) (lf 86321931657349) (lf 86321931657349)) (lf 1515671) (lf 110621361574202983892762670) (lf 954846690329395224)) (node (node (lf 51131384569869) (lf 1071946878650384420) (lf 51131384569869) (lf 51131384569869)) (lf 12953575599) (lf 70926889492573) (lf 1134999473396514856)) (node (lf 88255274414894044227608610) (lf 6241820755) (lf 3244301) (lf 12013649934))) (node (node (node (lf 10134610055) (lf 1071941381091704844) (lf 10134610055) (lf 10134610055)) (lf 131404458762415) (lf 134155788370084) (lf 3375473)) (node (node (lf 10671546503) (lf 140747421515796) (lf 10671546503) (lf 10671546503)) (lf 12953526441) (lf 111830139851395718072385586) (lf 7084261378811794538524)) (node (node (lf 88521357615247) (lf 130854501072956) (lf 88521357615247) (lf 88521357615247)) (lf 70922862469153) (lf 115457138711704186634616894) (lf 95665028595758)) (node (lf 11745419427) (lf 5839167513) (lf 3195163) (lf 12013928496))) (node (node (node (lf 1206988890263601156) (lf 1071960072789655564) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 11215908654132681343016) (lf 7584161893) (lf 3539327)) (node (node (lf 828750302635278484) (lf 130852219371546) (lf 828750302635278484) (lf 828750302635278484)) (lf 1548349) (lf 16712114405) (lf 864776896805077020)) (node (node (lf 18144022470681) (lf 14899052638) (lf 18144022470681) (lf 18144022470681)) (lf 9445602263833815416992) (lf 70927023841345) (lf 1135012667536048192)) (node (lf 128104447402149) (lf 6241869907) (lf 3375413) (lf 15570722920)))) (node (node (node (node (lf 548883) (lf 8781316786604770230280) (lf 548883) (lf 548883)) (lf 11678351522) (lf 105785658228184424664121374) (lf 3162443)) (node (node (lf 1812111379) (lf 9530212366) (lf 1812111379) (lf 1812111379)) (lf 93091568025198314593337380) (lf 68727060930661) (lf 7822194189957278826520)) (node (node (lf 33537051025421) (lf 96768029491236) (lf 33537051025421) (lf 33537051025421)) (lf 103915996946589) (lf 9445854497302812360888) (lf 864783493874843688)) (node (lf 12953329817) (lf 12175328519692063621130) (lf 141304358969537) (lf 1144050653250650224))) (node (node (node (lf 11074183301) (lf 9529573388) (lf 11074183301) (lf 11074183301)) (lf 12685025453) (lf 6913040483) (lf 3408231)) (node (node (lf 7822122132367603810436) (lf 90169885884436) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1564839) (lf 139654017630382) (lf 963853889584152600)) (node (node (lf 103914654638229) (lf 108863462883376) (lf 103914654638229) (lf 103914654638229)) (lf 12819325087) (lf 68726792364093) (lf 9372080988917983051816)) (node (lf 6641602578041397330052) (lf 14295908500) (lf 3162383) (lf 1071955127537877012))) (node (node (node (lf 13356032135) (lf 1071944679626637324) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 131407277777123) (lf 3424627)) (node (node (lf 1253401) (lf 6936696432321592819738) (lf 1253401) (lf 1253401)) (lf 16711622825) (lf 2007251) (lf 7822176177757792567324)) (node (node (lf 87421577519247) (lf 13288308806) (lf 87421577519247) (lf 87421577519247)) (lf 141300197744817) (lf 141304358756543) (lf 954865382027067450)) (node (lf 15503515783) (lf 794709) (lf 3211553) (lf 12617441340))) (node (node (node (lf 9961448981879698046982) (lf 15570108428) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 97318524526761) (lf 7584161833) (lf 5829873772398985314328)) (node (node (lf 85232590831888008332066826) (lf 96767761055776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 68723839311925) (lf 16980549845) (lf 9371810766343270563868)) (node (node (lf 53328528793625) (lf 130857453863016) (lf 53328528793625) (lf 53328528793625)) (lf 1630279) (lf 70927023743073) (lf 9372081002112122585152)) (node (lf 128104984289445) (lf 6376087579) (lf 3408183) (lf 15973376110)))) (node (node (node (node (lf 1335429) (lf 90169080578056) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 17047478430) (lf 3227993)) (node (node (lf 14161191059) (lf 130851414065166) (lf 14161191059) (lf 14161191059)) (lf 101716973625493) (lf 13429788191944845590572) (lf 7822203197156533583896)) (node (node (lf 33537319477269) (lf 8781496945983028166692) (lf 33537319477269) (lf 33537319477269)) (lf 9298023808193998979228) (lf 8523849851) (lf 954855486422417448)) (node (lf 11208532131) (lf 7449862223) (lf 141304157634752) (lf 9127780360))) (node (node (node (lf 2617319431) (lf 9932275724) (lf 2617319431) (lf 2617319431)) (lf 61026184060967) (lf 1876069) (lf 3309933)) (node (node (lf 7822230220957885309060) (lf 846758099980615700) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 9076653869361316282518) (lf 62129856946225) (lf 1134990677303361560)) (node (node (lf 1302559) (lf 11812044848) (lf 1302559) (lf 1302559)) (lf 17114325151) (lf 141304224719037) (lf 954857685445673004)) (node (lf 8412526040113556504708) (lf 122609976631495) (lf 3326223) (lf 10335739930))) (node (node (node (lf 10268778631) (lf 90167201529868) (lf 10268778631) (lf 10268778631)) (lf 62125695688749) (lf 128108608413863) (lf 3187075)) (node (node (lf 1677893641) (lf 96767358402586) (lf 1677893641) (lf 1677893641)) (lf 11585104751533025091634) (lf 2056419) (lf 7822194192156302082076)) (node (node (lf 122608365592731) (lf 130855172161606) (lf 122608365592731) (lf 122608365592731)) (lf 141300197728417) (lf 9445881521099734106302) (lf 963875879816708160)) (node (lf 26940786663433) (lf 696345) (lf 3195173) (lf 16577511494))) (node (node (node (lf 11745222791) (lf 108858899480588) (lf 11745222791) (lf 11745222791)) (lf 12953460909) (lf 136904835915945) (lf 702645111196188696)) (node (node (lf 837756402579759250) (lf 8781496943784004911136) (lf 837756402579759250) (lf 837756402579759250)) (lf 95509714830349899919622172) (lf 1040503) (lf 1026906483659112476)) (node (node (lf 53330676293661) (lf 140753461313646) (lf 53330676293661) (lf 53330676293661)) (lf 14362927238) (lf 70926889590881) (lf 1117009263874277460)) (node (lf 128105521225897) (lf 68725987057693) (lf 3522871) (lf 17180917879))))) (node (node (node (node (node (lf 155653) (lf 135805658841196) (lf 155653) (lf 155653)) (lf 8560118009301034123400) (lf 12839492372788973043740) (lf 3522875)) (node (node (lf 1450127) (lf 130849266565132) (lf 1450127) (lf 1450127)) (lf 417811) (lf 136355080093864) (lf 7084261376612771282968)) (node (node (lf 1286173) (lf 10738303008) (lf 1286173) (lf 1286173)) (lf 103916399599773) (lf 2023639) (lf 1116978477548830748)) (node (lf 10625756967207516225560) (lf 7047012361) (lf 70926621089889) (lf 138546787516512))) (node (node (node (lf 872488965) (lf 108860778528776) (lf 872488965) (lf 872488965)) (lf 59927477755949) (lf 53332690051105) (lf 3293533)) (node (node (lf 83418980840616371656237074) (lf 8781343814799604269076) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 1515699) (lf 110620845065368920025317422) (lf 864774698855563288)) (node (node (lf 33537050976269) (lf 11006738468) (lf 33537050976269) (lf 33537050976269)) (lf 8523341883) (lf 17114816699) (lf 1026913081534218280)) (node (lf 1351717) (lf 14430134419) (lf 3227913) (lf 974860))) (node (node (node (lf 10134560903) (lf 10334978060) (lf 10134560903) (lf 10134560903)) (lf 12819243183) (lf 134705812644005) (lf 3285391)) (node (node (lf 14429659287) (lf 127553281785876) (lf 14429659287) (lf 14429659287)) (lf 4362543129) (lf 70926084186161) (lf 9298275989428408090648)) (node (node (lf 52229017165839) (lf 122058407919676) (lf 52229017165839) (lf 52229017165839)) (lf 70922862567473) (lf 140754468896956) (lf 1135001672419639340)) (node (lf 11745435815) (lf 1108007568553853078) (lf 3277077) (lf 11006271524))) (node (node (node (lf 122891) (lf 891816085010481164) (lf 122891) (lf 122891)) (lf 62125695672361) (lf 9076870067985174806694) (lf 3359103)) (node (node (lf 101715631349909) (lf 122056126218266) (lf 101715631349909) (lf 101715631349909)) (lf 12819325083) (lf 8389566517) (lf 783712104586002460)) (node (node (lf 8191210140627843104910) (lf 15972810844) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 9445602264933595545760) (lf 70927023841401) (lf 1144019866924875840)) (node (lf 89464347826477860678582308) (lf 991257) (lf 3211569) (lf 14898937907)))) (node (node (node (node (lf 286727) (lf 81372987424776) (lf 286727) (lf 286727)) (lf 12550774947) (lf 105785658228184424664186958) (lf 3408193)) (node (node (lf 96767761825928) (lf 96766553096206) (lf 96767761825928) (lf 96767761825928)) (lf 1466515) (lf 8255283307) (lf 7822176175558769311768)) (node (node (lf 51129505521691) (lf 87968178733088) (lf 51129505521691) (lf 51129505521691)) (lf 106115557073053) (lf 136905641238713) (lf 86868935573534)) (node (lf 12953329823) (lf 876623) (lf 116061638510497148659695712) (lf 1144052852273938528))) (node (node (node (lf 2483134469) (lf 9127690248) (lf 2483134469) (lf 2483134469)) (lf 59926403915789) (lf 6510321697) (lf 3342687)) (node (node (lf 99516339658901) (lf 720657310414012436) (lf 99516339658901) (lf 99516339658901)) (lf 2023609) (lf 17047609574) (lf 954846691403137048)) (node (node (lf 88521223397525) (lf 1071946878650515492) (lf 88521223397525) (lf 88521223397525)) (lf 12953575583) (lf 70926889492541) (lf 1144006672785473576)) (node (lf 88255274378863047984037892) (lf 7852499029) (lf 3260685) (lf 9530433550))) (node (node (node (lf 11208351879) (lf 846764694902669324) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 134155989721252) (lf 3408241)) (node (node (lf 14429708439) (lf 1071938082557362196) (lf 14429708439) (lf 14429708439)) (lf 12953526425) (lf 2023669) (lf 711654509474201628)) (node (node (lf 122606352326811) (lf 140750105870396) (lf 122606352326811) (lf 122606352326811)) (lf 96718788228421268288241712) (lf 141304358985967) (lf 864790090944610356)) (node (lf 15503515811) (lf 794711) (lf 3277083) (lf 11812134960))) (node (node (node (lf 1206988891270258698) (lf 13288128524) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 11216124826914795126824) (lf 8121032805) (lf 3309953)) (node (node (lf 828750302635278472) (lf 140747824168986) (lf 828750302635278472) (lf 828750302635278472)) (lf 35738222026805) (lf 16712114389) (lf 864776897878818844)) (node (node (lf 35736342749213) (lf 130856782774366) (lf 35736342749213) (lf 35736342749213)) (lf 581699) (lf 70927023808625) (lf 1144019866925006912)) (node (lf 128104984289447) (lf 8255152219) (lf 3391797) (lf 15570231400)))) (node (node (node (node (lf 77978150488493595035746308) (lf 84671522357256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12483674284) (lf 140202699579551) (lf 3195211)) (node (node (lf 82814444134824463330082835) (lf 122055320911886) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 93091568025198314593337364) (lf 68726792429613) (lf 774702705234247704)) (node (node (lf 51129237069837) (lf 792723701618835492) (lf 51129237069837) (lf 51129237069837)) (lf 139100905971885) (lf 1153058410315284664) (lf 864783494948585512)) (node (lf 864779649745649816) (lf 6375989319) (lf 141304291885304) (lf 1144052852273938544))) (node (node (node (lf 1105927) (lf 693635708220506124) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 15504023779) (lf 3457383)) (node (node (lf 7822230220957885309074) (lf 738671708923527188) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1564823) (lf 139654017630382) (lf 1026904284635856920)) (node (node (lf 87971467575444) (lf 11811913776) (lf 87971467575444) (lf 87971467575444)) (lf 17114325179) (lf 114852675792889672658419772) (lf 810742497369554988)) (node (lf 8412526040113757855906) (lf 16376307860) (lf 3211535) (lf 1112519959777230868))) (node (node (node (lf 1122313) (lf 792723697592205324) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 128108608643271) (lf 3539315)) (node (node (lf 18143619768329) (lf 87971265249306) (lf 18143619768329) (lf 18143619768329)) (lf 16711622809) (lf 2007219) (lf 756690505747988508)) (node (node (lf 122606218076311) (lf 122059079008326) (lf 122606218076311) (lf 122606218076311)) (lf 141300197744801) (lf 140204578824415) (lf 954868680561950784)) (node (lf 8486285992611741450374) (lf 8120967253) (lf 3277089) (lf 13288128563))) (node (node (node (lf 9961593097067773902854) (lf 884748) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 106114751783081) (lf 8121032745) (lf 6346382606463792283672)) (node (node (lf 85232590957989897477251082) (lf 103364830920736) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 68723839311917) (lf 16980549813) (lf 954848889352650780)) (node (node (lf 53330676293663) (lf 140753058660456) (lf 53330676293663) (lf 53330676293663)) (lf 98531217821735768159698950) (lf 70927023743041) (lf 963886874932985940)) (node (lf 101716168319113) (lf 68725718605909) (lf 3424567) (lf 16577839214)))) (node (node (node (node (lf 1204359) (lf 8781388844198808289288) (lf 1204359) (lf 1204359)) (lf 33538393350181) (lf 139652943757470) (lf 3178845)) (node (node (lf 10403111059) (lf 140747018862606) (lf 10403111059) (lf 10403111059)) (lf 134702591025317) (lf 13429788193594314358828) (lf 7822257240352062128152)) (node (node (lf 51129505521685) (lf 108862657576996) (lf 51129505521685) (lf 51129505521685)) (lf 4362592315) (lf 8389615675) (lf 92366493712424)) (node (lf 1351843) (lf 6375989263) (lf 3162371) (lf 16577003528))) (node (node (node (lf 1543626759) (lf 81370034634764) (lf 1543626759) (lf 1543626759)) (lf 61026184060943) (lf 59930162520101) (lf 3342701)) (node (node (lf 2080579607) (lf 8781496937186935144468) (lf 2080579607) (lf 2080579607)) (lf 1515577) (lf 62129856913457) (lf 1143997876692320280)) (node (node (lf 18144022454287) (lf 130853695766576) (lf 18144022454287) (lf 18144022454287)) (lf 1581121) (lf 140754468946164) (lf 9150539918246993887276)) (node (lf 8412526040113757855876) (lf 118211661586583) (lf 3522835) (lf 10737836064))) (node (node (node (lf 11342520455) (lf 846773490995822604) (lf 11342520455) (lf 11342520455)) (lf 35737416622121) (lf 131407143526599) (lf 3219847)) (node (node (lf 2214797321) (lf 103364428267546) (lf 2214797321) (lf 2214797321)) (lf 94905178124558541550665754) (lf 2056403) (lf 774704904257503260)) (node (node (lf 122608365592719) (lf 140750776959046) (lf 122608365592719) (lf 122608365592719)) (lf 141300197695665) (lf 9445881521099733975230) (lf 9150548936441364922432)) (node (lf 26940786647049) (lf 8120868889) (lf 3227941) (lf 753715))) (node (node (node (lf 11745353871) (lf 122052099670028) (lf 11745353871) (lf 11745353871)) (lf 864788446912544936) (lf 136904835899561) (lf 8412417942723020161048)) (node (node (lf 86871888846994) (lf 108862389141536) (lf 86871888846994) (lf 86871888846994)) (lf 95509714816837451367415836) (lf 974951) (lf 85769423945756)) (node (node (lf 53330676293657) (lf 1071965570348056646) (lf 53330676293657) (lf 53330676293657)) (lf 15436669062) (lf 70926889590849) (lf 1144030862041153620)) (node (lf 128105521160329) (lf 68725718556701) (lf 3359035) (lf 135802974339142))))) (node (node (node (node (node (lf 286725) (lf 666607512983797768) (lf 286725) (lf 286725)) (lf 8560118009301034107016) (lf 12839492374438441811996) (lf 3309885)) (node (node (lf 1319049) (lf 81373390077966) (lf 1319049) (lf 1319049)) (lf 1482931) (lf 136355080077480) (lf 7822131139562495524888)) (node (node (lf 18143888236565) (lf 130852622024736) (lf 18143888236565) (lf 18143888236565)) (lf 139100906021037) (lf 2039929) (lf 1134992876326748188)) (node (lf 10625756967207516209176) (lf 860169) (lf 70926621089857) (lf 139646433362016))) (node (node (node (lf 1409359877) (lf 9127559176) (lf 1409359877) (lf 1409359877)) (lf 59926672416781) (lf 8657838175) (lf 3342685)) (node (node (lf 83418980840616371656237060) (lf 6493974571253223391252) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 1564857) (lf 110621361578709332567638062) (lf 9298023787849274884120)) (node (node (lf 51129237020685) (lf 130852890460196) (lf 51129237020685) (lf 51129237020685)) (lf 8523341855) (lf 2072701) (lf 9150611973642008690728)) (node (lf 55528894308389) (lf 117661972979858) (lf 3178765) (lf 2023436))) (node (node (node (lf 11208302727) (lf 84668569567244) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 134155989721314) (lf 3309935)) (node (node (lf 10671546515) (lf 9932996628) (lf 10671546515) (lf 10671546515)) (lf 12953526453) (lf 70926084153393) (lf 9372062965723380514840)) (node (node (lf 52228882915343) (lf 127555966140476) (lf 52228882915343) (lf 52228882915343)) (lf 70922862567457) (lf 2089087) (lf 7822284274044454305838)) (node (lf 11342766215) (lf 6510272597) (lf 3326229) (lf 11006828580))) (node (node (node (lf 221195) (lf 103360267517964) (lf 221195) (lf 221195)) (lf 62126769446957) (lf 1908841) (lf 3383707)) (node (node (lf 101715094446217) (lf 127553684439066) (lf 101715094446217) (lf 101715094446217)) (lf 16845856923) (lf 7852564533) (lf 7822284264148849655836)) (node (node (lf 8191210140627843072142) (lf 17180917852) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9445602264933595480224) (lf 70927023841393) (lf 1026926275673751616)) (node (lf 97318121824421) (lf 12691900407449786155032) (lf 3309873) (lf 14899142750)))) (node (node (node (node (lf 548871) (lf 666607517815701512) (lf 548871) (lf 548871)) (lf 12550791331) (lf 105784551419033653416149022) (lf 3547567)) (node (node (lf 1204243) (lf 103363622961166) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 8255299691) (lf 756688306724732952)) (node (node (lf 15944730714125) (lf 1071944679627128864) (lf 15944730714125) (lf 15944730714125)) (lf 139101174472877) (lf 141303956185273) (lf 774711501327269928)) (node (lf 10805813401) (lf 745539) (lf 141304359002361) (lf 1117018059967430756))) (node (node (node (lf 10000343173) (lf 130851011411976) (lf 10000343173) (lf 10000343173)) (lf 59927477723149) (lf 70925010313249) (lf 3514795)) (node (node (lf 117108525670533) (lf 720657311487754260) (lf 117108525670533) (lf 117108525670533)) (lf 1564851) (lf 16040902830) (lf 9298113859841822457880)) (node (node (lf 103914654638235) (lf 103365904662576) (lf 103914654638235) (lf 103914654638235)) (lf 17114341567) (lf 70926889361469) (lf 9298275998224501112872)) (node (lf 88255274414894044026257412) (lf 6241820693) (lf 3293453) (lf 16577052686))) (node (node (node (lf 13355835527) (lf 10737680396) (lf 13355835527) (lf 13355835527)) (lf 16040452263) (lf 1892455) (lf 3482023)) (node (node (lf 14429642887) (lf 1071938082557493268) (lf 14429642887) (lf 14429642887)) (lf 16711688377) (lf 2056437) (lf 6420223628153316507676)) (node (node (lf 122606352326807) (lf 103361341521980) (lf 122606352326807) (lf 122606352326807)) (lf 96718788228421268288241696) (lf 141304358887647) (lf 98963563479092)) (node (lf 11745419399) (lf 991319) (lf 3490079) (lf 16577331248))) (node (node (node (lf 9887652997285959254020) (lf 753676) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 11216124835161333678124) (lf 7047258153) (lf 83569326710808)) (node (node (lf 828750302635262088) (lf 8781650062872800903194) (lf 828750302635262088) (lf 828750302635262088)) (lf 68723839311931) (lf 16712114357) (lf 9150449837458353291292)) (node (node (lf 53328528793629) (lf 140752387571806) (lf 53328528793629) (lf 53328528793629)) (lf 680003) (lf 70927023808609) (lf 9298276011418640646208)) (node (lf 128104447402121) (lf 6241869851) (lf 3522869) (lf 1466476)))) (node (node (node (node (lf 1106053) (lf 87970057289736) (lf 1106053) (lf 1106053)) (lf 12483657890) (lf 17047478486) (lf 3342667)) (node (node (lf 10134659219) (lf 127552879132686) (lf 10134659219) (lf 10134659219)) (lf 103916265447589) (lf 13429734148749317144620) (lf 774702706307989528)) (node (node (lf 51131384569883) (lf 103365099356196) (lf 51131384569883) (lf 51131384569883)) (lf 139100905906333) (lf 1121531563521933496) (lf 9298023796645367906344)) (node (lf 1335331) (lf 7449731143) (lf 141304291885248) (lf 9127223304))) (node (node (node (lf 1006706695) (lf 720657306387382284) (lf 1006706695) (lf 1006706695)) (lf 103365905588388) (lf 15504007331) (lf 3178861)) (node (node (lf 7822230218758660702340) (lf 96766955749396) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 2023615) (lf 62129856946281) (lf 83570400690200)) (node (node (lf 103364831715482) (lf 122057602613296) (lf 103364831715482) (lf 103364831715482)) (lf 12819226783) (lf 114852675792889672658288700) (lf 864785692898099244)) (node (lf 8412490009117514285188) (lf 1761367) (lf 3260687) (lf 10335182874))) (node (node (node (lf 2751668233) (lf 846766893925957644) (lf 2751668233) (lf 2751668233)) (lf 8781505959783715618958) (lf 131407277777095) (lf 3252619)) (node (node (lf 1677910025) (lf 720660608948895770) (lf 1677910025) (lf 1677910025)) (lf 9150449853405299277976) (lf 2056439) (lf 8412471988117571960860)) (node (node (lf 105014032031887) (lf 127556637229126) (lf 105014032031887) (lf 105014032031887)) (lf 141300197728441) (lf 140203773386943) (lf 954868681635692608)) (node (lf 1384489) (lf 6510256153) (lf 3293473) (lf 13289021510))) (node (node (node (lf 9961593105863866925062) (lf 15972810764) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 11879702697) (lf 136904835916005) (lf 7084252369413516525592)) (node (node (lf 85232590957988797898440714) (lf 846764697050382368) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 68723570810925) (lf 16443547861) (lf 954848890426392604)) (node (node (lf 35736342732825) (lf 15972810860) (lf 35736342732825) (lf 35736342732825)) (lf 127008023044231) (lf 70927023611969) (lf 9150548947436481200212)) (node (lf 128105521160357) (lf 68725987057749) (lf 3473719) (lf 17180917811)))) (node (node (node (node (lf 1335431) (lf 96766150443016) (lf 1335431) (lf 1335431)) (lf 26941055082509) (lf 139652943757470) (lf 3195229)) (node (node (lf 14161240211) (lf 5903651739295679725588) (lf 14161240211) (lf 14161240211)) (lf 103915996881045) (lf 1957999) (lf 837753100017549336)) (node (node (lf 33537319477261) (lf 11006607396) (lf 33537319477261) (lf 33537319477261)) (lf 4362592287) (lf 8523833403) (lf 1116985074618466344)) (node (lf 15235063971) (lf 7449731087) (lf 3416479) (lf 1044933528968298504))) (node (node (node (lf 2617368583) (lf 1071938082556772364) (lf 2617368583) (lf 2617368583)) (lf 61026049777679) (lf 59930430971941) (lf 3162479)) (node (node (lf 10268893331) (lf 108861583835156) (lf 10268893331) (lf 10268893331)) (lf 4362543157) (lf 70926084202545) (lf 1116976278525575192)) (node (node (lf 52229017165851) (lf 140749300564016) (lf 52229017165851) (lf 52229017165851)) (lf 35738356162593) (lf 1153060609606975676) (lf 1026915279752134700)) (node (lf 3154452519) (lf 122609976533143) (lf 3178773) (lf 12013797408))) (node (node (node (lf 11342651529) (lf 11811553292) (lf 11342651529) (lf 11342651529)) (lf 62125695688745) (lf 131407143297191) (lf 3375485)) (node (node (lf 3825410057) (lf 846761398515499034) (lf 3825410057) (lf 3825410057)) (lf 12819341499) (lf 1859795) (lf 7084333436405832597532)) (node (node (lf 7010483411371519295630) (lf 14898937948) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 141300197695649) (lf 9445881518900173848766) (lf 105560633245760)) (node (lf 57727649128485) (lf 991329) (lf 3309861) (lf 1466460))) (node (node (node (lf 95668115988614) (lf 130849266434060) (lf 95668115988614) (lf 95668115988614)) (lf 434227) (lf 136355080093924) (lf 702645112269930520)) (node (node (lf 102265185861787) (lf 10738171936) (lf 102265185861787) (lf 102265185861787)) (lf 106115557187741) (lf 2040055) (lf 1116978477548699676)) (node (node (lf 10625612834976808796184) (lf 1044943972449714246) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 126458200121478) (lf 70926889525345) (lf 117655261151318)) (node (lf 6789194545579406164104) (lf 12839492374438441861204) (lf 3391803) (lf 130853897093212))))) (node (node (node (node (node (lf 548869) (lf 9126903816) (lf 548869) (lf 548869)) (lf 11745468579) (lf 1826911) (lf 3350935)) (node (node (lf 1450121) (lf 84671925010446) (lf 1450121) (lf 1450121)) (lf 1532083) (lf 7449976939) (lf 711652310450946072)) (node (node (lf 18143888236557) (lf 140748226822176) (lf 18143888236557) (lf 18143888236557)) (lf 139100906021021) (lf 8658034793) (lf 9372062967922403770396)) (node (lf 10805829785) (lf 647235) (lf 70926620958785) (lf 1135043453861691488))) (node (node (node (lf 2483101701) (lf 122054918258696) (lf 2483101701) (lf 2483101701)) (lf 33538124849165) (lf 6510338081) (lf 3162463)) (node (node (lf 86321931657363) (lf 6936696429023057936404) (lf 86321931657363) (lf 86321931657363)) (lf 1515687) (lf 110621361578709332299202606) (lf 9371810764144247308312)) (node (node (lf 51131384569877) (lf 140748495257636) (lf 51131384569877) (lf 51131384569877)) (lf 12953575611) (lf 68727732019293) (lf 1116985074618597416)) (node (lf 88253503491431971867082756) (lf 1744981) (lf 3195149) (lf 9529876494))) (node (node (node (lf 13355786375) (lf 1044919782924828684) (lf 13355786375) (lf 13355786375)) (lf 131403519221927) (lf 127558718603428) (lf 3342703)) (node (node (lf 14429642899) (lf 130851816718356) (lf 14429642899) (lf 14429642899)) (lf 16711622837) (lf 13577380161132323209264) (lf 9372080980121890029592)) (node (node (lf 86441664369572614550798358) (lf 12617351228) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35737953509409) (lf 115457138711704186634747966) (lf 954858784957300782)) (node (lf 15503532199) (lf 712789) (lf 3162395) (lf 11811577904))) (node (node (node (lf 1206980094170578948) (lf 103361341259788) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 62126769446953) (lf 57731273498665) (lf 3441023)) (node (node (lf 720660063086346376) (lf 10335649818) (lf 720660063086346376) (lf 720660063086346376)) (lf 9224227824150620029082) (lf 16980582645) (lf 7896071240443822080028)) (node (node (lf 1318945) (lf 127558247841886) (lf 1318945) (lf 1318945)) (lf 9445602264933327044768) (lf 70927023841377) (lf 1116998268758130752)) (node (lf 92919941079177) (lf 6376104027) (lf 3326257) (lf 15570108467)))) (node (node (node (node (lf 286739) (lf 666607518889443336) (lf 286739) (lf 286739)) (lf 102266259734690) (lf 105785658228184424664186910) (lf 3162439)) (node (node (lf 1543675923) (lf 108861181181966) (lf 1543675923) (lf 1543675923)) (lf 33538661720085) (lf 68727060930667) (lf 7084324427007554584600)) (node (node (lf 51129237069845) (lf 6936768495413189017636) (lf 51129237069845) (lf 51129237069845)) (lf 139101174472861) (lf 1153058410315284712) (lf 7822284270745919422504)) (node (lf 12953329821) (lf 876635) (lf 141304359002305) (lf 1135043453861691504))) (node (node (node (lf 11074084997) (lf 140746616209416) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 8657838113) (lf 3391845)) (node (node (lf 6641530511650192507012) (lf 8781370836397368541204) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1466519) (lf 17047609518) (lf 9371900836136794882072)) (node (node (lf 103914386186389) (lf 846773494217146416) (lf 103914386186389) (lf 103914386186389)) (lf 12819325103) (lf 68727329366109) (lf 9372062974519473537064)) (node (lf 88255274414894044227608580) (lf 16376307922) (lf 3326221) (lf 16577101844))) (node (node (node (lf 13355901063) (lf 87967104499724) (lf 13355901063) (lf 13355901063)) (lf 12819226767) (lf 108203214755541699262988326) (lf 3391859)) (node (node (lf 7895918115861830975622) (lf 9445804903823055896596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416524441) (lf 2007267) (lf 7084306414808068325404)) (node (node (lf 122608365609119) (lf 1071960072789917756) (lf 122608365609119) (lf 122608365609119)) (lf 141300197744829) (lf 141304358887615) (lf 1135006070466150452)) (node (lf 15503581351) (lf 712729) (lf 3178785) (lf 12616958003))) (node (node (node (lf 1171471) (lf 14898937868) (lf 1171471) (lf 1171471)) (lf 11216124835161333661736) (lf 8121098345) (lf 7516979267)) (node (node (lf 1269787) (lf 90170691190816) (lf 1269787) (lf 1269787)) (lf 35738221977645) (lf 16980549861) (lf 9298023790048298139676)) (node (node (lf 35736342749209) (lf 15570141288) (lf 35736342749209) (lf 35736342749209)) (lf 811075) (lf 70927023808577) (lf 9372062987713613070400)) (node (lf 101716705222821) (lf 8255168603) (lf 3359031) (lf 2023532)))) (node (node (node (node (lf 1204357) (lf 720650714417987592) (lf 1204357) (lf 1204357)) (lf 12483674274) (lf 14967029918) (lf 3457359)) (node (node (lf 10403094675) (lf 9530343438) (lf 10403094675) (lf 10403094675)) (lf 103916265447573) (lf 13429788193594314407980) (lf 9150359763266782461976)) (node (node (lf 18143888187405) (lf 846766897147379748) (lf 18143888187405) (lf 18143888187405)) (lf 9298023808194401697948) (lf 1153058410315186360) (lf 9371810772940340330536)) (node (lf 2617548835) (lf 5302181903) (lf 141304291852480) (lf 12013600776))) (node (node (node (lf 1543577607) (lf 846758097832804364) (lf 1543577607) (lf 1543577607)) (lf 1433647) (lf 126459139874978) (lf 3195245)) (node (node (lf 7822230220957683957892) (lf 103364025614356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1368215) (lf 70926084202605) (lf 1116976278525444120)) (node (node (lf 103364831715476) (lf 127555160834096) (lf 103364831715476) (lf 103364831715476)) (lf 17114325167) (lf 141304224768189) (lf 9298023798844391161900)) (node (lf 8412526037914533249156) (lf 6376054855) (lf 3293455) (lf 12013748250))) (node (node (node (lf 9740061028098481635332) (lf 11006148620) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1450033) (lf 131407277777063) (lf 3449251)) (node (node (lf 2214797333) (lf 90170288537626) (lf 2214797333) (lf 2214797333)) (lf 1531963) (lf 2023635) (lf 756690506821730332)) (node (node (lf 122606218076303) (lf 13288439878) (lf 122606218076303) (lf 122606218076303)) (lf 141300197728433) (lf 9445881521099734106334) (lf 9150539929242110165056)) (node (lf 22542605918217) (lf 991317) (lf 3326241) (lf 13288529990))) (node (node (node (lf 9961593105864873598986) (lf 17180917772) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 12953460911) (lf 128108608659625) (lf 7822122132363240767512)) (node (node (lf 102815008792731) (lf 846764698124124192) (lf 102815008792731) (lf 102815008792731)) (lf 95507501207548606221221916) (lf 16443416757) (lf 963856088607408156)) (node (node (lf 53328528777241) (lf 17180917868) (lf 53328528777241) (lf 53328528777241)) (lf 15436792007) (lf 70926889590897) (lf 116555749523540)) (node (lf 128104447385737) (lf 53332555767837) (lf 3506487) (lf 17181335680)))) (node (node (node (node (lf 1335443) (lf 103363220307976) (lf 1335443) (lf 1335443)) (lf 59926672416805) (lf 6510338141) (lf 3244381)) (node (node (lf 1220629) (lf 84672327663636) (lf 1220629) (lf 1220629)) (lf 9002839869819446395028) (lf 62129856897071) (lf 7822284261949826400280)) (node (node (lf 51129505521677) (lf 122056797306916) (lf 51129505521677) (lf 51129505521677)) (lf 8523358271) (lf 17114833147) (lf 1134999473396383784)) (node (lf 1368227) (lf 12322920488879339913230) (lf 3547567) (lf 417804))) (node (node (node (lf 4764852231) (lf 720660604922314764) (lf 4764852231) (lf 4764852231)) (lf 61027123585039) (lf 13134604255219359170596) (lf 3211631)) (node (node (lf 10671562903) (lf 9932865556) (lf 10671562903) (lf 10671562903)) (lf 3825639465) (lf 70926084186217) (lf 1134990677303492632)) (node (node (lf 18144022421519) (lf 108864268189756) (lf 18144022421519) (lf 18144022421519)) (lf 35738222010401) (lf 140754468946108) (lf 94565516967980)) (node (lf 6912548903) (lf 1108007568553951382) (lf 3195157) (lf 10738393120))) (node (node (node (lf 756688309476966532) (lf 96764271394828) (lf 756688309476966532) (lf 756688309476966532)) (lf 62126769446959) (lf 9076870068535266394278) (lf 3416479)) (node (node (lf 88520954929301) (lf 108861986488346) (lf 88520954929301) (lf 88520954929301)) (lf 12685107355) (lf 1728691) (lf 7822203199355556839452)) (node (node (lf 8191075032088930599054) (lf 15570108508) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 7121298999747529801888) (lf 9408965512754617893054) (lf 1116998268757999680)) (node (lf 31338833158153) (lf 794649) (lf 3375401) (lf 974940))) (node (node (node (lf 1171593) (lf 140746079043596) (lf 1171593) (lf 1171593)) (lf 483379) (lf 1117020816129425576) (lf 9297861658262689251352)) (node (node (lf 102265051635858) (lf 122056528871456) (lf 102265051635858) (lf 102265051635858)) (lf 139101174472891) (lf 2089207) (lf 1144000075715575836)) (node (node (lf 10625756950164884652056) (lf 1071978764487606364) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 860231) (lf 70926889525313) (lf 125351842578528)) (node (lf 8560118009301034123428) (lf 12839366271999406669852) (lf 3440955) (lf 135805658841180))))))
set_option maxRecDepth 524288 in
private def p16658 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x114622a8480833b06742284a3f82560d6a305c4db078117f61a685fd0c15272e259841b089a0ed41b946698c0619a24e4c125005201b24e2c38f0801263e22683728d2f262c1f6869701e1260e1f3839081eb262c1f680f50d2f00442f9466b806a01ca32fc22513d1038e06f80e3057111462208451086d196e01a80748cb3013403e465784761992314c1450c52195600480728ca7121c11d84a48ca301344c8464f806a16942d880748c9b011c51f463d80ca2712317c02d139518a603289c88c1b043434b444f89f6113a2a4c4f90a91151e27c854686e70dac1b940f580ca03d2079c06501e503c603280f080ef018c03b429184fa0a42038c06300e101ce03180728c0f0c6c4c1406780c2019a035c06100d501b6030806c8127183404946038c1a180a2fac6570be916ee32b85ba8b8b181c2e245b98c0e16e21c8c65b0721176632d85d8873f19341cf46278cbe193a30cc65f0c5d17f632f85fc8c2f18a433546058c521812309c6550c3117ce32c85f28027196400946118cb218f22fbc6590c4d132632984c88beb1944264439f8c2e0e7a1c8c613072117ce3088390854317dc15045f18bea0a822ddc5f30541166e2f882a0812716ec04940138b36004a332c39700c6263a29fc3a30cc911ee27f853e88eb0b4423d446188ea1182209c4ff0825155e27f85568abf13fc2af455989fe156228ac4fd0a29144627e85108a1f13f4287455d89fe1572289c4fd0a25118e280846283f314040fc445f8a02117a1dfc503077d0f0e28183c2948308bc22541b5845e06d251fc02f13bd19163148644947b148410a4a3b8086011415c4a39890e129251bc389146b14c42004a3381b610ac0c24999854213244cc85f0837707d415c41b3837600640d94a3189de1502517c151057128b60fd82b894570b4c2cb45f9854218342fc49f98b2a27e42cb45c98cb617224dcc2b90096092c03e461d9372187246ec485090610cc231484191a2212c420810b10c923464688107023e2372468c8f5022623422d3c65b0b4d28a64a085291295289e1a4894a930b0a1c4c24a2587aa100a511c531092d288601181e100d226a4137483f849e0ae2084c83f023a04240908844943f094c03e483f943e04a408a883e943f213c08888d4943b10b420042e7850e0b9a50dc25304210f0628183c094330d041364a178336085250ac50d0b2d179e30385e694270e84270464f8c9e1322500c01b020118b61298a008b9b18b42e64a11820e04f42138a0f81b605fa506c15706b527c62ca89f1095d16fe32d85be86bf0acc1af4a0b8b56174c0c24a0981ae02822e0c6550b81281e0cd81b68b8f171c32c85ce940b094c25745d78c0e175a44fc503113d280e1a081809403085c00e807c86a70d4c15c850d0b3127fe0d0821693fb0aa415583c093f7153425749f989ce15024fbc19b041d27d60cd81b093e70b2c1af4421884210024f8c237067609b2321c223044221e22d7c6070b5d152e2a584ae8ba7190c2e949ef8cb618724f6c253089527ae090840093d3008c03449e78716274a4f2c50309fe10724f1c50309fe10524f0c15b066e01f24efc19b0041277622a84ac93b707cc02f450b8a1613824e2c107136a02444e245cb8c86172a4ecc19b042d14e62a684188a6f14dc29c84e093af011c1bd49ad83ba26b24eac4550955274e4e780688c4714c41168129092e2624035435d8c72188a1a9c35306ba0ae24e8c28b051200824e7c989092d27361aa82b88bcb18a42f249cb83f6039402f49b580c200a408b80668c7318a431c499f859e03aa332c0c7077d17be27f83330bdd156e27f855a8c2b18541c84361865a0d822d1c6550b4518de32d86368cc713f44cf42db936a0a4a13fc27f05b5057615482a502b9182630486650cc50d2e4da834a93930fc40a280f0938f0acc1b349c581e2270e4c585a4913f0e841e045fb8cca17ea2f5c113113d16762ce85eb052511ee27e847b0a2126ce27e89b293830cac1b34995866e12b22f6c1e30bbf0a844ca85de8b3f167c2f6429384fa0a4a0b1c4ff0a3e155a0afc15f0566058a4dfc10f107d26f60bf89bb8b4e26e632d85d0936f136429d46338c9a18ca230c4fd09d21184153851088c310cc23049b58c16197c2f545ef8a46156a2d0c5a10bde0a824d9c4e70a21227608f889c9363147c27046978226041c45545c3850e13fc29184e0853f0a1414f45438a360b6613f82d88a7f147c2ac444b833608421e9c69707a61a42223c6430b8510d62a184cd0a7d0da628081cb086a117a076c447099e112a073c0ed0552039a1b2c369054a0d924d7c7630f0a16143c4451782960d6e04b80fa86a30d6c1a882b8876713f4168851687630ec426883b2840b133426d83ae8403080415382048827032c2098339077e136c2ad49ad8056087403489ab84d626a62d3865b0bc5269e12284ac934b16ac310c6430c41268e0e581c90959177631485dc934308ec03a45db8056176c034c06100d1267e273851280eb018c03a499d85a207f24cdc2cb06cd266632f864e8c1f19643074997897212524cac6650bdd264e00e899188aa0dea4c7c03f00e926362d285b18cb216c24c5c6590b8d262631c86290b59176e0d585a90caa176a4c3c0a7015200824c2c3330a460b9a0fcc1c708bd07ae0fc81eb0571260e15e82eb0695) (q (ReplayFast.packedGroup 6 0x1002455c157140201f21bec5010a0601341be48a7915604a409288a6915723d409188aa91f323e4094890c964f0e841d743a5823e0e92592c3f10be52c8e145828701fd2c8604b812f00620a7405b42e7842a0b9c10840f9803e03e255cc031053a2ae258fc09702012c7628180cb05712b6605f80e88777031c1dd45cb8216172a2e3c10b0b8d03d603280f48d2f019434b49c38226270a24ac22b0929194e25c86528c4701843114aa782162b62060c3850181215611288548a3300b455340938506024a0ccc02f03310c7e18f85189593119c5644ac184662b0254fc0c3153d14fe0a5853889d3140c29f447589d211d258dc32904a92c6625c84a2962f0f9c20644f7827204021ddc0c3077613da4cac245158d11de4ca84aa83f310cc23b81f8962b038c5524b13812e2742567c031159d09f6140827d0056069a588c14b025a03ea587c0090ba216fc0504b0d81860de2585c03514b52c261f38400960f015c00581aa960b0dac1f383930be52c0e1cd8a7895bb050c1cd842307ce2b72527c0fd0202025c09b4669873601ca2a3c3e7149d147610e806c86470c8c28e82d90cd2151a580c09701f12b4e1228a40852713941494841821221022a4c4e30525143e273850e8a3315a428c8548959b042c56944a5873a12924e1c3ed159a270c035451589da1452078cb0101e11456163851496030e240394aff8b46015a1b0c2cd0b220d8257ec0851055053e2a8814f08312b7656e840c945b0f9c5164afb823e01aa57cc3ad11892bde017829503e606c257ac26b058209b2579c947044221ca52ac02b14a92bc615c883f05ba083a577c1db043a09ba4e8c2df01f11ce609789d0806f00dc39c4aed806e015a575c29503ea06c2574ca4304762a0e541826a95cf0d045194ae581ae05fa4edc02f13b51296252807495c70b8c1074ae1807604fc03944f789ee0ebc05844a58b6e19142524adf803a0da41bd4add8c5616e40394adb92de0dfc4ab4ad987da04ec0794ad7870a25ba56ac9ab00d52b4e09d81810ba2173c2e485b100ee01c41c4800901e12b460908a02959f0a740d8444b8466112a0ccc1e7033206c2566c11301e12b2e4d2806a959306fc227c431089d2b1e16f8212958b0fb408580f09587048421183e7146929e61f385f70b62108c52d8143006629e2560c19b05be085255fc22500d12ade1a48ab6957b1004197c32f0c492ac6558806c86632ac403541658662059252ec04f14b92aee0ab81008eaf1d043a9c3d707a21d7a3a0c75307ba1d5a39cc0390b410f6e3a083db0e712ae60cd81b8940f281c11a4ab7885e061253ec04d06f10d8e1658362925f030c1e0491785660a94075427984f20d920dbc031016a007c0db486786f60f02429c86710a5217e113885e81830e044aa40bd818202f40104913849a094415c490f83ba1c8a433c225044d18a64c585b1073618a242dc37f10d521660638020845308a442d4855845a08ac487422790aa24bc113891290ab088410e891690a71974433821b84362162330c03500e10cc619a8331042d1976112821f044621522cfc59f0cc117ee2fd865c845308a4429478d809e0dea057c031015d1c9604a80ae88e70efc066837a88df00c400b80b1050a29f2235c46b08de11c4234872488df11ac393846d0f1911ae237847308d61c8a559c3ad15652ad611284b9092d2ace0928aa1156326941ff4aaf808e0de2538c23b14e12ab6083822500d5273e4e7806c955714c42014aa9875a2922553c0e5154b0a5c0574aa38b5a16dc034800100e52a86014812500cd274604b82df01fd155e2ae8557054a133428941c9804227440e482b8953f0b4c0754a9d802a00740dc4a9b808e264224ac02b087a125254cc5190a8d2a5e47e852912050d362b4831f06992a5628f855a88430f9c2104a93805608ac0344a918002019a547c43d0bb529d653a835a951b008c545c11f00cd2a2608983ed07fd145e0958516892b12544c48068950f00a40344a8582d609b2541c5b10bc1276e07289da9503116415c4a7f8b6229ea53ec095057129ee01f839700e529ae06d8a6a94f310341da837894ef08ec03b49a1873a2682291c529085a1012199c5230666156253ac33101fd298e0a1842314c526661f5899894e70e9452d85b90c4929c609d839d00ee29be25186450b6d29b609d866a94d700d45324a2d876e10324cbc487132d07b60f68a2c949f0e642f9483f849620fa1e4c3c902fd0e8e1d183c0874b108c527409981320ee41d246038c061322534c13d07e203c2517c04900960ae20aac155145d171e1f6813b01e2171c0bf45cb87da04ec2e580f094130eb45044a6787a20f640bf4a658286109c531ca5b14c305fc52fc5d30b69297602882b894b70e6c0a1807294b300fc1cb813b020e295e039898d00cd06d60cd81b4888f111c2d54a55843a01a221bc1a1086d02ce27680b294a70b240ff44f7815e13dc05840b984a6085a059c2c70a25005e05c8017016518ce2d985a700d5157e2cc85970a3e157a2f8c6330be129461d083be94870e745214a4f87ce0ffa524c3e714910cbe2d7806685cf0cbc17349d58a9a2752064c54d0829031615c80c5019200822e5c5cb0b6a01ca24dc5290986126a526c4dd0891292e22a83769493107c1ff4a47808e0082522c5290986125a521c0351341) (ReplayFast.packedGroup 6 0x2de445f811711f92de608f81251151111e01484468e032de447e46d588b20dea223c1251542111c052447180a603aa236c6d508e21c02234c46908da1b5a5d2c1eb090928a627e84ff0b2514ae2958a29128d14ae296852b12c10b161948501039e0b12579c22d0a6220fa111caf30446089443041c5838a2e925a1c025075a2d0a5d5c04706f20ef45cc862e944b0fb451288f4961f10a429488f4884314a42104a65828629945878a72975304e43344a0b951a047c5054ba7828629da122c24504252e960e08020835f070c12a41a9804e015a002c1af000a06a25d1c43d12bd1376396856b0e6113665d189008893133426c8448875f137426783ae9747240c592c43d11dd0f0e060882886eb13a40108375019a0f0a53cc39b023e29e21b5c3e706d62c925b5c13916d52e8621585fb875a1aa2299c01f020109fe28d85330bf609fa3c5c3210a8515ce2b9878a94eb15bc2b987269173076c0f089208ca7047c08b88b889d70e74329429b812e29d20fac1f505350e8e2758b26818f031c1d14aff83b6008c52a85db0b52002c57f4a9188560cc226bc09714ea135a53cca7915ba16945484b9f846e27724c6c98d15192e761cd80630b6217cc0068a5a8c5f011c3174b3f890e0e6458c436b86d62cfa5cdc113073a04ec34b85a51516000400185ca973305641718b1e972f145c46d4a09823628225cac21f03552ad62438ab4972712ec11d89ac971308ac25b8487171129de1ce8a76932b08c44ca4a178466285a5c8cb9112de25dc262893897232e4449b84bf12792e4626184c112e5216e42d887090ab22d41d689328eeb0cdc2ac47738ee60f2c1ee87748ef313bc4db8448844f215411347738ee60f343bc4b8f90da0eb441c44df855e137c1df4b8d90d600fc4184ae5845608944884a83950601d2539c42715c9298e08d8a62929b2a84092894c8c4b0e9408f8a730c4a00042d78a8a9717121c25c8a229697055c20c49df844a2bec2d685ab0c721884522838f1695271609d8a7a907f01ac2d685ab0c7218844e284988f13066c41f44d78762025c05784d709a600bc51d83b1012e277a26bc4cb09ad134e26f84d3075d1dbe5c5876f0ebe15cc3c4476f8ae216243b74b8b8b0a160c2b58762837300c414e81b8971314a44e94b878226019a246c42d091919a601a86688ceb13ac2894289870220aa142c04d06f505c626984df050a0a2c1d780b682db0a2414380b882d305b40b881690dd105b6350816d0ce929fe1c78402948f29fc2d24607850e0a2c09c813b02021eda175c289051600b452342db857a0bac16d860680cb041c0324a69845a207a032c98b00ca00445344ac582422b125c2c537170716642ca850d0aa20ae25c0c17f162e17dc2e74b7f823621b214dc29b088606ca486c2d712192df6540881e96f7025c09a4b79820e23825bbc15700f92dd60ab841696e70b5c0804b7185ae0bea5b7c15701f528761f6810b14392b1e1188ac696db0b7c09b4ae3824e2b16298840495530e0440a49c9824a27244a6c9a515511cf6399870d034a1cf248ac22d04562452485c02b005222c20f7c2cb01d107960f781e50571090e1218ae28cab04ec32a8ac491ef23dc08e8129121523de47b811f12990bf617e8100839b0adc15380e8839307240e682b896d70b7c0804629822618a25b4c19f042d135e26b83ae84f708dc0ea827a84930cb42574247848e09225b3c50109fa120a5b2c285051206c2124c2490571203608f81171019208608e811f10410b1614282c496c726ec033435786ae09ea2adc45514961e342558477077e136c2ad4b3b8a522cea5b0c4db0a751106220843788a610da5afc1f115012d7600f8019016d2d6e092840487fb0e3c1fe4b598532297259dc4b716752d5e27e84ff0b2d2d560a5812d05be03f22a7c5250b3112c622a854f0f1a12c40f54b5396a213bc242454f88aa2644241878d00a2143415c84b18492153c2584b51890a120c2198448969f196c11b822f04f5269e22a89a6969b08dc09c80709697047c50ec52914391fee29283f50b320cec0c2440d86fa1fea1e4c39908190f161e283c89693041c0bf4b0988462c225a3c359025a064a4e7c1250a52273a5a2c1550cb112361a4818487df12341f785f2935726ac55f42c5858a0ae2032c39900c92d0e06c810f014106ee27084430375142e1da8139162d11fe14c801683770ae40dd850b08fd045629881150801163e2c7847a86330c641048316968314c45964b3f890e0e542f94b2981ae2ca259ec2d705f12cee243849696730a740db4295833608cc14a81b8896713fc280825309652cde2a284b2815f03940574b3589ba1112599c09b004107ce0018ac483cf07cc0f382b8962704bc5894b31817e0ae2057c299015d28661118a189503066c540483f8042025441f4a8184662b3a4f6c23313d918be3178a8106f52ae61198ab8965f15345024a238446288a1ffc3ed07fd2cb60c2861d08092c1e2ee85a3160d0ffe08583fe964b186c56141e983362c920ddc1e903752cae04d8100965304640c24b2585be08cc107440d827a0fc4206406580ca2c92500c4e90c9923561a4826e91a304842118ac30c3a280a450c11d03012276216834503011836306889d022e049446a489d8c1a2274450410982122342486c137163e04d247ac3ed0226))) (q (q (ReplayFast.packedGroup 6 0x1dbc3b5856d0ecd0c0629083010a790df6465811311450bb61be8b4484ff0bb413f40c5818a23e227ac57d0add0ce62bf833889e313fc27842c38a0613d20b6c16d058509ce139851a86a728a41a944b380c62eba058c03101610b0e259884a81770b0c05d461580c618521e0c4d107811b760948abc87b70f6c34946cd8d9a224c47f813b11c51b364d58889027a221a130c75d0e7e098438d45898afa1b322c2c5850b121c0c2c386ea8b1316245c045858dfa1bec2c286e88daf1e143c185690eb91b3e1af81ee88db2dfc5b9446988d211b2366c5830b121db22bdc57b0dd61b5c12d86e28af715ec12f825d0d9d15ee36682670db915c62bd85710f0e16143b045718afe15f42bb875e8adf16242b88770867315942be8762866b0ce419a84ae89e313c44d842f58a9a165a179c4f1164d0bc63b789af0f0215bc3ae42ef85e20bcc3a782ef0ec10bce17a82f30e950bc6399874305e21cd226bc0970062135c05b4b73963a29741bc47218e421c4258bc38512411c8638f85690e412c560988b14913b14b444e834502722dcc17c4b03806a167a318c5ab0c42174c2d285f7023e050c1cd86310749173e0a1812114062c0c2e748a1805a2cca392c34111410f161e28b168c630f1431841ff852e07fa14ec2a9077d037e018829d0262037c39245f587560ea42fa4b83838a07fa558c3ed02262ac25c0c5830dd926ae0a189aa944b044c5124b7b869210b40c04b6d869210b43ae4a91823e2a42599c097004111be01880b516f611ba594c22d044a24b245bc113102506664af81291289033e28b88e4819b047c08b88ca818b047c08e894e817b04a4092811312862e5c45b4095853a00c40cd8233142e0f84225819905ba244c0628a3b012a02f406680ce822b0fb408a462787560ea43134219843201aa58dcb8702472d544734003851e048c0014ae7812e02d216cc2ed05b12b665b6810094df04e451f49cb807e16c43078075139629ea51ac009141111fe40c843d105511be23f846e8a5714ac4b2478980921e22518c12115cd289e1a08b289443284c49e83451259072615381c88bbf02345044449889228c20dec2c10bbe06f24f5c53113d5105620c8b1d0829284e1a08a2686af08c41ab49cb827208dc4e5475b8226234a3acc23313ed0bf617e80fa85070364454428180462132138c129146905be1408283002505ae0e1827103f905160a2839b0226295a0b4c16902e605bc0b5867889eb13d4509463d87da18f2052c0a50ebe0f2c3ad40a587ba0f343ac40a3890e12e45374003814a000c05145cb807e0e5c2e5800314b107462b086628397072c0e88020938b0cdc0e44633820e18cc4e2412d808a074a07cc2df025a03e410b4865857a2c6a42fc4c11441063e0c7885e8b3f047c4324549876e2b6229ac5350b3e1522144c28912ad2b764a8838110490b9e11a82e695b300fc56e485f861604da1afc2a906bd09e618682788bfb057456c431b83da121216cc31b0bfa0b6213fc31b04fd086e4a382270436217a58dc2f10a91146e0e18b1a85b3146c18d82ed05b12bde430853110d903c608380f0837b0b040de418985960622382c2cd0e09163e196858e939f2d5c5c149c788462e024dfc029139d23765b388dc87df0e641f7489d8242227207fc0ff020926ae0a288d28653139c28f853a84930ca412443d587aa26fa4cfc99f125a0d24479499f86860d144784291857a0a42453c11311b521960a18a56909f0b245d9483b825e0ec2329c0b301691116277844481e3003c005898b0b6203c2021c04700860f02299c2a9138d085629982148bd704b40a580fc81e304ec07843d5821a17ac45f411987aa194c08e8121023220ea425c253145d20de25c8225087e08ec00089aa906b094410b821105ba08d21fec3fd14891f5602e899e8e771f543de43e1833608cc57b43d5914e194c41a8127109d0f4e1e983d507c21cea329c84b0ca620dc432484b914e212a20ec04316650c76165832909da0ae4061841c817702ec18e85a097670ca41398366945f28bc03e499b8322266a0e7c501039e0ae25d8c4ab039e12ba41bc11b024220da5d1c96117462472537ca4304760e745374099813213822bdc7810f0615ec3ae4baf8b62121c2f9800d13412eb6281850106ed2bfe2928ab4821b043409288e083c7087457f41bd837a096c0f14b31890e2cc22d7c225132e18d431d85b10b5e26840008abe95d3087c0ed8ae88e0f08944814095950202540f342e185c2285a37fc3ed08522af2378c6ff0dda1bc42b686e88dff1bfc38385750df91bfe2b785870dfd2dfe028845d06f52ba625c8ae8968708ac4f44b31896a125242cc1f715011e2601887888313062456c4511859a1442062c335018913b619a8b308523138c1788290853f13b4163829e819b033442c40b1816202d414e81348fab02243e445c787021f52048c0910b8d2aee21586a88c2b121c1ce86149507021c3e448458a5220fa145c28705162aea337c09116850e4633783908c9f193c4f4463188462c5a30cc9e91312265a21fc23b073a2a0a218c4310c62186421f4277865209dc1b347018e0221b2382c32d0b220d9a37ac6f50df60fd4382483396f221345bf8838820b183441988451076041442749bf908621b40878838906720cc4df88349067046c085883296f3) (ReplayFast.packedGroup 6 0x193a221c7db0fbe1d8c49943918fca1f8c3b18934869b0224243808500060e74031886d10de201c42e83e7083e290c25c83910b650c7e56088d8851f0e14438408f851e2072012c23b090e12e4275849715ea09b41a68609063d00462438b188007059c00880250476000c042839d011e0a3c52180230c9e16cc11182250b4e2c6a147c2571056286424384b9106e00a431181d516fa202a047c1670022009404288251486008c2d985a7157e2582012c16700060214008802508ca068c1ce84430112207449c8023090e023c28b88d902262e1c14785a50b560b5c2d886210cb6045411b87591259023e01180350f8e1f2c1ce88b510aa04940474443811224ca220c39b0b9110261ce840887ab00ac5c443578ade15ca190c3931459074e02881d28637095c42941b982422272051c39d0965009604485c4802303d44368025010a22b448c8bad0f42201c4398a43014616cc226863706f60ddc5c5801d07722184170823316aa110400884e1088606e2012c08910b9004641c80d9004a121c3cf87a3171e0e74031884307aa0fb4008832085432ca44f4428f82261e145c34127929a259a008c531024e100c30d861f0be6170400880a081eb0a3c0c988ef00561f140c98003051e23f447788ff083e0f9c015808712060a8440a803504e2051407a88f2854308ac4e488a8828f07541ab40f58e72234a001c1930bda0a3c477802b00061f1206ac4190aa20c6a001c8ef11fa021c48182570e7600ac203839d090e08ac3e087bf0f76205401a8b430c9e2e242d685a50b5216ac11b823d047e241c31c86050b62168c2e086210cd604e420c8551082e26bc1de81eb000603540d4835711e604a429881150932234c06ec1a516e22c7a06ac0dd01aa0a842dd85cd0bfe051c0898115144a1e2c07a4003902a039c1d888a9075a03640018691046223ca2f6c1930eae064c14788ef010e24045c988f0851f21340c9c089051e02240c9885d12660214488802b103a24d401a83e7083e2acc0a288b511b224e413887391259064e0448193051f0214147823b073a17b4015821d0c9e28622f6c81900461f0a147c857100e2ba4439419381121cec042885d103a2444499828f12720e74011851711b22e1c2d285b10cb608dc2d58621006a044c52b81390f9a121c5c4811501ea24f449682d706b204c420c81930aa22da4071428f9266215445a80d91542111c2d4828f0b8224b43378b5511b117164e2881c8b7b209c1c089528a4f0e0445e436f923e2534458436d870a257a15fc03500ae0f641ef8404822b14c408a83ed0671023e06c8067088e16942d485b10b46170432d8057014208f411f82bf011e17b2190c487075a0e7433783ed0b7a17042e2861501ea1a5c30f836f06da0c842938402944700ac50cc81d0f2a1e643b1882a9397021c40a49c5870a24da1bfc82906fe208a24fc49f06e526fe01487c591e2240c3df87bb0ec51f0e3e287c312221d8c491497d870225f229ec37f11f512ee0a18ba714be29ca21fc3851011087e15b845f0f1907760ee84bb043e14f4000843e936f21cc421848714e114f60ee823b0976087c29e49b1870225424d7caa911f526ae0428919900e243e1c0886a91f30e0443c48d186fe2542457c385102922b604285e390e20e14403453d887e09ac005853d0bc5229e4af838510491d5e40a8667870a240232ecadf11411766510875683a7067c0e942418276295a0e9c4590482074a29ec5d90a7917d61d68ae28453197411444fb8bea199a227c13b169107e60dc81f9159d056e0ad824f0cb110262d88408886310c422744f981b60364457447388aa11cc5254207840e261a149c5e90525129e27c84fb094d22962a684aa914713fc4e2486380622cca0fac19b05c208cc0fa8af090972b4c40c4849827629845364817845608b448c480f80aa1c6a3c8c0db01b22292267c4cf136d17262d885f700ea102c11b8b3683e7169c2e481f31515180e29289ce8adf036c2b74543845a1dc2138c22d04e1149e2a1852f0a4e180a3c3c3e7173907d60fa84e08f0b03d42d2463b89722e2c11d863b0bce28623b8c623071e09c23b7c5310b5a16ac31c862114fe288a3b6c03b0db908861108225128d1d8e112803b00d1190e3218947044a218a01dc5ad007616923b0c91308951d7e21489bf071e2aca3a7cb571709052e0a58b468e970f6435a4743877a11644e7431b8572143418d473387be19f2381c39713951476015851c82231c0c4a0811111c11c0e09488a68dc7291c035400f8456003c4e146d594ba1b5214fcac1053d00ee2f286450b6200ea36ec225150d0c5e10f822510ad0a7e39c829f062d17c64a688c48bb700044d0431785be0c5a204c409096514b6260852c8ae7203c06b88168adf0364456456d80462c0a29ac4e30a691026275840914ed14f60ee843d17290f8e35a83e30f01142e53e850b0cb109c60948acb04e114b621e890e8a37050c46844a387ce2a4207cc13901f1003e00785da86fb259c21e891e837f08940ee8a8e8077089425c848704760e742d78837134213ac32b8a7715ea128c0df8ac900760c942f8433987a2100a180c4f30601043e19c85730ec10436086837d10790436086887d021e2122281c52d0db90f6e3898a750e550f4e1e983da85e31dbc17885030b0e15d43c8450385e2)) (q (ReplayFast.packedGroup 6 0x74e0098109008a01d404780310856127401d819b03a608cc54081f903ee275c56d41d38476088c4a38afb0682169456685b111ce26840198b328077089401d408f811e201a03ac0450212004c06a8075037a21cc4918b9312dd06f618b803b10ae077443840758026042402280d5073a06f43f688730fde248c52a85a500ea16c44c589690cae19544ab8bab11cd06f611d84b9062e18ec01d8861037a18d42f0899704d610e40ea8481089a1ce44db41bd8f421e941ce85b11316184420486570caa21bc4358bab108500ee25c823b073a2bec2d685a50c8a16c425380110cae00ec22689d70fa503564038a23103101d62d585d30b4a17dc08f842b02860f143124045802624cc009885d002606d40098109085601d4018811f0f92018c04b881d0f9a24e40cd8ac10c9a2ccc20e8b29125a24c40228af30a860dac3718439096e12d449a8139127a035449b4075802601d40dac93911b2121c5cd40758856004c08487c9103a1f3449c8911090e2cc454989370b4a01d43c3803f126a2eac498407592222a4c2d2860f0b622cc449b802b0f9a047c3e4839d0b3e295c1c8813917562c4c4988075082e24b41da849f0a85051e037808a8213014c009806f0006022a049c117136a050c2d585d314e5004e0a38109065e0d8c04380130126121c25a88251736188c4098ac1103d04260848147810e024c4154109890e04240438093104a024c043832f06c62e6c40941098026121c1978363010e024c0848003065e0d8c0438013012608bc560880d0762039c09b8a690ce60f6436c410980621ce44108109078607c40da8439103e08b403585ad0c72126429888248213066c0188b33045e090c5d6804f01de07c43ce81e481df00c41178b650699024e1c2809306c6036c1978023006a004c0d1839d0fce1fac4af811f08562a3401e85730b4a16a40a0813f0b62168c32d8057047a06f2049c32f002607c4011803506c6000c1ce809301de2384084824081df0cbc1ce8363002607c404987e10fba008c001838112a20d345bc80670b4a16c432d82371481024e546803d0b4a0cec2d88b4e807b036c2158a0a802700f41b1801301b60cbc001839d012604240778023006a0e7452b8067027616942d488d711c216c42d183d50cb6015c4758237028d042608f870081270e741b18013007a024c077c0db12c20c7c4734093865e000c08483630026036c0118035073a245452b80670c9e04ec0a0813f0b5608f446b88e10f6a1ee446d86210856282c1388af309d62b1201ec0930762000c04380e701de0d8c00980db065e0e740e9823105be00f44918961118a10ac1d68a0b04f61a6c35584470afe138c13f403d807a08dc56341d381260cbc0018b79010e039c1b1801301b60ec409b81998cee0f4433c409380261ce40e98ad706c6004c06d832f004600d41ce8915012601a411e823f0b4a16a42d583850b62168c310895f0fce1fac490894503322b8419f805683a70bec197801306c6036c011803500060e7424e87ed12c223dc546856d0702295c2d485ab12d2255c09c85a30ba62e6458f805703aa074a17dc32f0026025c1b180db004600d41ce849d122a01a432785ad0b4a16a42d58381047a08fc30285b10b46174c585866b15c2015c09c860703aa0e345cc8b1f01f60b5c08181d31236254449f842b0a622bcc0d282fa83a70b945b380db03a60ea419d8185146610bc20b8965077a0d421d4c1d316ce106420b8559077a0ee44e78449086d0e36011891500d216ac310895d123e1f944a187e3023e0cfe21581df04e22bcc1d48ac4863f10ac2b740938c9e08ac58b403d8cb6263432d864f0b6608ac2d389b51165004e00980871055004e197836300060e740318487010e0c7c08f842b173620640158a93045616942d587990f2a204c2d885d30c422b84284809f0e72207c2988271158a20fc1c683eb07d20eac21d84c901260f640bf818502820cfc2fc8197007a004a284c42b0762039c40580d70bf5110e0468b6a86c7000c481800308860cbc1b1890101ea14241ce822f03362d7c479822d0c9e08dc1084509865e03d4001836300a6039c45480d9076223f45bc83ad0cee04dc56081328967014c4d74443870a0d8e00189ca84f710ac06d8035075a046c59684050676186c30f85b10b4601d413d81a8865f0d8c436832f073a1e8428480db085615bc3d28843088607c42dd834d096621b22e1c053092d16ee487832e8a13000c42644e1870a211a1b1c873073a0cbc43680f501b610ac2b784e110861ce4197886d01ea014c48c839d01b610ac2b788430f4a1e8422184e1000621840908a6b10de2e641b185730272105c1de81eb03a60ae41a8850d16a6273a21bc4370b8614245d2457394c219aa1b1caf710c221dc21a84b7068a1afc1b187688adf042c42444eb867e0ea61d583a908762662270c32f10da03d4259c42b01b6014c001849781ce2e3c1d886a888870a3c197434d806208bc0cd89f51666090c5ac432f810e201a18fc0871049064e1978a48800702140018167073a064c18f8873105625a401a8023011224e411d8961028a193c4738ac104450c7e0b38193010a000c1ce8089069a110c047803500460e441f3841f028a09c42598497063d12ce150892d0f9e1f4401d4443869a022404288250046110a24bc23b044a) (ReplayFast.packedGroup 6 0x1fa4084407781ae21b401486dd0b5a16942d585e50b62174c55b89650a9a01dc381895080ef15341128a9b12be1064260813913f627c411b852513ce01da000c09312c200044b44093800e035c419809312ba21bc21583ad002600a4550822501ba04fc47185a9128617042218a0881270004049886c828f001c0a0c257028d04fe1a08b40821315345d88108822f15344fd8b4d083104262a689fb0d521064276831d145503d6001887481ab10bc2b8401181ae036c40240078022001c42e4011810e0042051c4bf0f02143c3c1408f94c229ea008c007002221b2022c3ad1181004621580070f42201c06d8011011e21bc1cd8a6b0ade04840228842811f004400188750f4a24642f18a4b1322115425883bd0036005423b81eb011e120a022c73910c1004640380db0856125a007cb8f0d51001e0038939010e00440038289000e269c0074011800e2b5c415400f800625d2003c04500222a0c00380870f9a04ec499842b0b960fb4009863d126209c406888b5008e2a6c496802d00be24dc0ea800f012a2442007c43d001d001e0088007010e2362008c06f011601145698045000e035409d80a3134e03d4008863d1049028e05188230b962092051c023014629642158950802304ec08380f510322094414802b04562a4c21583ed03e62af423f85ad0b4a174400840f5814610ac1b640d591b2204c1c088df070a269c47240a3820e036c0118b63089d0046294852f0bba0042022c007000623a449d8045010e20b2022c1070006036c01180670b56174c22780278856258a003c007004e021c4994027804e028c022811f0856009c051890b151616ac31885d30c42035445a8855126a035c2028523030a149449e833b01df15342ca40d5810e001a051c0a3000f009c00380d5008a2b4c49940458346011456988b4800f009c03780d5000e022c412836d134e26c2003c0d51216039c1d88007116a03bc405400781ae001a077c90b151616ac2e985a90b460ec408f842b006a036c1c0805702fe0e140ea8607000e1ebc07788c2800f2a2c2d585d30b52170408f8045075a28241158691000e19da077c8b1117a08ac22884b10872211446440d581ce000c46380d507622e844b140dd937a01aa06ac4f901ae2042013c02701aa03740438933010e1f340168a83012e10ac08f8ac1125a2ca41388afb07120f9c2d685a50b5624d430285b10ba606e449e854d01921064065813902b205fc03981e701a200cc02f40dd81aa009c043893312222b9401680970856047c06e80ed126e10f4579892d025e14645c1846881bb047c2158a930b5618842e985a50b6216b430287c70f96025c0018465153624c453d8139162624b4138854315e606e456283eb098e10ec313864a81ab009c051c003010e24ea013c06f0116009c5698003105a028c1c28970814707c400187f3070203bc4ac4027804e229c013842b023e03b4051882908fe2bcc40f812f0df1028e08f842b012e000c01a80db00462a342d685a90b560e1430285a30ba61f9c49087eb00ae05fc11581df03ae04e40a0813f0b422c4c32489450a8606e42634027804e269c56e8465012e047c0518819104600ac1158a93072e00fc37185ad0b4a16ac2cf81390c0a16c42e9882701f62c7c332812f05ae08dc40f853103720be4417833b0a9a152c4fc40a3823e10ac001803501b6008c1c08a8d007a1f4c48d87d70b5216ac2d185d300ae05fc16081d70272050409f85a11626192449f8543068a131a047ca9f0746194a013c003004e2a4c40d8a8d1251009e0018739018a258c00188170b5618842e985a90b4616b4302842b011e0f645338139124a20b44a48027006a015c29880dd15e5023e5628948808b047c21580d7136a0eb422385ab0ba618840c2817f0bea148c20282bd052205041a54013827607cc2e8844e8023047c4c5802b02762a9c078818105b606b2003c08d085604dc0bf830309ed000e0088007000623f2003c0030022001c00988a9137e2132012c0470cb9001e0018011008a001c469884d07da1c1c089806b0b4a028c48140078006004402280f5033600c45608b33006621341ce80630e0e26842d985b70b4e18dc2f2864500d601a409488f7000e00942438982808b000c008801311e100ee04b8b9904aa0adc0e4402181ae1aaa008c117008a000c419801110da22fc3ef87db0eda2582008c117047601140848013073a1274215808f01aa035c25d83ad036a21cc01d885b037a275c023802f089a0da400880210c7e191c04685bf0b72176c50441b580522a842d285a90b62170451a89a0807708ec1ce806f090e12e401d863b10de21840da8b8d134212942d985b50a8a27bc2e98523080a061443b8525067616520dac7a113ae2abc1de83b9089a116422980110c7e19044f785d30a46061443b833b0e9d0356462803b1071023e04780d4822f004c42e89330026011445a8117005224e403385ab0ba618842d485c101ae10ac0da8a090bea05fc0468b6b125900061d6811b01ae298c00080d714c901d60e6825505660a940744045808a01d44b0886d04760e7425c82250b5e20dc0e9843903aa004422684670902257a0e9c63f0c8e19142d385e715462a140354075808a0424009849d00ea023c0e988730972077442d89d7008e2b7c22688a1136d077631d885910c1)))) (q (q (ReplayFast.packedGroup 6 0x20f201dc0210002001c001803b044203140238003014a01ac2d585d31406050c4b54047800603c44a7403b910600ec43e4029804200040038003005210ac06888750442031457d85ab0ba606141a08948807721a428d8880805303440108001000e095c001806f005200b404b80e101ca1ff443e87ff00e2253c062834100d616ac2e9818502fa029409c803b163e0b8c15c819f038a072c0964029804200040038257000601bc03a86cf026e046405888ca80430084009c001000e000c4b1842b008e016c0098029044a25d2014c3ed07b22a42013c11f01b9008639c80210002000c463800100060434099800700de035c0138029019b0ec404786768053095c0868133011617f403a8257076202c404781ef0a66030c20d85910ee5009e037800100060434099815f0052029436540218002000c46380270002001c001806f00420332038c981044a21f2010c07101ae0ec4047867706161a4406a869904e61a2c131802081ab096435540cd8002009c00380d705d2095c001806f0762023c34f8349019a1a6416f869b06461abc19b81af0d16099c35540cd84be1aaa013c001000e095c001806f01a201d406680270f62232c3d988cd107a10ac08f89df044a0374467813905be27fc0808b2b013a03a429b82d30b31009e00180070002039c037825700ea03341d8805d004e000c04780af815e1d1c12d8718819b06240f7809b05f902c61d8808f0dbe1b9412d805d0da102be387874504ba1d52052c427085625fa047c3ad12c501c6066811b10f9017e068817b00ed016e00188e8808f000407a40298276050c4764009824210ac06b83ad027d0006004808f0002001c12b806f0052022c004808f0002001c12b802d008e0d941af854d019227ec12484ab018e227c16289f30169011e004808f000e011c509805b026a210437483cb07ba0f4437386ed07461b9202dc007011e00240238a13086a000412b805b063608d439a8737085614aa02dc097005a066c450841d0066016c02c805f0166135c0d88a07016a040c23083a3095a105c11b813900e216cc2da85a70ba60604217842b043221fa02fc0a50ea6227c3a040478a9a032420c89f90196182a014c257015e022c12b8235063600b44eb8aaf008e2a6c175850108ba0ef404882b901ca017c52982d107a60bcc2cc80d5142600a44bb40af84ae022c4eb8aaf008e0bac280845d077a276c15c80918aaa0cd420c4029929610d439b85310a5500260048053028d00260048029012225a40478007015e2582048c08f0052251c00389610856173c4b44029800e095c0478235063600a44a1834110de047403585ad0b5618142e9895d085614c40488ad105f204e44864029884e050c07b80290162250207bc86d0a362182058c11d00d626ec3924009801220ac0478007012625844b480af8a92190c01488788013001c0a080010062023c003806f015e024c111800901ee040c0cd841d02ca02c457d85ad0c6218144a183410a62243417c40f7815e024c004800100de03da004c007001202c207bc19b006210740b2835a81e32bec3188942815f02bc081808f0002001c049822302ea21b4035819b0b4a22842d8803314b62572057c001006205c40008031000e01bc0498175012e2344057895f03ee2d9c0cd88a1083a059451d82e31601024e5008aae8123048436d408f800e095c037808b01e2001c049808f021203dc004c11f044a277c03585a50c6216c4048815d0276172c4e1800912b5057646f88eb007e045a048c11f0122172c4a940f792ae172c4734095942e0a1c04a408f812603c400080070212216c058884310e61e8409d815d10ee153404784191762032419a8b1c8013002408b40b190de1524435409381e210ac000800713ae2abc0238a9b175a2dfc22d809301ee047c0bf83b90162239c09d81f30ba22dec0c0833b12ee15342ca87ed0a6d02c608f802d0856095c112806b0b5618840d1813b0026270c1ff80d1011a0e9c02f80b103fe02d20d1c11f044a01ac2d685e513be239447584c10a9a27c43db853682ff2abc1da80f101ee29e408f8001012610ac00388e307da004c1ec8331044a25a207bc00101e2024c00388430f4221cc09d8093153610ac07b887109821c2a0aec10b143a18745bd40f780de057419a80f68127025c0978b230a32024a078c00704ae01bc0458961000e0424078817590da0894470863312a103c60848001000e275c54d850110da1f74470895f155a169407881bf012a2472084c739000103de4eb850108d9024e01689d7155e140422e83bb05360ae2048c06f0d9a1b8c46f408f81ca14340fd829706aa0b5203bc6870e1205d4365400180ee0004003825700de231441c8225076220cc45f806b0856277c2d288c90a9a1c0c45e808b044a2a6c20c88c30272130406e83d90eed01de0008007118a20e44608225106622fc318806a805318c457d40018052000400389610856035c04883ad0236000c1d8887311ce2a842d585d3091a289c07b89768053001c12b806f011620cc1d88001000e01dc21583ad012600a409986f28053035c21583ad027e000c3bb84c301ee256c43b894b011e00a436e82df027216a408085c10bbd03de2a686f308321dec07b83230ea1024e0038001106601dc21580d7075a0ec44eb8a9b0a02095c3bb8b910982) (q (ReplayFast.packedGroup 6 0x16942d589710c4200d401f896b0a2e23a40898b0f022a25e44a4814f06b216642868a5d06f21d0c1bd403f8b62001400080030c5219a453788e8806b008c55f85ab0c4216a42e085a30b4a16c41128003000a258c01a80010762231c09280d9011e2724337803f0142015c4b588e904ba023432d8b1107122aac4a4403f8eee1bd41ef818d0d55001e4ac8085000d00ce00280f4805300a441a801500362c5452e402f89a22d82004c11307da0ce447a4005800200bc01980b100b600143f687ef1056008c4b0800912ee10a401f80430b4a16c41c08957012226445bf89dd0036005452e8237008e0e2432d404788521fbc3f685031566251c58a88c48087008c49c89e9170e048c110403f92ee24e44b78b910a0e07840234009804600d429f88e700e62e1a002c02f0162016c0008033001200fc02f806f00e216b42d285ab0c7217942ee862101260894000809300de00141c0895b098610a4587877111be2d5449f40058b6200040378023006a278c031845514960ef41dc809113ba093425582370aa6198432d8387071605bc52287f70ff2025402189270872076c0f181ab000a126413480d9032e219405d85e8812b06740dd4093927a10a42948b0f11b2145c42a8b5b116901be40e882f044a130c21485290e7e1dc43c1881f062a0c1437d85eb116d017e000853f0a9a2754049881d116e208c112806b0e06169201fc009005e02c402d8001006601bc5c8803f00e216ac31085c5044a0e144b9875f00bd01c61508b5500e101be004802f0162016c019809500de0dfa04ac001012714fc01a807100e716942d8811680e3008c5c3865f11b101be2a680010a7e278c414881d0f2e22dc4098225098201ac1f685ad0b56179431089fb176212ac4f8823704a2116c29289ad04da09ac222840310320cec0ea83a7075a0bd4405851501c606da004c03313c600bc058805b00de209449982250cbe16b42f2807112ca130c4d887dd1266264422a89dd0f1a005411b826d04d60d0c0ed894100122472038c9d5136101be05888a6807f20a401f882e80bf25cc4618b0f019d00fe214806e806700bc019809300b602c42de828907360004039803f076e0e043cd805f104a1e5c03883e704e2207c014881915261694307898f088101ce1cd8001104624c44a880350046089432f83e7083e051432785a504e2237c11b85b1127e03e4039409380662b6c02d8033005e03040588092806700bc00080c5004a02940008a9b01120094038802308e6136c2688a4b09be0ed44c8804f006600544c9845516fe025405180d9075a25345508447126a16b42d4828d044a18e42d1805703aa076c228836f087206c424d823312da150423b8352818b0004062896f070a2bf2062c05b000202c40498035070a008c4b3895f126e2afc1f3841f129a05142d28271118623942d8894502560b7c5d48b008127024c41440b1810a0002052c9690be22582012c47309b6134452584df1322013c00a801b175a2dfc22a89dd0ab611dc25588a306a6038c0128540814722d4460865f07ce107c22085a4812b24cc4ae822507362e7c3274093903a209402f82250982150c39f881f046603b423f877e80e3209c412894d101501be29485070145017e413841f104900be01789ab000100be02d885d10e60004436802f115a11544ea84ab10ee154c26184290a521e0c29d84e709de11f2023c71b07661e02017c05b000200bc4568a9b008d00be5bf87a50f42000404985e313221154239855b002a013c23b802e80b702240004047808611cc2688a4c80872dfc22a8451133a11f201dc52908520ff2017c4d109b60d4c0048540805300c406f8008804b04c45524009833608cc57587608003000c0008905001201bc0458001001200940148900804b000445780098002240c04388f10012240454d884d11f60e5c01f802511de29542d685a50c2e16c43078665046e12b4257844d0a8a0dcc1e683b7079623fc4fd8907152e130c2c54025800200244808a9b11f600fc1cb808711e2213438388fd120600ec2d685a50c0a16c43078665046e112c4ec84ad11e60b5c22681290a620be41b9825f07961dc2004c0011206021c47884c111fa01bc4268707001223bc5928a55092a26b40df85ad0b4a0e2c11b800b032a18e42d88217042201cc24d8235120e0b7c4fd86cc8013000404388f1109a240c47e8707007600bc0cd84c10f7a1f0429e8aaf00120ef401288f302521dc41e8876e80771f04550806b115204a404a88f28053269c4d7402587c21d82010c3ad1151004e0b4867100be1b22004caaf06ea275a003c38110590006003825700de022c00980210002001c12b8003005200ec004802d012e21d411080c5004a26044018801128e10ac57d83410b5a16ac30285d3140604e458f841705ae2e6417282f905ee149414680b50742010c450819f0336082c0d0892b05de0b0c39e835f03da294a012c00310ea088403585ad0b5618142e980470682016c09c815902a60604371842b12f6278c3fe862f0049016e0018b1f05ae0be42988962808f000c4a44009801208840238981119a251c2158afb1376289a023c119026e01ac2d685ab0c0a174c023805b0856232c06b80cc80b70d0408c8a271406232c09c8531167a293a023c94f117610ac06b86788013220c43e88690012) (ReplayFast.packedGroup 6 0x209c01a882d018a094c502899513da0b7c2a2881d100e2064412862d042e0f9c09c8149032a007440a842314aa06fc2d288290bee264420783b71045021e41280c50102205440f88070076209c1f3842304e220aa037c84b1039015e0408814807720940628083103a20ac4038081102a00d441689df165e20ba01ac807105601bc01d8087006a207201dc06f010e2074062881f01022054403811f007620ac25c805713be08944178afb0b5a18e44cb873f0466206423f88290466149437d830b06220c0c2cc874d0a1a069438d81fd02d6070410b403b818a020401d8814810f020c062407582ae14e2039cafb134a2c22038c7bd0fba1fb43fb89df0f4101ae04a86c080c71cac39385630e51017645c82610e1a099438840598e2e159c38a403b885601ba019c20507460b0c242402d89a22cd2013c12f002d0096294842d09862db437d830f0f05000606e806300e60004012808f004e022404281870322063403880c5082e197c2d68639005a10a40678539019a12e455a852507f216641d186f4805b01cc013808900e2037404280c50cbe16ac31085a90c2616b431c8025011e00040c38417076a08940c880d100c6016454483e50076037c28280cf0a7e166457f80cc804f0094047800101a2037403180730126047c2158059005a021c02e8071044a277c09f806b0662009c06780d50b560fb409c85d301be10640c28b130a9a0cec1d88075015d00b6049842b023e03145468043007a16ac09c833b0c42105c2918405153e153c0674025800203740318073083e01640128093023e128c0c98225004601c404380c4804b03744a680d9083e061c0c68a3f01521bec08980de800303a405880dd00c601cc0008089010a01c40628225005a130425c84c3017603340678033011e27241c080d9004a0232019c14f0a7215344fd88a50316053450a81ce805b197c2d586210b5a18e4112806301ee00ec067802d011e107c35a83e30eee0f3c1d1877c805b197c2d485c1044a101c01680d5017a1dba016c0230296037c558866f0226036409887328003037403180730126047c2158001010e01c411289df00d6033c2d58621005a29242028ac51512023c29280d501be00cc3bb883b0df500ce0588073098212e405d80cd114a153404884570b26143420a402d80e6024c03180dd0002021c03889df019e047c112806b00c2028c07180b1074e0eb405380d9098212e401680bb019a2a6c04680a1011e0324452854d13f602440638457083202d420a80cb058e0b142cb400180c6024c21580dd023e018407480b100e603140458a8d01b6010c01e85a50b561ad433681390676188400083810176023404c80e1075a0f1c06c86b10066033425b84870a8e033c0478419077a154436a82b881c3018c21580dd023e02c40398a490d52101404783af040a124420b82c30d650266031809308561ad405882a9054e02645248523080a023c30180ce8133018c049842b01620eb41eb80d90d6e00cc28680cd096e033a02cc0a700c60eb406c83a701d202c406e807301a203d40c6809300b201c404380c5122e282c19d8381011a038416982cf013200cc1c280ba813303a405880cd096e12d406780bb0b32121424185970abe13bc219851f0131038648b80eb14ba2c3202cc18d0206037403080a301d2038c058806300e6095c11284c10972022c03580bb019a016407080e51536261c04689a301420ae4048808e81eb029c03183ad01b203a405880dd00e602a4049811f07ae0f1c37e86f705a6030c54f87d5010e1b4c038825d09721b8448980cc815303a405880730112021403880c5098212e405d80cd004a0e0404640a780c60eb406c80dd00e603dc07c854301aa0f5c1e387810efa029c07a811f0226024c06f81871625029e06182d30a860354058818d014e02a40498a9f0faa021c38d8071044a277c39f80cf06160c543ae859504b6228c3a440f981ee10ac1fb8093031a03d207bc3d10e9503d61e886fa81e3149402b4001800210fa076c001073d03a600087ac81c700043d540df8002221a06ec00110610366000888481ab000444640cf8002226a066c0011131031600088088177000444a40b180021ea2051c0010f4d010e54685ab0ba6010a050c393076e107c1f385a50b5617dc58286210642102c244848b14921084200832509f62a6204ac6bf0ac61af202bc22500ad024e0008888811f0004449408d8002223a039c001112d01c6000888a80df0004448807f1049018e000889080bf0ae43c48a2e80b71434242405780d6262455a4051951a26ec5bd404f97160d744f54047876219da021c42b141d00fe2268b3e806b121c25c8622805308c412240259322115400e804f00a20ddc01283b90a2e00a404884ab0aa602541734033975a264400d899108aa277400a804f06ee091c258827509060e8c1698652805302245bf8bad1322264c01440098e02001e08f875a800b08a410d4003903a206441580ed105208042964001800a000400180070a4a00cc0588975105a258c02d893b0cbe16ac3108035118e00fc4b58517001223a201fc65f007e169201ac65f0b5618842d485a3044a008c0028003024a023c15f840307120e3c327825d13a5001e00180050002001c00280010006021401987f30fe225d4416802312c6016c49d8abf070a))) (q (q (ReplayFast.packedGroup 6 0x8407180a3005a01e4104820d130e2ccc43180ad000a048c1e980e901ce036c045402d809e0b8c01080e301462794089804901ea045c03e82a7002a007405d80ab05a60b3c108841711ba0394016892e8177013c05189e500fe044c171811701ea00840718059020202ec14c8137113e105a080c04f014601f400e821081cf0164426404f80b2210409a804f01ce04a4063808501ba040406d86790856019c43e410180b2019c42840e790da019402c81351082213421586e906822182027c04f10d903761658470809f21cc0328059109a2184215804f07da210a06ac0a301a9003e39c800e8197066c119807b0196083c0f4813f05ba0ee40b040d9812a03b4057c233033607e2029c05301cd02a602980ae814f014c054404180a6029a001c0410005035e1fd87fa80670ebc019407180e2043206ac059149d01fe157807e81a7163419440118022058a068c0cd16d1033e0648212817b2eb43ec40b1813a046407540a1908621340858700811b0cb416480c480cb034c0468003028602340018065070202c2032c0dd017a121c06c805901ae02340018a8d0b56188405085f7011e034406a842315860e641d28065021204ec06784e9020204be097809881a302542298459089a023c06e80bd090e036402c80d7011a000c54685ab0c42174c08f80a10c2204341dc83bd146610ac021833b027203d411b80d10e9e10640848545146e12a2068c02100b2035c06c811f011a000c54685ab0ba628cc06e8621020e04b45878739019d02f606880bd010203b40584081811a020205ec08d000602f40a283830161051602680d101b2016406b808d0006010c09c811a82870e1405e40a181b2169402c80d7151a021201cc08d123200e4042c08d000500e60298951007201644d7403983b600ac10e8a8d0b5a16a405085dd0b4606a40058039034e139410e81db151a16b42ee827d0b56174c2d485a30056027c01e8a310fae0cf41a3859d010904de09b813500622b9a014c0290e4101be011821d00dd01b632f89a900d901be050851c800301bc000405f80be0002041c083138105060ad8000827f07d4000413b8a160002098c2ed000104b60418a20825727b4000412981060d7a092c083133d048e5a58000823b05b4000411b943e000208cc0830a65045e5178000822b020c4cd411385160002087c0830e09043604187c88213020c4964107810624f2080c08310a903f6206800081f7055400040f99156000207ac659000103ce4f0800081db194400040eb95e20002074c08306c103960418a0681c7283400040e1940a000206fc62d000101f603e800080f301e400040dd810624e206cc08310b9035e04188f081ab020c49a40d3810624ca068c0831275033e04188d8819b092c00040c984a60002063c08306c903160418366817b020c49b40bb810608d205cc24f000102c60418930815f020c10140a9810607f2020c0410001029e04182008147055c000407b80f60002026c04d000102862d68b070b51011e02380a10d8e160435340a18ace15d435240058106001204ec083054e0ac41b3409b8cf619f4248867e8133000403d89d0802300040ab8333002211ea04ac2850001024e2b88589012616042bc8766812716243b485870f1d024608786d6811f29f4000407f80020aa41598151145d009e14b802680e72484438837d09b201fc115807280ff240408f887080eb10bc212890880cf2cbc00040478d761ae42b486a08043003c0258001004201fc001402180b2019c141805900ce23f402c806700420164306813300a6039c023406780b2019c0258133011a01d4001408d80fe000203ac11f0856016402980db01ce19e2033c04b000201fc45f80d700b204cc30680e707620662007c001076201fc02c800e8097000403f80590762012c007c86d01ce003c426404b8002020c0248b4b0a8a2dd41d8807f00b2039c001828b02ae101c030802300960dc40268659050a0ef411b844d13c2073c15d808f01fa293c10a810305d2063c18a80670b5a1694322808d0122024c42a807515f20254343869d0cda1ad435c878b09720fcc247860101da17ca04ac3f50d4a05cc34440938d0a1aa40b9869e80eb21544b1807512c102461d88091004223f2048c6a90d5a1a7c355869b0afa0b62047c0010006008c041804907620164073815705be046409b806701f616b400d809d013619145bb8867046e0824226808d0ce619dc1108854811b000c27c879106ae01d624384b90941012e000805902ae2dd40638ad916dd01260008253000201d403f808302ae2794145805900fa1964455801b003a012c0248b6f05be0b8c4dc8a1b026e08d414c8b75113e11bc16983650bb226ba045c6930d0205cc347408381060002044c34f13990016113800480ef089430c4013802605a403b817702f21a0a021c11f0085021e11c81d904d502161a3859b01a62bb2040c381000501be50d8305017101b626188d48023040400d89e0801f10ac008800e80b30204000405781020214062403b83b610c201ac4e70a7500a602c85810aea1cc2001c0c500ae20ac4038003006a20b4112822b00dd000e41288070076209c21180891026041c09e83f1010e00d441680c5140a27b42a28819005601b42d2898b0bee03cc20882d7072600a441186510005022641580870076) (ReplayFast.packedGroup 6 0x1ec4fb40018002038400140018006019406480090002016404280070ac2034c008808d008e2a542c2830701f204ca008c003000e0004008830d05fe033a004c0070ac200bc033802909e2147c29d84f3002a034c00080030012161200ac0070ac20c3c1968115002d00462bd8009862a0c1c0674001800e002418283130206016403380030ac200bc014800101c2007c00c84f1016e03a2004c05900ce000c0038561005e00a406782df01c20c042788103020a2d740004003810a158400a8029000e1de401780030022002400d846b003a023c10f83be803b1584003877900b2149403280b311721c8c5d1807312f9006e2b0800709ce26cc28882d300ca02cc45c872b01c600fa00ac0290ac2001c3bc8003001212045a980350a4200540688462802b001c2b08b53005e023c0038561053a198a009c059026604143784009800e006c001801100b200540098b5300b2048c00482cd05a6012200dc0290006004402c801500260a9c22f8095018100562b0850109fa03940328483117202cc1ed4013800e158433180070026158402c82790029004e008801b003a009417880590ac2004a014c0070ac2133a012c1d1000d006e03380590ac202c40038561002a28f401a401580220bc2009c08304ee01f2008c0070ac2147c199877513fe001c2b0816300b211ec15680f300ca005400d851f0eea163c008800300260c4c18a802f09e202dc082857a80271584003847b0562058c07984ff05660ab4152801d01d5000e00385610026058c23d80f305620a9405380028027004c01282d105e1009604280a70382070c0038211060a085a009c5610592004c04e80a70109004e00382ff061a0b2402b80a70382070c107400780b2158400380e5013a031c00982c90232026404280c3014d001e02c8085002607542b0809308ea01e404a8065004a00a4261800711fa0d240274007810a004c0498079012a019402c80250052130c081802d16da213414f80068053240c47c811f12c100960428013012601e404a806505a207540258025005204e402884bd12ea11dc08e405180ca2db44b04025810a004c049807900ca075402583490ac211d401680250986013e3b48765092601b4436404b810a019402c8561109a1c1c48189e900fe16b456a8639046e12b447e8b3b120900b60168059108204d409286e90dde15f4375404785620a94053402d805a048c0098561010a0354049833300f20324256402d80b202440098561010a024c03385ef09fe0b4403c802d01f6293a016c2b1038612b42ae401380b2004c0498047010a158408c801301ba012c01680628097004c0258055009e15dc2b2872e809f004c26e404b80961b1c2b586c2809715dc2b286c4808f02140098561065a0454023803f00960154009871f0aee1c72025c0a10d71011e00980470b0615f439680550d85011e00981010af21c9c02a86bc805b0154035402991f2258408f80508027158402c802900260b340628277064e01f400e8216802715840098029012217bc06f8556805301640098075010a158403880470052104c04784b3009e00b2023c2cd010500a60148084802701640428561021e004c038804a805300a402a80468097028c02c8085001201260328349085e00b2009c56100b2043c042808b0172004c1998109011e025c02480b500961ce406a40b580b20214004804f86920192024c085005a02d4086804e8027158402c810f010a032402480df023604744c2801d05a608441818013001104262ac84db099a105c4fe85128173158402c810f0211022e15280b90cea01f400d80150115043e08c82cd021e03140418513083605041e0410980b2021401481090835030e0cd823301d5024604880c2821b0154351404f809e1c6a05ac05900ca130c25e8903085a2602059c065098a12f44b8408b856602cc04580b50041042602a8097008d024627a809082031afc02a872881ff1a8c02a8712818b0b340624075885201d2004c84d0502234c47e8a9700121bfa07bc4cb09aa14ea074c10301fd039615582b50189030e06180910b0215d43c940e38aea1c4a061c0910ed6159c3b440bf844a217a05dc453012902b61478084815723a4508896a815302fc23840a18aee1ada038c0bf0115003e007800480cf019c042805905460abc23884d30fba1ef406d8aba80cf016404285c705460abc238810d011e137c03880670fe21fb425c80f680e30164038409985460ab406240978186022e169847080ff016403284c3120d01e623c81c705a202a2027c7130b021ca201fc80f0d6900b635080550e21009e03c8167007e0284045803f0206059c032834110c20d2443b802d010a036c02787a5012e1e840428385011e02544388459013201fc0988a51077e009c2868b2109a21f545a8408b90da059c016808501b6013c1c2886f007e01e44388103024202840768861012e21d404c839901ea04ec09c862b0bae060a03cc90f010900fe042828f10de21b4042803f1086243c03c80ed073221d201fc86f10da021406d890f01da21d401f839901ea023c09c83b5138d01e606d890f027a271c1da808e807f08dc0b3886f10ea21b40168065010a036c02780790baa19141c0886b012a00fc439407980f602145188b1310c1013e2e18084805b10ac213887a800b021402780d5009e)) (q (ReplayFast.packedGroup 5 0x5419d8017136100460048085002a001c19d8011004e1e9400c8017121d00660568011801202140098007008604e41c280110032259c09e8b1311c900660038085151a0e14008833b002a10ac2d586210026002439c88e511ea1494544804302720e044aa80f5009a174c05e806501b6035c28a8319003222e4020805d040e1a3200cc0ef12e2019c4b7803101ea019403b843902820a54066805e8023001c0428a8d070a16ac31085d30b5a19142f2804302720e0405e80230856019400480db002a004c033833b003200e448d8957044a006c4a9873911be23d455885250a5e035c2ca850d0a8a15342a8811712b208dc25c801100ed006e08f8193027a0e9c59088de803300540038085151a16ac2e985ad0c8a17940218139070202f421580090026019c0b3833b002e03d40768237012a023c22684e90032006c09780aa8037019411284b900ee2cfc135843903aa076c0198485123e025c59c4019876a2a342d285f712d225d41e4873911cd00260428015000e0cec0018065068225041c08a8d0086047c49f85ad0272191407a8385046e25140768949012a11340048943167e251a004c09508b2023c4a380f10011005e04a8459011e02ec03383b90a6e002200ac00110ee00040038013002a041c19e8341068e027c4b287f90fea249c08f821d14aa00ac2d685a90bba168c04280db03b606a4037800b006e0a4c0d34015802a0004040895a802b02540098007025a02bc003812b0259004e00a801300420292009c007010a004c00a8017003203b404a844d00360194112802300d216b432281670042010c029813901ea08dc00e88c7129a25aa00ec3b100ca12e459f80450d55006e00c8013011e03b40328015044a001c042802300d216ac00b85d30682059c419894112c612e41d880530d5619f434a802114ce04cc18184e909ed00660428527010a26c400a8085070200844a68952802f021406d8006802b001c0108026802702141c2887112be230c0108126800f01640034011810e121c51c84a104d60e5401d4007909a0214032833b0e0e27a42d685a50c7219142fb80070966000448388fd011e025422680ed08b224144818ab50a4a002447f841f07322cfc11b813a8013019c1de89ce800f199c0424005920e00060038561000210d2001c005004d000600082330002001c2b0800309e60022001c011000600040038561153a2ae4170812b006a00545608012802b001c2b0816301e611ea008c001000e1584277800985c214ea001c0290ac2001c07b802f00020c24186806700b2027408c8003001204fc2224009953a06cc427807c8007001c17f830d0002) (ReplayFast.packedGroup 4 0x850006000402c84b3003a243c001c0650012000c00580ed00b221341128905000e0012005c00b00060164480400b8006002401080e68007002400585d10b4e197c1478009001617442d3865f0005002e0058001003a000e5d680030019002e0078001002a042c005400f803a0002005c027001e1382001c09508b2023c013800b0005001e00484b9012a1164047865f00ee16b421c85e50022004c0ea823700b603d405480190656001a000c38112a2000403280fd001221b4010865f044a257c2d680ed017618e42f28059012a023c4b188fd08b212e455a8077002e00440098525087224740ea823700b6121407a801b012e007c088813501b6026a003c00701fd008600380be803f019c065401d800e00f200dc067026100660338b1c802f001c5774015800e28ca000c00112c9004e003826c8023001c137400d800221da005c067077a022400b4009801201644814009800e21cc01e8960800f00241748007010a036c009809f00ca0d1c008801512ba0e044a880190002019448e81db10da0874011806112c22a4c0f185ad0b4a16a45d186390bba168c07681a912c6002c0068ab5034e0fbc29a4019802202141c089510012004c1c280d912bd0056008808506da004400480850fc2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16658 : (runProg 6 (evenMask 217) (s16658,get4 s16658 0) p16658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h85 h98 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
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
  have u112 := (R u104 (R u102 (R u72 Z2052 72) 102) 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s16658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6702 u118 118),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1038,(R Z2353 u38 38),Z3594⟩,⟨⟨(R u104 (R u72 Z388 72) 104),(R Z7029 u70 70),(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,(R u57 (R u27 Z1269 27) 57),(R (R Z2696 u100 100) u120 120),Z4922⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z7449 u34 34) u98 98),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1533,(R u121 (R u91 Z3040 91) 121),(R Z5179 u120 120)⟩,⟨⟨(R Z801 u8 8),(R (R Z7840 u110 110) u118 118),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u44 (R u36 Z1827 36) 44),Z3280,(R (R Z5847 u112 112) u120 120)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z6833 u110 110),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1109,Z2438,Z3746⟩,⟨⟨Z481,(R Z7182 u110 110),Z481,Z481⟩,(R u27 Z1377 27),Z2828,(R Z5005 u112 112)⟩,⟨⟨Z687,(R (R Z7527 u34 34) u98 98),Z687,Z687⟩,(R u27 Z1565 27),(R u121 Z3138 121),(R Z5402 u112 112)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2093 121),Z3341,(R (R (R Z6062 u34 34) u70 70) u98 98)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6921 u70 70),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1175 85),Z2571,Z3822⟩,⟨⟨(R u91 Z546 91),(R (R Z7252 u34 34) u98 98),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u27 Z1399 27),Z2872,(R Z5053 u120 120)⟩,⟨⟨Z732,(R (R (R Z7691 u34 34) u98 98) u110 110),Z732,Z732⟩,Z1620,(R (R Z3209 u110 110) u118 118),(R Z5491 u112 112)⟩,⟨(R u91 Z964 91),(R Z2220 u108 108),Z3415,(R (R Z6312 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R (R Z6982 u34 34) u70 70) u98 98),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1212,Z2644,Z3879⟩,⟨⟨Z593,(R (R (R Z7356 u34 34) u98 98) u110 110),Z593,Z593⟩,(R u85 Z1482 85),(R u121 Z2945 121),(R Z5108 u112 112)⟩,⟨⟨Z773,(R (R (R (R Z7756 u34 34) u98 98) u110 110) u118 118),Z773,Z773⟩,Z1654,Z3264,(R Z5736 u112 112)⟩,⟨Z1008,(R u44 Z2242 44),Z3545,(R (R (R Z6548 u34 34) u98 98) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6738 u34 34) u98 98),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1070 85),Z2398,Z3614⟩,⟨⟨(R u104 (R u72 Z399 72) 104),(R (R Z7072 u34 34) u98 98),(R u104 (R u72 Z399 72) 104),(R u104 (R u72 Z399 72) 104)⟩,(R u121 (R u91 Z1295 91) 121),(R u37 Z2706 37),Z4935⟩,⟨⟨Z674,(R Z7474 u110 110),Z674,Z674⟩,Z1539,Z3089,(R Z5261 u112 112)⟩,⟨Z809,(R u37 Z1879 37),Z3284,(R Z5851 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6844 u34 34) u98 98),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1113,(R u44 Z2447 44),Z3756⟩,⟨⟨Z496,(R (R Z7192 u34 34) u98 98),Z496,Z496⟩,(R u91 Z1381 91),Z2832,(R Z5022 u112 112)⟩,⟨⟨Z691,(R Z7555 u110 110),Z691,Z691⟩,(R u91 Z1584 91),Z3172,(R Z5413 u120 120)⟩,⟨Z905,(R u44 Z2118 44),Z3375,(R (R Z6130 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6930 u70 70),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1183,(R (R Z2592 u98 98) u118 118),Z3826⟩,⟨⟨(R u91 Z555 91),(R (R Z7256 u34 34) u98 98),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1425 91),(R u57 Z2929 57),Z5062⟩,⟨⟨Z752,(R (R Z7695 u34 34) u98 98),Z752,Z752⟩,Z1626,Z3234,(R (R Z5568 u112 112) u120 120)⟩,⟨(R u91 Z973 91),(R u44 Z2227 44),Z3443,(R (R Z6454 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z6990 u70 70),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R Z1222 u8 8),(R u36 Z2659 36),Z3886⟩,⟨⟨(R Z614 u108 108),(R (R Z7360 u34 34) u98 98),(R Z614 u108 108),(R Z614 u108 108)⟩,Z1500,(R u121 Z2974 121),(R Z5141 u112 112)⟩,⟨⟨Z778,(R (R (R Z7760 u34 34) u98 98) u118 118),Z778,Z778⟩,Z1658,Z3268,(R Z5748 u120 120)⟩,⟨Z1019,(R u37 Z2281 37),Z3563,(R (R Z6554 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6762,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R u85 (R Z1091 u69 69) 85) u117 117),Z2406,Z3661⟩,⟨⟨(R u1 Z411 1),(R (R (R Z7131 u34 34) u98 98) u110 110),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1329,Z2764,Z4957⟩,⟨⟨Z679,(R (R Z7502 u34 34) u98 98),Z679,Z679⟩,Z1543,Z3100,(R Z5366 u112 112)⟩,⟨(R u72 Z820 72),(R (R u37 Z1888 37) u38 38),Z3297,(R Z5870 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z6891 u34 34) u70 70) u98 98),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1123 85),(R u57 Z2490 57),Z3786⟩,⟨⟨Z507,(R (R Z7205 u34 34) u98 98),Z507,Z507⟩,(R u91 Z1387 91),(R (R Z2857 u103 103) u120 120),(R Z5029 u112 112)⟩,⟨⟨Z709,(R (R Z7643 u34 34) u98 98),Z709,Z709⟩,(R u91 Z1591 91),Z3178,Z5417⟩,⟨Z930,(R (R (R Z2165 u98 98) u108 108) u110 110),Z3382,Z6226⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6944 u70 70),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1189 85),Z2621,Z3837⟩,⟨⟨Z565,Z7296,Z565,Z565⟩,(R u91 Z1429 91),(R u121 Z2933 121),Z5079⟩,⟨⟨Z761,(R (R (R Z7735 u34 34) u98 98) u110 110),Z761,Z761⟩,Z1641,Z3247,(R Z5673 u112 112)⟩,⟨(R u91 Z982 91),(R u44 (R u36 Z2234 36) 44),Z3470,(R (R Z6495 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R (R Z6997 u34 34) u70 70) u98 98),(R Z321 u8 8),(R Z321 u8 8)⟩,Z1228,(R u36 Z2666 36),Z4904⟩,⟨⟨Z640,(R (R Z7424 u34 34) u98 98),Z640,Z640⟩,Z1513,(R u121 Z2978 121),Z5147⟩,⟨⟨Z784,(R (R Z7764 u34 34) u98 98),Z784,Z784⟩,Z1765,Z3272,Z5752⟩,⟨Z1028,(R u37 Z2291 37),Z3574,(R (R Z6562 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6796 u34 34) u98 98),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1095,(R (R (R Z2432 u103 103) u109 109) u112 112),Z3727⟩,⟨⟨(R u65 Z441 65),(R (R Z7135 u34 34) u98 98),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1347,(R Z2778 u38 38),Z4970⟩,⟨⟨Z683,Z7520,Z683,Z683⟩,Z1552,(R u57 Z3106 57),(R Z5383 u112 112)⟩,⟨(R u65 Z859 65),(R u37 Z1972 37),(R (R Z3316 u112 112) u120 120),(R (R Z5991 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z6907 u34 34) u70 70) u98 98),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1155,Z2541,Z3816⟩,⟨⟨Z511,(R Z7242 u110 110),Z511,Z511⟩,(R u91 Z1393 91),Z2863,(R Z5040 u112 112)⟩,⟨⟨Z724,(R (R (R Z7649 u34 34) u98 98) u118 118),Z724,Z724⟩,(R u91 Z1598 91),Z3197,(R Z5474 u112 112)⟩,⟨Z934,Z2207,Z3390,(R (R Z6255 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z6956 u70 70) u118 118),(R u72 Z172 72),(R u72 Z172 72)⟩,Z1205,Z2630,Z3866⟩,⟨⟨(R u44 Z580 44),(R (R Z7333 u34 34) u98 98),(R u44 Z580 44),(R u44 Z580 44)⟩,(R Z1469 u21 21),(R u121 Z2939 121),Z5093⟩,⟨⟨Z766,(R (R Z7739 u34 34) u98 98),Z766,Z766⟩,Z1648,Z3259,(R Z5725 u112 112)⟩,⟨Z995,(R u44 (R u36 Z2238 36) 44),Z3489,(R (R Z6536 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u72 Z332 72),(R (R Z7006 u70 70) u118 118),(R u72 Z332 72),(R u72 Z332 72)⟩,(R u72 Z1241 72),Z2682,(R Z4914 u112 112)⟩,⟨⟨(R Z665 u69 69),Z7442,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1524,(R u57 (R u27 Z3012 27) 57),(R Z5172 u112 112)⟩,⟨⟨Z793,(R (R Z7768 u34 34) u98 98),Z793,Z793⟩,(R (R (R Z1813 u97 97) u100 100) u103 103),Z3276,(R Z5799 u112 112)⟩,⟨Z1033,Z2345,Z3579,(R (R Z6567 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6704 u118 118),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1040,(R Z2354 u38 38),Z3596⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R (R Z7034 u70 70) u118 118),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,(R u57 (R u27 Z1270 27) 57),(R (R Z2698 u100 100) u120 120),Z4926⟩,⟨⟨Z671,(R (R (R Z7450 u34 34) u98 98) u118 118),Z671,Z671⟩,Z1534,(R u121 (R u91 Z3041 91) 121),(R Z5187 u120 120)⟩,⟨(R Z802 u8 8),(R u36 Z1828 36),Z3281,(R (R Z5848 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6839 u34 34) u98 98),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1110,Z2439,Z3747⟩,⟨⟨Z482,Z7186,Z482,Z482⟩,(R u91 Z1378 91),Z2829,(R Z5008 u120 120)⟩,⟨⟨Z688,(R (R (R Z7528 u34 34) u98 98) u118 118),Z688,Z688⟩,(R u27 Z1566 27),(R u121 Z3144 121),(R Z5404 u120 120)⟩,⟨Z883,(R u121 Z2106 121),Z3353,(R (R (R Z6063 u34 34) u70 70) u98 98)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z6922 u34 34) u70 70) u98 98),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1176 85),Z2582,Z3823⟩,⟨⟨(R u91 Z548 91),(R (R Z7253 u34 34) u98 98),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u27 Z1400 27),Z2874,Z5054⟩,⟨⟨Z733,(R (R Z7692 u34 34) u98 98),Z733,Z733⟩,Z1621,(R (R Z3210 u110 110) u118 118),(R Z5492 u112 112)⟩,⟨(R u91 Z967 91),(R Z2221 u108 108),Z3417,(R (R Z6361 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6983 u70 70),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1214,Z2646,Z3880⟩,⟨⟨Z603,(R (R Z7357 u34 34) u98 98),Z603,Z603⟩,(R u85 Z1487 85),(R u57 Z2953 57),(R Z5111 u120 120)⟩,⟨⟨Z774,(R (R (R Z7757 u34 34) u98 98) u110 110),Z774,Z774⟩,Z1655,Z3265,(R Z5737 u112 112)⟩,⟨Z1011,(R u44 (R u36 Z2243 36) 44),Z3546,(R (R Z6549 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6754 u34 34) u98 98),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1073 85),Z2403,Z3615⟩,⟨⟨(R u72 (R Z400 u70 70) 72),(R (R Z7108 u34 34) u98 98),(R u72 (R Z400 u70 70) 72),(R u72 (R Z400 u70 70) 72)⟩,(R u121 (R u91 Z1296 91) 121),(R u37 Z2708 37),Z4943⟩,⟨⟨Z675,(R (R Z7476 u110 110) u118 118),Z675,Z675⟩,Z1540,Z3093,(R (R Z5294 u112 112) u120 120)⟩,⟨(R u72 Z811 72),(R u37 Z1880 37),Z3285,(R Z5852 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z6845 u34 34) u98 98) u118 118),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1114,(R u44 Z2448 44),Z3757⟩,⟨⟨Z497,(R Z7196 u110 110),Z497,Z497⟩,(R u91 Z1382 91),(R (R (R Z2853 u103 103) u117 117) u120 120),(R Z5025 u120 120)⟩,⟨⟨Z698,(R Z7564 u118 118),Z698,Z698⟩,(R u91 Z1585 91),Z3173,(R Z5414 u120 120)⟩,⟨Z906,(R u44 Z2129 44),Z3376,(R (R Z6131 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6935 u70 70),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1186 85),(R (R Z2593 u98 98) u118 118),Z3827⟩,⟨⟨(R u91 Z557 91),(R Z7281 u110 110),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1426 91),(R u121 Z2930 121),(R Z5066 u112 112)⟩,⟨⟨Z754,(R (R Z7696 u34 34) u98 98),Z754,Z754⟩,Z1628,Z3239,(R Z5601 u112 112)⟩,⟨(R u91 Z977 91),(R u44 (R u36 Z2228 36) 44),Z3446,(R (R Z6455 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R (R Z6992 u34 34) u70 70) u98 98),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R Z1224 u8 8),(R u36 Z2661 36),Z3891⟩,⟨⟨(R Z616 u108 108),(R (R Z7361 u34 34) u98 98),(R Z616 u108 108),(R Z616 u108 108)⟩,Z1501,(R u121 Z2975 121),(R Z5144 u120 120)⟩,⟨⟨Z780,(R (R Z7761 u34 34) u98 98),Z780,Z780⟩,(R u37 (R u1 Z1672 1) 37),Z3269,(R Z5749 u120 120)⟩,⟨Z1022,(R u37 Z2284 37),Z3564,(R (R Z6555 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6769 u34 34) u98 98),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R u85 (R Z1092 u69 69) 85) u117 117),Z2427,Z3663⟩,⟨⟨Z429,(R (R Z7132 u34 34) u98 98),Z429,Z429⟩,Z1330,Z2771,(R Z4959 u112 112)⟩,⟨⟨Z680,(R Z7509 u118 118),Z680,Z680⟩,Z1544,(R Z3101 u108 108),(R Z5369 u120 120)⟩,⟨(R Z826 u112 112),(R u37 Z1969 37),(R (R Z3311 u112 112) u120 120),(R Z5871 u120 120)⟩⟩,⟨⟨⟨Z88,(R Z6901 u70 70),Z88,Z88⟩,(R u85 Z1126 85),(R u121 Z2516 121),Z3789⟩,⟨⟨Z508,(R Z7209 u110 110),Z508,Z508⟩,(R u91 Z1388 91),(R (R Z2858 u103 103) u117 117),(R Z5036 u112 112)⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R (R Z7646 u34 34) u98 98) u110 110),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,(R u91 Z1592 91),Z3180,(R Z5436 u112 112)⟩,⟨Z931,(R (R (R Z2169 u98 98) u108 108) u110 110),Z3384,Z6228⟩⟩,⟨⟨⟨Z141,(R Z6947 u70 70),Z141,Z141⟩,(R u85 Z1190 85),Z2623,Z3841⟩,⟨⟨Z570,(R (R Z7297 u34 34) u98 98),Z570,Z570⟩,(R u91 Z1430 91),(R u121 Z2934 121),(R Z5081 u112 112)⟩,⟨⟨Z763,(R (R Z7736 u34 34) u98 98),Z763,Z763⟩,Z1642,Z3251,(R Z5718 u112 112)⟩,⟨Z985,(R u44 Z2235 44),Z3472,(R (R Z6533 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R (R (R Z6998 u34 34) u70 70) u98 98) u118 118),(R Z322 u8 8),(R Z322 u8 8)⟩,Z1232,(R u36 Z2667 36),Z4906⟩,⟨⟨Z642,(R (R Z7434 u34 34) u98 98),Z642,Z642⟩,Z1515,(R u121 Z2979 121),(R Z5158 u112 112)⟩,⟨⟨Z787,(R (R Z7765 u34 34) u98 98),Z787,Z787⟩,Z1791,Z3273,(R Z5789 u112 112)⟩,⟨Z1029,Z2335,Z3575,(R (R Z6564 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6804,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1106,(R (R Z2433 u103 103) u112 112),Z3742⟩,⟨⟨(R u65 Z443 65),(R (R Z7136 u34 34) u98 98),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1348,(R Z2779 u38 38),Z4993⟩,⟨⟨Z684,(R (R Z7522 u34 34) u98 98),Z684,Z684⟩,(R u27 Z1554 27),(R u57 Z3112 57),(R (R Z5399 u112 112) u120 120)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1973 37),Z3317,(R (R Z5992 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6911 u70 70) u110 110),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1158,Z2548,Z3817⟩,⟨⟨(R u27 Z518 27),Z7246,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1394,Z2866,(R Z5041 u112 112)⟩,⟨⟨Z726,(R (R Z7650 u34 34) u98 98),Z726,Z726⟩,Z1606,(R (R Z3205 u110 110) u118 118),Z5478⟩,⟨Z935,Z2211,Z3410,(R (R Z6309 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z6971 u70 70),(R u72 Z173 72),(R u72 Z173 72)⟩,Z1206,Z2632,Z3868⟩,⟨⟨(R u44 Z583 44),(R (R Z7343 u34 34) u98 98),(R u44 Z583 44),(R u44 Z583 44)⟩,Z1470,(R u121 Z2940 121),(R Z5095 u112 112)⟩,⟨⟨Z770,(R (R Z7740 u34 34) u98 98),Z770,Z770⟩,Z1650,Z3260,Z5729⟩,⟨Z1001,(R u44 Z2239 44),Z3491,(R (R (R Z6545 u34 34) u98 98) u110 110)⟩⟩,⟨⟨⟨(R u72 Z334 72),(R (R Z7022 u70 70) u110 110),(R u72 Z334 72),(R u72 Z334 72)⟩,(R Z1249 u120 120),Z2688,Z4915⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z7444 u34 34) u98 98),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1525,(R u57 (R u27 Z3014 27) 57),(R (R Z5174 u112 112) u120 120)⟩,⟨⟨Z796,(R Z7785 u110 110),Z796,Z796⟩,(R (R (R Z1814 u97 97) u100 100) u103 103),Z3277,(R Z5801 u112 112)⟩,⟨Z1035,Z2348,Z3589,(R Z6580 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6714 u70 70),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1041,(R Z2355 u38 38),Z3603⟩,⟨⟨(R u104 (R u72 Z397 72) 104),(R (R Z7043 u34 34) u98 98),(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,(R u121 (R u91 Z1284 91) 121),(R (R Z2699 u100 100) u120 120),Z4928⟩,⟨⟨Z672,(R (R Z7451 u34 34) u98 98),Z672,Z672⟩,Z1535,Z3052,(R Z5188 u120 120)⟩,⟨(R Z803 u8 8),(R u44 (R u36 Z1838 36) 44),Z3282,(R (R Z5849 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z6842 u34 34) u98 98) u110 110),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1111,(R u44 Z2441 44),Z3749⟩,⟨⟨Z485,Z7190,Z485,Z485⟩,(R u91 Z1379 91),Z2830,Z5010⟩,⟨⟨Z689,(R (R Z7529 u34 34) u98 98),Z689,Z689⟩,(R u27 Z1572 27),Z3158,Z5405⟩,⟨Z898,(R (R Z2112 u97 97) u109 109),Z3372,(R (R (R Z6064 u34 34) u70 70) u98 98)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6926 u70 70) u110 110),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1178 85),(R (R Z2588 u98 98) u118 118),Z3824⟩,⟨⟨(R u91 Z550 91),(R (R (R Z7254 u34 34) u98 98) u118 118),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1421 91),Z2877,Z5055⟩,⟨⟨Z739,(R (R Z7693 u34 34) u98 98),Z739,Z739⟩,Z1622,Z3211,Z5533⟩,⟨(R u91 Z970 91),(R u44 Z2224 44),Z3420,(R (R Z6363 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z6986 u70 70) u110 110),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1216,Z2647,Z3881⟩,⟨⟨Z605,(R (R Z7358 u34 34) u98 98),Z605,Z605⟩,(R u85 Z1493 85),(R u57 Z2955 57),Z5139⟩,⟨⟨Z775,(R (R (R Z7758 u34 34) u98 98) u110 110),Z775,Z775⟩,Z1656,Z3266,(R Z5739 u120 120)⟩,⟨Z1016,(R u44 Z2246 44),Z3550,(R (R Z6551 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z6758 u110 110),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1079 85),Z2404,Z3620⟩,⟨⟨Z406,(R (R Z7118 u34 34) u98 98),Z406,Z406⟩,Z1307,(R u37 Z2714 37),(R Z4945 u112 112)⟩,⟨⟨Z676,(R Z7477 u110 110),Z676,Z676⟩,Z1541,Z3096,(R Z5320 u112 112)⟩,⟨(R u72 Z814 72),(R u37 Z1882 37),Z3291,(R Z5857 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6846 u34 34) u98 98),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1115,Z2451,Z3763⟩,⟨⟨Z503,(R Z7199 u118 118),Z503,Z503⟩,(R u91 Z1383 91),(R (R (R Z2855 u103 103) u117 117) u120 120),Z5027⟩,⟨⟨Z700,(R (R Z7633 u34 34) u98 98),Z700,Z700⟩,(R u91 Z1586 91),Z3174,Z5415⟩,⟨Z908,(R u44 Z2130 44),Z3378,(R (R Z6132 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z6936 u34 34) u70 70) u98 98),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1187 85),Z2594,Z3830⟩,⟨⟨(R u91 Z558 91),(R Z7290 u118 118),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1427 91),(R u121 Z2931 121),Z5074⟩,⟨⟨Z757,(R (R Z7720 u110 110) u118 118),Z757,Z757⟩,Z1629,Z3245,(R (R Z5634 u112 112) u120 120)⟩,⟨(R u91 Z979 91),(R u44 (R u36 Z2231 36) 44),Z3465,(R (R Z6456 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R (R (R Z6995 u34 34) u70 70) u98 98) u110 110),(R Z272 u38 38),(R Z272 u38 38)⟩,(R Z1225 u8 8),(R u36 Z2663 36),(R Z4095 u112 112)⟩,⟨⟨(R Z617 u108 108),Z7390,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1504,(R u121 Z2976 121),Z5145⟩,⟨⟨Z781,(R (R Z7762 u34 34) u98 98),Z781,Z781⟩,(R u37 (R u1 Z1677 1) 37),Z3270,Z5750⟩,⟨Z1025,(R u37 Z2285 37),Z3570,(R (R (R Z6558 u34 34) u98 98) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6783 u34 34) u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R (R Z2429 u103 103) u109 109) u112 112),Z3670⟩,⟨⟨(R u65 Z434 65),(R (R Z7133 u34 34) u98 98),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1344,(R Z2776 u38 38),(R Z4962 u120 120)⟩,⟨⟨Z681,(R (R Z7512 u34 34) u98 98),Z681,Z681⟩,Z1546,(R Z3102 u108 108),Z5371⟩,⟨Z830,(R u37 Z1970 37),(R (R Z3314 u112 112) u120 120),(R (R Z5989 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6902 u70 70),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1147 u70 70) u118 118),(R u121 Z2529 121),Z3810⟩,⟨⟨Z509,(R (R Z7228 u34 34) u98 98),Z509,Z509⟩,(R u91 Z1389 91),Z2860,(R (R Z5038 u112 112) u120 120)⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z7647 u34 34) u98 98),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,(R u91 Z1596 91),Z3181,(R Z5457 u112 112)⟩,⟨Z932,Z2170,Z3386,(R (R Z6253 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z6948 u70 70),(R u36 Z161 36),(R u36 Z161 36)⟩,Z1199,Z2626,Z3854⟩,⟨⟨(R u44 Z574 44),(R Z7301 u110 110),(R u44 Z574 44),(R u44 Z574 44)⟩,Z1446,(R u121 Z2935 121),Z5082⟩,⟨⟨Z764,(R (R Z7737 u34 34) u98 98),Z764,Z764⟩,Z1645,Z3257,(R Z5721 u120 120)⟩,⟨Z989,(R u44 Z2236 44),Z3473,(R (R Z6534 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R (R Z6999 u34 34) u70 70) u98 98),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u72 Z1233 72),Z2675,Z4910⟩,⟨⟨Z643,(R Z7438 u110 110),Z643,Z643⟩,Z1518,(R u121 Z2980 121),(R Z5161 u120 120)⟩,⟨⟨Z789,(R (R (R Z7766 u34 34) u98 98) u118 118),Z789,Z789⟩,Z1811,Z3274,Z5793⟩,⟨Z1030,Z2341,Z3577,(R (R Z6565 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6819 u34 34) u98 98),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1107,(R (R Z2434 u103 103) u109 109),Z3743⟩,⟨⟨(R u65 Z450 65),Z7173,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1350,Z2806,(R Z4995 u112 112)⟩,⟨⟨Z685,(R (R (R Z7525 u34 34) u98 98) u110 110),Z685,Z685⟩,(R u27 Z1559 27),(R u57 Z3118 57),(R Z5400 u112 112)⟩,⟨(R u65 Z866 65),(R u37 Z1974 37),Z3331,Z6014⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6915 u70 70),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1167,Z2554,Z3818⟩,⟨⟨(R u91 Z541 91),(R (R Z7248 u34 34) u98 98),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u27 Z1395 27),Z2868,(R Z5051 u120 120)⟩,⟨⟨Z728,(R (R Z7651 u34 34) u98 98),Z728,Z728⟩,Z1614,(R Z3207 u110 110),(R Z5488 u112 112)⟩,⟨(R u27 Z941 27),Z2214,Z3412,(R (R Z6310 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R (R Z6972 u34 34) u70 70) u98 98),(R u72 Z184 72),(R u72 Z184 72)⟩,Z1208,Z2639,Z3873⟩,⟨⟨(R u44 Z585 44),(R Z7347 u110 110),(R u44 Z585 44),(R u44 Z585 44)⟩,(R u85 Z1475 85),(R u121 Z2942 121),Z5104⟩,⟨⟨Z771,(R (R (R Z7754 u34 34) u98 98) u110 110),Z771,Z771⟩,Z1651,Z3262,(R (R Z5734 u112 112) u120 120)⟩,⟨Z1002,(R u44 (R u36 Z2240 36) 44),Z3495,(R (R (R Z6546 u34 34) u98 98) u110 110)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z7025 u70 70) u110 110),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,(R u57 (R u27 Z1258 27) 57),(R (R Z2694 u100 100) u120 120),(R Z4917 u120 120)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R (R Z7447 u34 34) u98 98) u110 110),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1529,(R u121 (R u91 Z3029 91) 121),(R Z5175 u112 112)⟩,⟨⟨(R Z798 u8 8),(R Z7791 u118 118),(R Z798 u8 8),(R Z798 u8 8)⟩,(R (R Z1817 u97 97) u103 103),Z3278,(R (R Z5819 u112 112) u120 120)⟩,⟨Z1036,(R Z2350 u38 38),Z3591,(R Z6666 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z6721 u34 34) u70 70) u98 98),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1069 85),Z2382,Z3613⟩,⟨⟨(R u104 (R u72 Z398 72) 104),(R (R Z7058 u34 34) u98 98),(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,(R u121 (R u91 Z1293 91) 121),(R u37 Z2703 37),(R Z4930 u112 112)⟩,⟨⟨Z673,(R (R Z7452 u34 34) u98 98),Z673,Z673⟩,Z1536,(R u44 Z3069 44),Z5191⟩,⟨(R u72 Z808 72),(R u37 Z1878 37),Z3283,(R Z5850 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6843 u34 34) u98 98),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1112,(R u44 Z2442 44),Z3750⟩,⟨⟨Z486,Z7191,Z486,Z486⟩,(R u91 Z1380 91),Z2831,Z5011⟩,⟨⟨Z690,(R (R Z7530 u34 34) u98 98),Z690,Z690⟩,(R u91 Z1580 91),Z3166,(R Z5412 u120 120)⟩,⟨Z904,Z2117,Z3373,(R (R Z6129 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6928 u70 70),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1181,(R (R Z2590 u98 98) u118 118),Z3825⟩,⟨⟨(R u91 Z554 91),(R (R Z7255 u34 34) u98 98),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1424 91),(R Z2884 u40 40),Z5056⟩,⟨⟨Z747,(R (R (R Z7694 u34 34) u98 98) u118 118),Z747,Z747⟩,Z1623,Z3233,(R Z5552 u112 112)⟩,⟨(R u91 Z971 91),(R u44 (R u36 Z2225 36) 44),Z3441,(R (R Z6453 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z6989 u70 70) u118 118),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1219,Z2651,Z3883⟩,⟨⟨(R Z613 u108 108),(R (R (R Z7359 u34 34) u98 98) u118 118),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1496,(R u121 Z2973 121),Z5140⟩,⟨⟨Z777,(R (R Z7759 u34 34) u98 98),Z777,Z777⟩,Z1657,Z3267,(R Z5747 u120 120)⟩,⟨Z1018,(R u37 Z2278 37),Z3551,(R (R Z6553 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6761 u118 118),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 (R Z1089 u69 69) 85),Z2405,Z3642⟩,⟨⟨(R u1 Z408 1),(R (R Z7128 u34 34) u98 98),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1324,Z2755,Z4955⟩,⟨⟨Z678,Z7501,Z678,Z678⟩,Z1542,(R Z3099 u108 108),Z5364⟩,⟨(R u72 Z817 72),(R u37 Z1885 37),Z3294,(R Z5869 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6847 u34 34) u98 98),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1122 85),(R u44 Z2454 44),Z3776⟩,⟨⟨Z506,Z7200,Z506,Z506⟩,(R u91 Z1385 91),(R (R (R Z2856 u103 103) u117 117) u120 120),Z5028⟩,⟨⟨Z703,(R Z7640 u118 118),Z703,Z703⟩,(R u91 Z1590 91),Z3175,Z5416⟩,⟨Z909,(R (R (R Z2164 u98 98) u108 108) u110 110),Z3380,(R (R Z6196 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6940 u70 70) u110 110),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1188 85),Z2618,Z3835⟩,⟨⟨Z560,Z7292,Z560,Z560⟩,(R u91 Z1428 91),(R u121 Z2932 121),Z5077⟩,⟨⟨Z760,(R Z7721 u110 110),Z760,Z760⟩,Z1636,Z3246,(R Z5636 u112 112)⟩,⟨(R u91 Z980 91),(R u44 (R u36 Z2232 36) 44),Z3469,(R (R Z6493 u34 34) u98 98)⟩⟩,⟨⟨⟨Z300,(R (R (R Z6996 u34 34) u70 70) u98 98),Z300,Z300⟩,(R Z1227 u8 8),(R u36 Z2664 36),(R (R Z4659 u112 112) u120 120)⟩,⟨⟨Z618,(R (R Z7401 u34 34) u98 98),Z618,Z618⟩,Z1511,(R u121 Z2977 121),Z5146⟩,⟨⟨Z783,(R (R (R Z7763 u34 34) u98 98) u118 118),Z783,Z783⟩,(R u37 (R u1 Z1678 1) 37),Z3271,Z5751⟩,⟨Z1026,(R u37 Z2290 37),Z3572,(R (R (R Z6560 u34 34) u98 98) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6790 u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R (R Z2430 u103 103) u109 109) u112 112),Z3684⟩,⟨⟨(R u65 Z437 65),(R (R (R Z7134 u34 34) u98 98) u118 118),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1345,(R Z2777 u38 38),Z4963⟩,⟨⟨Z682,(R Z7519 u118 118),Z682,Z682⟩,Z1549,(R Z3103 u108 108),Z5372⟩,⟨(R u1 Z833 1),(R u37 Z1971 37),(R (R Z3315 u112 112) u120 120),(R (R Z5990 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6906 u70 70),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1148,(R (R Z2537 u97 97) u117 117),Z3811⟩,⟨⟨Z510,(R (R Z7238 u34 34) u98 98),Z510,Z510⟩,(R u91 Z1390 91),Z2861,(R Z5039 u112 112)⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R Z7648 u34 34) u98 98),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,(R u91 Z1597 91),Z3188,Z5462⟩,⟨Z933,(R u44 Z2175 44),Z3388,(R (R Z6254 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z6949 u34 34) u70 70) u98 98),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1201,Z2627,Z3861⟩,⟨⟨(R u44 Z578 44),(R (R Z7310 u34 34) u98 98),(R u44 Z578 44),(R u44 Z578 44)⟩,Z1447,(R u121 Z2937 121),(R Z5084 u120 120)⟩,⟨⟨Z765,(R (R (R Z7738 u34 34) u98 98) u118 118),Z765,Z765⟩,Z1647,Z3258,Z5722⟩,⟨Z992,(R u44 (R u36 Z2237 36) 44),Z3475,(R (R Z6535 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (R (R Z7000 u34 34) u70 70) u98 98),(R Z324 u8 8),(R Z324 u8 8)⟩,(R u72 Z1235 72),Z2677,Z4912⟩,⟨⟨Z647,(R Z7441 u118 118),Z647,Z647⟩,Z1521,(R u121 Z2982 121),(R Z5165 u112 112)⟩,⟨⟨Z790,(R (R (R Z7767 u34 34) u98 98) u118 118),Z790,Z790⟩,(R (R (R Z1812 u97 97) u100 100) u103 103),Z3275,(R (R Z5798 u112 112) u120 120)⟩,⟨Z1031,Z2342,Z3578,(R (R Z6566 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6829 u34 34) u98 98),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1108,(R u44 Z2436 44),Z3745⟩,⟨⟨Z459,(R (R Z7178 u34 34) u98 98),Z459,Z459⟩,Z1357,Z2813,Z5003⟩,⟨⟨Z686,(R (R Z7526 u34 34) u98 98),Z686,Z686⟩,(R u27 Z1560 27),(R u121 Z3132 121),(R Z5401 u112 112)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1983 u40 40),Z3339,(R (R (R Z6061 u34 34) u70 70) u98 98)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6917 u70 70),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1168,(R Z2565 u34 34),Z3820⟩,⟨⟨(R u91 Z544 91),(R (R (R Z7251 u34 34) u98 98) u110 110),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u27 Z1396 27),Z2870,(R Z5052 u120 120)⟩,⟨⟨Z729,(R (R Z7688 u34 34) u98 98),Z729,Z729⟩,Z1618,(R (R Z3208 u110 110) u118 118),(R (R Z5490 u112 112) u120 120)⟩,⟨(R u27 Z945 27),(R Z2219 u108 108),Z3413,(R (R Z6311 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z6979 u70 70) u118 118),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1210,Z2642,Z3875⟩,⟨⟨Z592,(R (R Z7353 u34 34) u98 98),Z592,Z592⟩,(R u85 Z1481 85),(R u121 Z2944 121),Z5106⟩,⟨⟨Z772,(R (R (R Z7755 u34 34) u98 98) u110 110),Z772,Z772⟩,Z1653,Z3263,(R Z5735 u112 112)⟩,⟨Z1003,(R u44 (R u36 Z2241 36) 44),Z3508,(R (R (R Z6547 u34 34) u98 98) u110 110)⟩⟩,⟨⟨⟨(R u104 (R u72 Z386 72) 104),(R (R Z7026 u70 70) u110 110),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,(R u57 (R u27 Z1267 27) 57),(R Z2695 u120 120),Z4919⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z7448 u34 34) u98 98),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1530,(R u121 (R u91 Z3038 91) 121),(R Z5177 u112 112)⟩,⟨⟨(R Z799 u8 8),(R Z7835 u110 110),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u44 (R u36 Z1826 36) 44),Z3279,(R (R Z5839 u112 112) u120 120)⟩,⟨Z1037,(R Z2351 u38 38),Z3593,(R Z6668 u110 110)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16658 ok16658)
