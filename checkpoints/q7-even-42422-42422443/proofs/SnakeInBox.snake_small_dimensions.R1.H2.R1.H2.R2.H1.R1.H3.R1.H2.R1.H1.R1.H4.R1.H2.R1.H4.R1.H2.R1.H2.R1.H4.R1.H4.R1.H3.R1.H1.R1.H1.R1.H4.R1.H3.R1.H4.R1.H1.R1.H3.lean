import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s9488 : Store4 := (node (node (node (node (node (lf 57349) (lf 3178785) (lf 57349) (lf 57349)) (node (lf 55528894308389) (lf 139646433362016) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222026805) (lf 96761050169356) (lf 35738222026805) (lf 35738222026805)) (node (lf 7449976939) (lf 6308724762) (lf 7449976939) (lf 7449976939))) (node (node (lf 1613957) (lf 3227975) (lf 1613957) (lf 1613957)) (node (lf 12483657890) (lf 74773099020296) (lf 12483657890) (lf 12483657890)) (node (lf 12953567408) (lf 7382548492) (lf 12953567408) (lf 12953567408)) (node (lf 70926084202605) (lf 1062946276331012144) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1206988890263601156) (lf 3473779) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 61026049777679) (lf 738665109706276872) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 90167335747598) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 7382745158) (lf 2040053) (lf 2040053))) (node (node (lf 10404368998033136959498) (lf 864785693971841068) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12416622757) (lf 6308347916) (lf 12416622757) (lf 12416622757)) (node (lf 8657838175) (lf 8590508046) (lf 8657838175) (lf 8657838175)) (lf 3227913))) (node (node (node (lf 1204359) (lf 3375401) (lf 1204359) (lf 1204359)) (node (lf 3154452519) (lf 16576937998) (lf 3154452519) (lf 3154452519)) (node (lf 12953575611) (lf 96764405612556) (lf 12953575611) (lf 12953575611)) (node (lf 62129722662957) (lf 6308806682) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 4764803079) (lf 3490133) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350157) (lf 738665108095483912) (lf 33538393350157) (lf 33538393350157)) (node (lf 55531042054213) (lf 8590704652) (lf 55531042054213) (lf 55531042054213)) (node (lf 2007251) (lf 107758448312380) (lf 2007251) (lf 2007251))) (node (node (lf 1215997190170861578) (lf 3219847) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 62125695688749) (lf 1062924286098374664) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 96764405612558) (lf 1761367) (lf 1761367)) (lf 2056379)) (node (node (lf 2080563215) (lf 95665028595758) (lf 2080563215) (lf 2080563215)) (node (lf 1515687) (lf 96760244682764) (lf 1515687) (lf 1515687)) (node (lf 55531981545509) (lf 129750962896910) (lf 55531981545509) (lf 55531981545509)) (lf 3260685))) (node (node (node (lf 872488965) (lf 3359031) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 1062939679999754276) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325179) (lf 7382466572) (lf 17114325179) (lf 17114325179)) (node (lf 15906668716) (lf 882795691481989156) (lf 15906668716) (lf 15906668716))) (node (node (lf 9740205143286557491204) (lf 3318163) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403915789) (lf 1062924286097997832) (lf 59926403915789) (lf 59926403915789)) (node (lf 1867973) (lf 96760244682766) (lf 1867973) (lf 1867973)) (node (lf 2007221) (lf 129749620408380) (lf 2007221) (lf 2007221))) (node (node (lf 10109185075051814371347) (lf 9371756724247253647390) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 11216124835161333678124) (lf 882780302345797640) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1753240) (lf 129749620326414) (lf 1753240) (lf 1753240)) (lf 17114808566)) (node (node (lf 1302678) (lf 105560633049152) (lf 1302678) (lf 1302678)) (node (lf 1368215) (lf 7382188044) (lf 1368215) (lf 1368215)) (node (lf 15906676933) (lf 90166262005786) (lf 15906676933) (lf 15906676933)) (lf 3211535))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 11342749833) (lf 74768535617544) (lf 11342749833) (lf 11342749833)) (node (lf 4362575921) (lf 107759522054156) (lf 4362575921) (lf 4362575921)) (node (lf 13503584177088541573222) (lf 96761721356336) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 106507) (lf 3309933) (lf 106507) (lf 106507)) (node (lf 15906218149) (lf 74771488522248) (lf 15906218149) (lf 15906218149)) (node (lf 12027736550504384708614) (lf 7382188046) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2040055) (lf 1062957271447486532) (lf 2040055) (lf 2040055))) (node (node (lf 14429642887) (lf 7084333445201925619756) (lf 14429642887) (lf 14429642887)) (node (lf 417811) (lf 74774173433864) (lf 417811) (lf 417811)) (node (lf 69825498701911) (lf 107759522054158) (lf 69825498701911) (lf 69825498701911)) (lf 3227907)) (node (node (lf 1335331) (lf 1026926275673751616) (lf 1335331) (lf 1335331)) (node (lf 16711622837) (lf 90166262005772) (lf 16711622837) (lf 16711622837)) (node (lf 16711999657) (lf 1062946276330831898) (lf 16711999657) (lf 16711999657)) (lf 3326223)))) (node (node (node (node (lf 155655) (lf 3211553) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 129749620252686) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1423172670715281452) (lf 882802288551657484) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 7449960547) (lf 107758448312346) (lf 7449960547) (lf 7449960547))) (node (node (lf 13221798021) (lf 3195211) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 1062924286097981448) (lf 1417261) (lf 1417261)) (node (lf 12953518256) (lf 8590508044) (lf 12953518256) (lf 12953518256)) (node (lf 62129856946225) (lf 96765613752368) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 147337511018506) (lf 3506547) (lf 147337511018506) (lf 147337511018506)) (node (lf 104465417232550) (lf 8707601867903835865096) (lf 104465417232550) (lf 104465417232550)) (node (lf 5704933395) (lf 90168543707150) (lf 5704933395) (lf 5704933395)) (node (lf 2039993) (lf 129750962896966) (lf 2039993) (lf 2039993))) (node (node (lf 10404369013426501148682) (lf 9371810775139363586092) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1098979476296319140) (lf 7382089740) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6913040483) (lf 129749620604942) (lf 6913040483) (lf 6913040483)) (lf 3178765))) (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 11745435815) (lf 4026949658) (lf 11745435815) (lf 11745435815)) (node (lf 12953575583) (lf 96765613572108) (lf 12953575583) (lf 12953575583)) (node (lf 1639371844329750572) (lf 129749620408346) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 4764852231) (lf 3408215) (lf 4764852231) (lf 4764852231)) (node (lf 59927477755949) (lf 74770817335304) (lf 59927477755949) (lf 59927477755949)) (node (lf 11953868501719538221060) (lf 129749754937356) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2056403) (lf 1062957271447273532) (lf 2056403) (lf 2056403))) (node (node (lf 1450121) (lf 3416479) (lf 1450121) (lf 1450121)) (node (lf 62125695672361) (lf 882780298453483528) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641470535) (lf 96765613572110) (lf 52232641470535) (lf 52232641470535)) (lf 17114816699)) (node (node (lf 4228112399) (lf 864790090944610356) (lf 4228112399) (lf 4228112399)) (node (lf 1515671) (lf 107756703137804) (lf 1515671) (lf 1515671)) (node (lf 59930162274341) (lf 8590835726) (lf 59930162274341) (lf 59930162274341)) (lf 3293453))) (node (node (node (lf 4630585349) (lf 3408183) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 129749620326451) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819226783) (lf 8590426124) (lf 12819226783) (lf 12819226783)) (node (lf 62129856897071) (lf 90167335944228) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9740205152082650513412) (lf 3514795) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59927477723149) (lf 74774172778504) (lf 59927477723149) (lf 59927477723149)) (node (lf 1613956) (lf 107756703137806) (lf 1613956) (lf 1613956)) (node (lf 1040503) (lf 8590508092) (lf 1040503) (lf 1040503))) (node (node (lf 98966248243332) (lf 864777996316704798) (lf 98966248243332) (lf 98966248243332)) (node (lf 12953460909) (lf 74773099495432) (lf 12953460909) (lf 12953460909)) (node (lf 2031768) (lf 8590426126) (lf 2031768) (lf 2031768)) (lf 17114775742)) (node (node (lf 1556639) (lf 105560633147456) (lf 1556639) (lf 1556639)) (node (lf 9076653869361316282518) (lf 792723697592205324) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15906676901) (lf 96761050169370) (lf 15906676901) (lf 15906676901)) (lf 3244303))) (node (node (node (lf 1122437) (lf 3227973) (lf 1122437) (lf 1122437)) (node (lf 102266259734690) (lf 738665108095467528) (lf 102266259734690) (lf 102266259734690)) (node (lf 8657575997) (lf 107760730013708) (lf 8657575997) (lf 8657575997)) (node (lf 13503521126143666995246) (lf 1062946276330930224) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 122891) (lf 3285391) (lf 122891) (lf 122891)) (node (lf 130304007577765) (lf 74773099134984) (lf 130304007577765) (lf 130304007577765)) (node (lf 40136939708425) (lf 90163980304398) (lf 40136939708425) (lf 40136939708425)) (node (lf 2089207) (lf 107759522267204) (lf 2089207) (lf 2089207))) (node (node (lf 1253401) (lf 810742497369554988) (lf 1253401) (lf 1253401)) (node (lf 1482931) (lf 4026646540) (lf 1482931) (lf 1482931)) (node (lf 69825498701855) (lf 107760730013710) (lf 69825498701855) (lf 69825498701855)) (lf 3252619)) (node (node (lf 1351843) (lf 9371981922920320254016) (lf 1351843) (lf 1351843)) (node (lf 1531963) (lf 1062939679260966924) (lf 1531963) (lf 1531963)) (node (lf 15436906664) (lf 96765613572122) (lf 15436906664) (lf 15436906664)) (lf 3391763)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277089) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 129750358917134) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1423172670715232300) (lf 96763331870732) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 8255299691) (lf 1062957271447273498) (lf 8255299691) (lf 8255299691))) (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 74774172762120) (lf 33538393350181) (lf 33538393350181)) (node (lf 565315) (lf 129749620604940) (lf 565315) (lf 565315)) (node (lf 70926084202545) (lf 1062946276331208752) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1215988393071165446) (lf 3252619) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1450033) (lf 738665113061720072) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 96761050169358) (lf 14430134419) (lf 14430134419)) (lf 8523833435)) (node (node (lf 2080595983) (lf 1144008871808598060) (lf 2080595983) (lf 2080595983)) (node (lf 93696104730989123072213014) (lf 8590049292) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15504023779) (lf 7382745102) (lf 15504023779) (lf 15504023779)) (lf 3195149))) (node (node (node (lf 1335443) (lf 3211569) (lf 1335443) (lf 1335443)) (node (lf 11745419399) (lf 7986724890) (lf 11745419399) (lf 11745419399)) (node (lf 17114341567) (lf 6308724748) (lf 17114341567) (lf 17114341567)) (node (lf 1639370194860933164) (lf 7382548506) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10134560903) (lf 3211615) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416781) (lf 882780298318823432) (lf 59926672416781) (lf 59926672416781)) (node (lf 11953940559313576148996) (lf 129750962896908) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859795) (lf 107760730013756) (lf 1859795) (lf 1859795))) (node (node (lf 1441928) (lf 3383707) (lf 1441928) (lf 1441928)) (node (lf 11215908654132681343016) (lf 882780300064096264) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12618104422856248672278) (lf 4698112014) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16779215084)) (node (node (lf 6375596047) (lf 9371810779537410097204) (lf 6375596047) (lf 6375596047)) (node (lf 1564839) (lf 4697833484) (lf 1564839) (lf 1564839)) (node (lf 64328208785445) (lf 882795691481792538) (lf 64328208785445) (lf 64328208785445)) (lf 3326221))) (node (node (node (lf 2483134469) (lf 3309885) (lf 2483134469) (lf 2483134469)) (node (lf 10920724719606218145828) (lf 129750358917180) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 17114325167) (lf 107758448312332) (lf 17114325167) (lf 17114325167)) (node (lf 69826572574767) (lf 882795693226885156) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11342651529) (lf 3457381) (lf 11342651529) (lf 11342651529)) (node (lf 11879686309) (lf 74775380738056) (lf 11879686309) (lf 11879686309)) (node (lf 12027664485213765386246) (lf 4697833486) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 974951) (lf 8590704700) (lf 974951) (lf 974951))) (node (node (lf 2080579607) (lf 8412580075608140677150) (lf 2080579607) (lf 2080579607)) (node (lf 864788446912544936) (lf 74774173237256) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376087579) (lf 107758448312334) (lf 6376087579) (lf 6376087579)) (lf 140204511772862)) (node (node (lf 12751986838) (lf 105560633245760) (lf 12751986838) (lf 12751986838)) (node (lf 3825541145) (lf 882795691481792524) (lf 3825541145) (lf 3825541145)) (node (lf 1892455) (lf 882802288551657498) (lf 1892455) (lf 1892455)) (lf 3260687))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 11678351522) (lf 882780298318807048) (lf 11678351522) (lf 11678351522)) (node (lf 8657575985) (lf 6308806668) (lf 8657575985) (lf 8657575985)) (node (lf 13503584177088541573166) (lf 882802290296651824) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 221195) (lf 3309935) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 1062924286098096136) (lf 1433647) (lf 1433647)) (node (lf 876635) (lf 90164651393038) (lf 876635) (lf 876635)) (node (lf 2023655) (lf 107760730226756) (lf 2023655) (lf 2023655))) (node (node (lf 1677910025) (lf 837764095133827116) (lf 1677910025) (lf 1677910025)) (node (lf 1532083) (lf 107756703039500) (lf 1532083) (lf 1532083)) (node (lf 12913288357932669026334) (lf 6308806670) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3178761)) (node (node (lf 1351717) (lf 1144019866925006912) (lf 1351717) (lf 1351717)) (node (lf 67624059232283) (lf 90167335747596) (lf 67624059232283) (lf 67624059232283)) (node (lf 16644882600) (lf 107756703416346) (lf 16644882600) (lf 16644882600)) (lf 3162395)))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 12013535246) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228243487) (lf 1062946276330831884) (lf 4228243487) (lf 4228243487)) (node (lf 1941613) (lf 107759522054170) (lf 1941613) (lf 1941613))) (node (node (lf 1006706695) (lf 3391829) (lf 1006706695) (lf 1006706695)) (node (lf 26941055082509) (lf 74775380721672) (lf 26941055082509) (lf 26941055082509)) (node (lf 581699) (lf 7382745100) (lf 581699) (lf 581699)) (node (lf 111830139851395718072385586) (lf 1062946276465541168) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1215997189164187654) (lf 3187075) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 26941189365801) (lf 738665114269679624) (lf 26941189365801) (lf 26941189365801)) (node (lf 186924762046546) (lf 96763331870734) (lf 186924762046546) (lf 186924762046546)) (lf 2089211)) (node (node (lf 6375596059) (lf 8412580084404233699374) (lf 6375596059) (lf 6375596059)) (node (lf 1564857) (lf 90162369609740) (lf 1564857) (lf 1564857)) (node (lf 1876069) (lf 8590704654) (lf 1876069) (lf 1876069)) (lf 3244301))) (node (node (node (lf 89070240841860) (lf 3309873) (lf 89070240841860) (lf 89070240841860)) (node (lf 1384489) (lf 1062939679261089828) (lf 1384489) (lf 1384489)) (node (lf 12819325103) (lf 129749620326412) (lf 12819325103) (lf 12819325103)) (node (lf 15906676909) (lf 7382745114) (lf 15906676909) (lf 15906676909))) (node (node (lf 11208302727) (lf 3277151) (lf 11208302727) (lf 11208302727)) (node (lf 33538124849165) (lf 74773099036680) (lf 33538124849165) (lf 33538124849165)) (node (lf 11953940565910645915652) (lf 8590835724) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564565) (lf 6308806716) (lf 7852564565) (lf 7852564565))) (node (node (lf 5570256915) (lf 7084324430306089467934) (lf 5570256915) (lf 5570256915)) (node (lf 11216124826914795126824) (lf 882780301137838088) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 135254360342678) (lf 6308724750) (lf 135254360342678) (lf 135254360342678)) (lf 70927023726687)) (node (node (lf 52228882915343) (lf 105559559307328) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564823) (lf 6308446220) (lf 1564823) (lf 1564823)) (node (lf 13134604257418382426148) (lf 90164651393050) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3162383))) (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (node (lf 11879653541) (lf 74767730311176) (lf 11879653541) (lf 11879653541)) (node (lf 17114325151) (lf 1062957271447273484) (lf 17114325151) (lf 17114325151)) (node (lf 69826438324271) (lf 882802288551755824) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 756688309476966532) (lf 3195245) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15906250925) (lf 882780298318921736) (lf 15906250925) (lf 15906250925)) (node (lf 12027736542807803314182) (lf 129749620047886) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 974935) (lf 107759522070596) (lf 974935) (lf 974935))) (node (node (lf 14429642899) (lf 1144001175227203614) (lf 14429642899) (lf 14429642899)) (node (lf 417827) (lf 1062924286098653192) (lf 417827) (lf 417827)) (node (lf 69825498701915) (lf 1062957271447273486) (lf 69825498701915) (lf 69825498701915)) (lf 3162371)) (node (node (lf 158336117375006) (lf 1144019866924875840) (lf 158336117375006) (lf 158336117375006)) (node (lf 12416622761) (lf 90164651393036) (lf 12416622761) (lf 12416622761)) (node (lf 135255434215590) (lf 96763331870746) (lf 135255434215590) (lf 135255434215590)) (lf 3293455))) (node (node (node (lf 1351813) (lf 3162439) (lf 1351813) (lf 1351813)) (node (lf 12483674284) (lf 74771488407560) (lf 12483674284) (lf 12483674284)) (node (lf 12953567416) (lf 129749620408332) (lf 12953567416) (lf 12953567416)) (node (lf 13503584177088541540398) (lf 882802292578353200) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 147335430619140) (lf 3482023) (lf 147335430619140) (lf 147335430619140)) (node (lf 61026184060943) (lf 74774172876808) (lf 61026184060943) (lf 61026184060943)) (node (lf 1486246157188874250) (lf 1062939679260966926) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 2023639) (lf 107760730357828) (lf 2023639) (lf 2023639))) (node (node (lf 1253513) (lf 864785692898099244) (lf 1253513) (lf 1253513)) (node (lf 1482805) (lf 4697735180) (lf 1482805) (lf 1482805)) (node (lf 12913288357932668993566) (lf 7382548494) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3211529)) (node (node (lf 55528357437477) (lf 139646433230920) (lf 55528357437477) (lf 55528357437477)) (node (lf 137451705688242) (lf 90168543707148) (lf 137451705688242) (lf 137451705688242)) (node (lf 16644866216) (lf 4698112026) (lf 16644866216) (lf 16644866216)) (lf 3195163)))))
set_option maxRecDepth 524288 in
private def p9488 : Prog := (q (q (ReplayFast.packedGroup 6 0x78c16b803d05790156002801700aa08641e981e3078a087c0f3821b025a06bc013805d045201cc06381a70715013e0198005002e0cfc02081e7043604b40b68169002e01040f3821b025601040f181fd05060a1419b8351009e0d8a019c09b009600cc0578005002e01fc0e88167020e00fc0f2808480ff001419f801f803e025c04381d08067026c00283510066012c164403385260a5400b81d1007e00cc0f2807f0111026e0858190810b0a441478089058501be0aa806f026900c6036822a803306f40dc817c800b012c002809b0031001600280190146025c04280d4800b006404b80bd000a005c01f81d103d6078c11e83c500620acc0e982d48063059c07980d6803300c400280b1000a005c02081e7043600640f58239012a0b1a058c14d058900c600280b101660b02002c031000a026a018c017000a01040f1821f02d6059c0a680310066023c0bd81750486078c1e281a706dd00c600b814d008207ac11c8343012a0d02002c005012e01ec051817303a10016059814d018a03041c98181004e053400b8039024a001401f81d1031207ac11e81830061026e04b816b02ce02d2042c07b0136042403d801f010a038408f40b580f602d40e44107816a05c2072c02701c9030605880b3067502260ef81f1011102560d081ba810f059c043405587a60f2c109404582ce075a018c02703c6079c1e281e1008a011c0188055020e030404a418580ce01da0c1c1b3036a06620a0c13b07b504e61e683ce81fb017c0a9406383060612027c14100c603f40278138821b04340df41bb8302062a06ec0ab07b101de08e816100ed028608d807680c705540338062813b028406e809c832f065c0dd43538166010a0afc161039e057a06bc1810312066a002c0d901ae005c002823483630d4c0d883b482e3025c0b843ad804e08a20b9c167039102e605c8172817702ec0b943138082088e0f183c50451082e09d80c6836306c411481f103ca0c4c11a8021075906c601583b281b706c406d4115822a06fa0a3c223042d00ce0088027028e00ca085c16703a10346085811e8093012410580d087c302941ec40a7802a029a1ebc20b019d0396072803087a302e41eb4185830206140b74137802e04aa014c029026d0f3e0568040879300a409d8030822f045c0df429f804e0394019424b802e010201ec1fd078a00f2124c02700560a7a0e8c01703a1015e02b800e8433005c10c812a848f009c019416b824a05aa122c0d10416074a111c0270446078a030c0ad0346062a001c00300c1090e0158136848302b40214135839e0572063c02b026902260088027036e01141e88031020e01540638089012908fe0f581f7008200040224235802e00fa0eec03b00de055411a804481cb088c0ee4005800a079a028c05101c908ee067804904170f141054037878a08aa004c009006d08d60fc82248423004c09d81db042204b2115c02b008903c60788074842b02fc02441a780ca076a0a3c1df03ca085a0a0c06702aa018209cc147042a069a039c1410272051c039822a846708140fa423180360f3a114c06d0089089e0158065008a0f1c01f408780f6021a109c027006107460e8803e814f029c02041cb8396074a0f6c0f701b5075e02081d183a204b20e5c1f103ca01020ddc1ed0449064605b819082e301ec0e441118222072c0dd416f82de084c0eb413182e204c210ec21d03da00fa0b9c1730321037608780dc84470f140224221804e093210bc011007d076e0138044836f009c023403d80de00f4001c00300890256008809482d7005c0ed414d824a05aa01ec03d044d04ae092812a825f0494097412d824a04b209cc1b70299049e093813880c700f40314137824e04da030c03d00c1012601d8048808b00ec0224135824e04d201fc039007d010e01c804283f3085c0fc413f849204fa10ac2330451084e11f823480a3092c02841fb84620852002c24500090766122822083ab091c0ea41a78486069a0ebc241034d04fe111813e81cb084c072405183f60142002c1d9000907560eb800483a700ec1e441bb837607520dfc1bb03a505de0de8176829f06fc0a741238172048a117c23b045d021e05a8086847b08c411e43df839e06720e4c01f010d05ae00b80b102d6076a017c1c9014100b6016802e81eb023c079c17502f500be01780f2812b0f4401880f501290f760a4813380b60542011c02302650f6e01483d083ff09240ff416582fe05f40b281768797077c0f2c24903c903fe1e580d081bb037407f43d9823203421ebc07b01410f5608c807683db085c0f64205847608121e9c01100810f460088032840f0104103818a841f08c41074021804204ca11cc231047107be0f7824703b90896112813e83c309140f04237849208da113c15500de018210cc1d1008108460f88209849208620e8c1ed042e087204ac09501ca084410441c78376071c0e840738496089a038c07101de01ca071c1e50492080a06dc0db01c50f3e02f8036824701ec04e41218246039c090421b848a086a1e6c0cf07970794124820c83b701040f381db043604b200cc12502d60064096424d817e011a041c0150106010601c8040808f00ec023421f848e087a108c24d04210f260158046878f078c1e2c24703dd07f612381fc840f08e411881ea8107020c0f38245040d) (ReplayFast.packedGroup 6 0xc8a012c07100020a8415380650179007e00082a5064e0c44086832e800700940008003060a01b40908109010e05840e78253022e09da001c025000601cc0d8801d812e02fc00f4003804a02fc0078001014a04640018329034a091418e4003804a02fc007809703ee083c065808f03e6076408c80a500da01240d2807d0002000c0908323005600640c7817b005e071c0ba8081024e00740ac826a8033093c00c8258805f095400c8266804b0004190802b064e08a40fa820500020c9c18880d1065d0076136806f04a1003e007801c803f0694012401383e6076409d820b0292004c0f981e10266084a007c0010172008c18b801f060e0c7c02582a3064a004c09d83ad013a07cc02d81d9001e054200fc0b900020cb405c801e804b07d411781f7047a073c0b0806d005e0f7a00fc0010656069405f8325039e058403b401d80020bec17c801f00960a6c17b83ad03e607840ec8131003a0bd200fc00105fa0bcc04b81f5045e0b9c02c82fe803b03ac1ee820a8033044c07880c2801f0524105400980420c62000c01f0096017c00d800102a20454001c01901b5000600e800100be00da000c00102160024095800280130444000c0090006003c05f80e9049607ac0f1820f078a09340128231011e000406781a50785003e00783a1001e000c00b822706f1003e0048003049607ac11c804480130024088810b074d0026001801700120f04113838e80130224070838c80070084001839d008608c40128031049a07c40f2805f0012006c001800f048200f2007c0a7001e0e52021c08f0062000c1ce83bd023e01cc05f81a5015208ea01ec003077100c600180210775000e018802100da0dd40aa8003016203440434031806201b4010803d070e05540018185077d00f604b81f103ca010c054805501520794053802100be006c1c880378246003c0458008806300c4056806d047e08e4030802100da00dc1db4031806200f4058403180420dd200fc0d700c60084028837500a2007c01880270136014403180d706ed014606b803100a2001409a838880a3035c0188021025e043c0a3401f803e018c06b83790062007c028800501ae0e2a028c021003e035c1c24045808a02c200fc02100ea049406b80310022009c01d807b026a01cc1468235028e064405b80b9003e078c035806902ce0dc403c805d015e020c0ea80910126014203dc06301ae00c409a837680eb035c018802707060df405c836d04460052031c0d700620374031822103e20794010813906f9003e091807b01e6003c04680c280c700c406e822103e207941e980a9027a035c145837f044207c40f280a707a604940f981d903ee08f41048027002201d405f803b0276082c0a580e7026e0324031413d8062037411081f103ca01cc09cc0a907a504be010838281af00c410b81e3078a069a018c03105a600c406b80890571035e0188021059500c601880d703e2079411a40d7806207d4117802101ba0b3415b805905a100c6010802b006208a416640318062005c06b40dd825e037409ac06d028d04be01082cf05b2022415f412d80da025c0af808682570de404483a4822b001c02940d58276004c0ed8211053e07cc0b3808f03b205ec0ba80d48137042c04d40dd871e0f0416c8011044d02ae0d18181017e02ac06e820d046e062a022c045010d035e16982270575010605980408197046405280cc80cb01b403282ee80c706bc03140c98192032c06b81b680c70454031813f033a066c0e2816302dd04560d981b5033d044605480ad00a903fe05480ff008500b60168230806f00dc021403d807a078c1a9400d82aa000c1ea4007801a001a071c18501c608d2086c06d075a08cc05040f98242042413a40518286014206cc281021a09d204fc111022a027a045c0f30115006607c8018800f001c095405181b20142063c03b018d04ae0a2805780ae053a08fc10f06aa01941c1410f80da019c199410184ba096c080825e81a301b40504003840608040ff83c5000501be03780d081430584050410b816602b40584109810a021c08d80b08013001c004408582320212083c02106a903de13f810d04dd03a605f80170395006607480f7003103ce08783d081d7004c1e440e7802e04b200cc01902c9039605581b081c300ac04d4033835200ca023c1b10152021a000c1a3015a011c05f80010271005600a80af0081035e0f7824680eb0f3c1e3824c80df03ac073807480b30584037405780b2015a002c13b0009035609d8028818f060411240bd839e058412b40b5802202d40204047817e011a05ac3cb028102c61808021072e0d1400b8399044e0dca04ec06d01c9026e00b8312812f01b410a408b8116030a043c0870745022601e81e30469021e185837b00420e7c00b8227069501de1348115050101561a8830f00aa0e6c039806d010e01dc0f44087846a021a02ac073061e0d4402583b105920044013822900aa021a03bc20500ed021e01083aa80ef01dc0d84085823a06c2030c18100c101fe03d801e80e701cc186834f0702005c11383ae80e700841d4405d802e0874097404787ae011a02ac1f303b2078409d820b07ba084a027c1a3009100de01b81e2808b02cc04a403383560732017c13d02b9007e017809c800b00cc00b80450322012c00f8033009e015400280170082)) (q (ReplayFast.packedGroup 5 0x8d40f4820500aa02840074003800600d2009c05d007200bc01280190236058405d81c7039e09dc00980d3015e099200ac039007a005401a800d000a017200ac0c50099003600680650092008c0238039002a07ac11c80b3003d008e01c80490166008c008804103d608e400fc04f00c5003602680bb008e01340218049015e007c05b809f001a01140b08264802f04ec05a80f50051004600b8011004d013e04a800c808b003400f81cf00c500f6010802a807702f401640398072008401d4039808a00e4034804f00960144021813b007a073c0b0811b01ed01a602680090089000600080c080cb0004158406380020aca030c00106ad0176000835e80b7000419c405980020cd2028c00105b5013e00082de80930004155404780020aa2022c00105c5010e0008296807b0004172403b80020b7201cc00105c100de0008364806b00041a4403180020daa017c001069900b6000835a805700041ac402780020ab2012c00106b9007e00082ae803b00041aa401980020d82009c0010679003600082b48013012c00680190096003400480030042000401c801306b604940e38121021203e40d8804704fa03fc1258157032d0066000800900060b94009c11d039e058406c400d8002002400182e1001a0d8c0c080ad040e005c083400d80020484084807304e202a4130818f004209cc13c812906a90026000800303460694004800f001a0d9a007c00106d1003600081a505ca08d40f581c7041e07ec0d881210212011c082810301be03ec007818f001a023c01a80cd02a6064c0ca817904f5003e0808263032a056c00c400d82f605fc0e1800d01de03b40bb81ad029e017c0a8400d80020a24143802c80130004010835a8007021c0008347039e0584038833100ce071c12b4001801200041938073001a02ac001400d8002007c1828009801e0024006800100420bac1d681f5045e016418d400980020022007c00d0002003c03680d50641003e0018125001a009c0c081dd001a000403680d505d90036010800d0006000401d800f053a0a9414c81250302055409f822d00b20a9a007c0010042000c01d805f02a2012c174814906060c240aa81250302031c09f81f9045a04b2006c001001e0c44000800f00da0bc4009800c801f01b4001800f003a0392007c085001d004e0b0832e801f000c05f804e80070004001800f00960c7c1518249064a08a40098021062d003e0008003063e0004001832b060e003c0d2832c801f0004001832b060e003c05f81d303ee083c1f080548007000c00fc04b00e200840e3801f004a000403281db005602f418a8013063900ae000831b0026) (q (ReplayFast.packedGroup 2 0x6c02f80fd02a207040028099000e07b40294005803608c4005803300ad000e01c80210006007401b8009009a0094002800c800700e4010800f0096000c00480310056038c02d400f8042003c08f800d0072019c02c80050099003e00a800d00e200e4010800f038e013400980050075003e01c802100c2) (ReplayFast.packedGroup 1 0xe40108003000a003400a80110072008401f81eb03c608e410f80010302063404a8167005a005c00c4001814601fc0004005830e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9488 : (runProg 5 (evenMask 217) (s9488,get4 s9488 0) p9488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h74 h80 h85 h104 h108 h110 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u110 (R u104 (R u101 Z1933 101) 104) 110)
  have u106 := (R u110 (R u108 (R u74 Z2156 74) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u108 (R u104 Z2472 104) 108) 110)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u103 := (R (R (R u104 (R (R Z2058 u100 100) u102 102) 104) u112 112) u120 120)
  have u72 := (R (R (R u104 (R (R Z2063 u100 100) u102 102) 104) u112 112) u120 120)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u126 := (R (R u110 (R (R (R Z2376 u102 102) u106 106) u109 109) 110) u112 112)
  have u78 := (R (R u110 (R (R (R Z2377 u102 102) u106 106) u109 109) 110) u112 112)
  have u62 := (R u126 Z3158 126)
  have u14 := (R u78 Z671 78)
  have u77 := (R u110 (R u78 (R u74 Z704 74) 78) 110)
  have u70 := (R u110 (R u78 (R u74 Z715 74) 78) 110)
  have u94 := (R u110 (R u78 (R u74 Z716 74) 78) 110)
  have good : Claims4 f s9488 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z3469,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z898,(R (R Z5849 u112 112) u120 120),Z898,Z898⟩,⟨Z1501,(R (R Z6971 u70 70) u94 94),Z1501,Z1501⟩,⟨(R u37 Z2703 37),(R (R (R Z7348 u77 77) u94 94) u111 111),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z3645,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R Z6726 u70 70) u111 111),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z7007 u70 70) u99 99) u119 119),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2861,(R Z7657 u99 99),Z2861,Z2861⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3839,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1167,(R Z6795 u94 94),Z1167,Z1167⟩,⟨(R u57 Z2067 57),(R (R Z7093 u71 71) u119 119),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R (R Z7789 u99 99) u111 111) u119 119),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R Z640 u14 14),(R Z5460 u120 120),(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u74 Z1347 74),(R (R (R Z6896 u70 70) u71 71) u111 111),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u16 Z2445 16),(R (R (R Z7144 u71 71) u99 99) u128 128),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3508,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z941 27),(R (R Z6168 u71 71) u128 128),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1580 91),(R (R Z6980 u70 70) u119 119),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2766,(R (R (R Z7365 u77 77) u99 99) u111 111),Z2766,Z2766⟩⟩,⟨⟨(R u1 Z92 1),Z3713,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1109,(R Z6734 u71 71),Z1109,Z1109⟩,⟨Z1726,(R (R (R Z7030 u70 70) u111 111) u128 128),Z1726,Z1726⟩,⟨(R u121 Z2933 121),(R (R Z7692 u94 94) u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3868,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1205,(R Z6836 u94 94),Z1205,Z1205⟩,⟨Z2170,(R (R Z7116 u71 71) u119 119),Z2170,Z2170⟩,(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨(R u16 Z729 16),(R (R Z5568 u112 112) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1380 91),(R (R Z6920 u70 70) u77 77),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2551,(R (R Z7171 u71 71) u128 128),Z2551,Z2551⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z992,Z6391,Z992,Z992⟩,⟨(R u91 Z1592 91),(R (R (R Z6990 u70 70) u94 94) u119 119),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R Z2802 u102 102) u117 117) u120 120),(R Z7512 u94 94),(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R Z2802 u102 102) u117 117) u120 120)⟩⟩,⟨⟨(R Z163 u8 8),Z3756,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1114,(R Z6745 u71 71),Z1114,Z1114⟩,⟨(R (R (R (R Z1759 u97 97) u100 100) u102 102) u106 106),(R (R Z7056 u71 71) u77 77),(R (R (R (R Z1759 u97 97) u100 100) u102 102) u106 106),(R (R (R (R Z1759 u97 97) u100 100) u102 102) u106 106)⟩,⟨(R u126 (R u121 Z2979 121) 126),(R (R Z7702 u94 94) u99 99),(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩,⟨⟨(R Z429 u10 10),Z5246,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1225 u8 8),(R Z6847 u128 128),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R u108 (R (R Z2271 u100 100) u106 106) 108) u112 112),(R (R Z7125 u71 71) u94 94),(R (R u108 (R (R Z2271 u100 100) u106 106) 108) u112 112),(R (R u108 (R (R Z2271 u100 100) u106 106) 108) u112 112)⟩,(R (R (R Z3258 u111 111) u119 119) u128 128)⟩,⟨⟨(R (R (R (R Z772 u71 71) u77 77) u80 80) u111 111),(R (R Z5713 u100 100) u120 120),(R (R (R (R Z772 u71 71) u77 77) u80 80) u111 111),(R (R (R (R Z772 u71 71) u77 77) u80 80) u111 111)⟩,⟨(R u91 Z1390 91),(R (R (R Z6930 u70 70) u77 77) u119 119),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u116 Z2579 116),(R (R Z7315 u77 77) u111 111),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1031 116),(R (R Z6715 u70 70) u77 77),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u16 Z1620 16),(R (R Z6999 u70 70) u119 119),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2827 u39 39),(R (R Z7634 u94 94) u99 99),(R Z2827 u39 39),(R Z2827 u39 39)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3816,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1128 85),(R (R Z6770 u77 77) u99 99),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z1791 u39 39),(R (R (R Z7066 u71 71) u77 77) u119 119),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7760 u111 111),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z558 91),Z5420,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6876 u111 111) u119 119),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2388,(R (R Z7135 u71 71) u119 119),Z2388,Z2388⟩,Z3321⟩,⟨⟨Z830,(R Z5739 u120 120),Z830,Z830⟩,⟨(R u91 Z1424 91),(R (R Z6954 u70 70) u111 111),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u116 Z2682 116),(R Z7340 u77 77),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3470,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z906,(R Z6157 u71 71),Z906,Z906⟩,⟨(R (R Z1524 u14 14) u62 62),(R Z6972 u70 70),(R (R Z1524 u14 14) u62 62),(R (R Z1524 u14 14) u62 62)⟩,⟨(R u37 Z2712 37),(R (R Z7357 u77 77) u111 111),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u65 Z71 65),Z3663,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,(R Z6728 u70 70),Z1095,Z1095⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z7008 u70 70) u99 99) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2863,(R (R Z7659 u99 99) u128 128),Z2863,Z2863⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3840,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R (R Z1199 u71 71) u119 119),Z6803,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨(R u57 Z2074 57),(R (R Z7094 u71 71) u128 128),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z7795 u99 99) u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R Z642 u14 14),Z5463,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R Z1355 u94 94),(R (R (R Z6899 u70 70) u71 71) u119 119),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u57 Z2490 57),(R (R Z7164 u71 71) u111 111),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z967 91),(R (R Z6249 u77 77) u94 94),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1585 91),(R (R Z6981 u70 70) u128 128),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2777 u38 38) u62 62),(R (R Z7367 u77 77) u99 99),(R (R Z2777 u38 38) u62 62),(R (R Z2777 u38 38) u62 62)⟩⟩,⟨⟨(R u1 Z101 1),Z3718,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1110,(R (R Z6737 u71 71) u94 94),Z1110,Z1110⟩,⟨(R Z1734 u38 38),(R (R Z7034 u70 70) u119 119),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2940 121),(R Z7694 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z3875,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1214,(R Z6839 u99 99),Z1214,Z1214⟩,⟨Z2181,(R (R Z7117 u71 71) u128 128),Z2181,Z2181⟩,(R u121 Z3144 121)⟩,⟨⟨(R u16 Z732 16),(R Z5601 u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u91 Z1381 91),(R (R Z6922 u70 70) u77 77),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2560,(R (R (R Z7172 u71 71) u119 119) u128 128),Z2560,Z2560⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1003,(R Z6521 u94 94),Z1003,Z1003⟩,⟨(R u91 Z1596 91),(R (R (R Z6991 u70 70) u94 94) u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2813,(R (R Z7520 u94 94) u119 119),Z2813,Z2813⟩⟩,⟨⟨(R Z164 u8 8),Z3763,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1115,(R (R Z6746 u71 71) u119 119),Z1115,Z1115⟩,⟨(R (R (R (R Z1760 u97 97) u100 100) u102 102) u106 106),(R (R Z7058 u71 71) u77 77),(R (R (R (R Z1760 u97 97) u100 100) u102 102) u106 106),(R (R (R (R Z1760 u97 97) u100 100) u102 102) u106 106)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7704 u94 94) u99 99) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R u74 Z509 74) u106 106),(R Z5261 u112 112),(R (R u74 Z509 74) u106 106),(R (R u74 Z509 74) u106 106)⟩,⟨(R u72 Z1241 72),(R (R Z6851 u99 99) u111 111),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R (R u108 (R (R Z2275 u100 100) u106 106) 108) u112 112),(R (R (R Z7127 u71 71) u94 94) u128 128),(R (R u108 (R (R Z2275 u100 100) u106 106) 108) u112 112),(R (R u108 (R (R Z2275 u100 100) u106 106) 108) u112 112)⟩,(R (R (R Z3262 u111 111) u119 119) u128 128)⟩,⟨⟨(R (R (R (R Z774 u71 71) u77 77) u80 80) u111 111),(R (R Z5721 u106 106) u120 120),(R (R (R (R Z774 u71 71) u77 77) u80 80) u111 111),(R (R (R (R Z774 u71 71) u77 77) u80 80) u111 111)⟩,⟨(R u91 Z1393 91),(R Z6947 u70 70),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u116 Z2580 116),(R (R Z7332 u77 77) u94 94),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3385⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3635,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z6717 u70 70),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u16 Z1622 16),(R (R Z7000 u70 70) u128 128),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R Z2829 u39 39),(R Z7640 u94 94),(R Z2829 u39 39),(R Z2829 u39 39)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3823,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1134,(R (R Z6774 u77 77) u111 111),Z1134,Z1134⟩,⟨Z1822,(R (R Z7084 u71 71) u94 94),Z1822,Z1822⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7761 u111 111) u119 119),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z565,(R Z5436 u112 112),Z565,Z565⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z6890 u70 70) u71 71) u94 94),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2392,(R (R Z7136 u71 71) u128 128),Z2392,Z2392⟩,Z3322⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5746,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1447,(R Z6956 u70 70),Z1447,Z1447⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R Z7342 u77 77) u128 128),(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3472,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z930,(R Z6159 u71 71),Z930,Z930⟩,⟨(R (R Z1526 u14 14) u62 62),(R (R Z6977 u70 70) u111 111),(R (R Z1526 u14 14) u62 62),(R (R Z1526 u14 14) u62 62)⟩,⟨(R u37 Z2714 37),(R Z7359 u77 77),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z88,Z3670,Z88,Z88⟩,⟨Z1106,(R (R Z6729 u70 70) u119 119),Z1106,Z1106⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7028 u70 70) u111 111),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2868,(R Z7679 u111 111),Z2868,Z2868⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3854,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1201,(R Z6804 u119 119),Z1201,Z1201⟩,⟨(R u121 Z2106 121),(R (R Z7107 u71 71) u94 94),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u16 Z726 16),(R Z5493 u112 112),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1377 27),(R (R (R Z6900 u70 70) u71 71) u128 128),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2516 121),(R (R (R Z7165 u71 71) u111 111) u119 119),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z979 91),(R (R Z6275 u77 77) u111 111),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1586 91),(R (R (R Z6987 u70 70) u94 94) u111 111),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2778 u38 38) u62 62),(R (R (R Z7368 u77 77) u99 99) u119 119),(R (R Z2778 u38 38) u62 62),(R (R Z2778 u38 38) u62 62)⟩⟩,⟨⟨(R u65 Z116 65),Z3752,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1111,(R Z6738 u71 71),Z1111,Z1111⟩,⟨(R Z1735 u38 38),(R (R Z7035 u70 70) u128 128),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2942 121),(R (R Z7696 u94 94) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u72 (R (R Z400 u70 70) u71 71) 72) u80 80),Z3881,(R (R u72 (R (R Z400 u70 70) u71 71) 72) u80 80),(R (R u72 (R (R Z400 u70 70) u71 71) 72) u80 80)⟩,⟨(R Z1222 u8 8),(R Z6843 u111 111),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2193 u44 44),(R (R (R Z7119 u71 71) u94 94) u99 99),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩,⟨⟨(R u16 Z733 16),Z5607,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1387 91),(R (R (R Z6923 u70 70) u77 77) u99 99),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2561,(R Z7310 u77 77),Z2561,Z2561⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3603,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1011 u52 52),(R Z6523 u94 94),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u91 Z1597 91),(R (R Z6996 u70 70) u111 111),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2815,(R Z7526 u111 111),Z2815,Z2815⟩⟩,⟨⟨(R u72 Z184 72),Z3780,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u85 Z1122 85),(R (R Z6747 u71 71) u128 128),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1787 u39 39),(R (R (R Z7059 u71 71) u77 77) u99 99),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7726 u94 94) u111 111) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u27 Z518 27),Z5262,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1249 u120 120),(R (R Z6854 u99 99) u119 119),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u37 Z2291 37),(R (R Z7132 u71 71) u111 111),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R (R Z3263 u111 111) u119 119)⟩,⟨⟨(R (R (R Z775 u71 71) u80 80) u111 111),(R (R Z5734 u112 112) u120 120),(R (R (R Z775 u71 71) u80 80) u111 111),(R (R (R Z775 u71 71) u80 80) u111 111)⟩,⟨(R u27 Z1402 27),(R Z6949 u70 70),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2594,(R Z7333 u77 77),Z2594,Z2594⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z6721 u70 70),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u16 Z1626 16),(R (R (R Z7004 u70 70) u99 99) u111 111),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2830 u39 39),(R Z7647 u111 111),(R Z2830 u39 39),(R Z2830 u39 39)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3824,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1148,(R Z6776 u77 77),Z1148,Z1148⟩,⟨(R u37 Z1885 37),(R (R Z7086 u71 71) u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7762 u111 111) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z570 16),(R Z5447 u112 112),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6891 u70 70) u71 71),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2406 u39 39),(R (R (R Z7140 u71 71) u99 99) u111 111),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3351⟩,⟨⟨Z883,(R Z5749 u120 120),Z883,Z883⟩,⟨Z1457,(R (R Z6957 u70 70) u119 119),Z1457,Z1457⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R Z7343 u77 77) u94 94),(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,(R (R Z6166 u71 71) u128 128),Z932,Z932⟩,⟨(R u27 Z1570 27),(R Z6979 u70 70),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2753,(R (R Z7360 u77 77) u119 119),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z89 1),Z3708,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1107,(R (R Z6730 u70 70) u128 128),Z1107,Z1107⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z7029 u70 70) u111 111) u119 119),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2929 57),(R Z7685 u119 119),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3866,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1202,(R Z6805 u128 128),Z1202,Z1202⟩,⟨(R (R (R Z2140 u10 10) u44 44) u46 46),(R (R Z7113 u71 71) u111 111),(R (R (R Z2140 u10 10) u44 44) u46 46),(R (R (R Z2140 u10 10) u44 44) u46 46)⟩,(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨(R u16 Z728 16),Z5536,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1379 91),(R (R Z6918 u70 70) u77 77),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2541,(R (R (R Z7166 u71 71) u111 111) u128 128),Z2541,Z2541⟩,Z3375⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3550,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z989,Z6389,Z989,Z989⟩,⟨(R u91 Z1590 91),(R (R Z6989 u70 70) u94 94),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u126 Z2797 126),(R (R (R Z7390 u77 77) u111 111) u119 119),(R u126 Z2797 126),(R u126 Z2797 126)⟩⟩,⟨⟨(R u65 Z117 65),Z3754,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1112,(R (R Z6743 u71 71) u111 111),Z1112,Z1112⟩,⟨(R Z1737 u38 38),(R (R (R Z7036 u70 70) u119 119) u128 128),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2954 57),(R (R (R Z7700 u94 94) u99 99) u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z424 1),Z5211,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1224 u8 8),(R Z6846 u119 119),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2222 u99 99) u111 111),(R (R (R Z7123 u71 71) u94 94) u111 111),(R (R Z2222 u99 99) u111 111),(R (R Z2222 u99 99) u111 111)⟩,Z3219⟩,⟨⟨Z739,(R (R Z5710 u100 100) u112 112),Z739,Z739⟩,⟨(R u91 Z1388 91),(R (R (R Z6927 u70 70) u77 77) u111 111),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2563 u52 52),(R (R Z7311 u77 77) u99 99),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 Z1028 116),(R (R Z6713 u70 70) u71 71),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u91 Z1598 91),(R Z6998 u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2821,(R Z7633 u94 94),Z2821,Z2821⟩⟩,⟨⟨(R Z191 u100 100),Z3811,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u85 Z1125 85),(R Z6769 u77 77),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1788 u39 39),(R (R Z7065 u71 71) u77 77),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7739 u99 99) u119 119),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z5297 u112 112),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6875 u111 111),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2385,(R Z7134 u71 71),Z2385,Z2385⟩,Z3317⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z5737 u112 112),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u91 Z1422 91),(R (R Z6950 u70 70) u99 99),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2646 u99 99) u119 119),(R (R Z7338 u77 77) u111 111),(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩,Z3388⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3642,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R Z6722 u70 70) u99 99),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z7006 u70 70) u99 99),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2831 u39 39),(R Z7651 u128 128),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3830,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1158,(R (R Z6777 u77 77) u119 119),Z1158,Z1158⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R Z7092 u71 71),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7768 u119 119) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z5457 u112 112),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1307,(R (R (R Z6892 u70 70) u71 71) u99 99),Z1307,Z1307⟩,⟨(R Z2407 u39 39),(R (R (R Z7143 u71 71) u99 99) u119 119),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3352⟩,⟨⟨Z896,(R (R Z5773 u100 100) u112 112),Z896,Z896⟩,⟨(R (R Z1496 u77 77) u94 94),(R (R Z6958 u70 70) u128 128),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R (R Z7344 u77 77) u94 94) u99 99),(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩,Z3443⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9488 ok9488)
