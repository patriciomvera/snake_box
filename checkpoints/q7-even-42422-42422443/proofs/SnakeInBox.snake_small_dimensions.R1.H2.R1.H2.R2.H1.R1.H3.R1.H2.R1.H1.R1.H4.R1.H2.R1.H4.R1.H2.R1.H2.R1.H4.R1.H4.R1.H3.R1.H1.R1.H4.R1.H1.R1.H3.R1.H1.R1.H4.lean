import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s17633 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 114359142055956) (lf 57349) (lf 57349)) (lf 105564995944616) (lf 55531981545509) (lf 3211591)) (node (node (lf 10403094675) (lf 114361826410556) (lf 10403094675) (lf 10403094675)) (lf 68723839311931) (lf 7449960491) (lf 900805692213133323)) (node (lf 88521223397525) (lf 12027736542807803314182) (lf 16443416757) (lf 1116985074618597416)) (node (lf 11745419427) (lf 16443416725) (lf 141304224751809) (lf 9530433550))) (node (node (node (lf 89070240841860) (lf 127553684439066) (lf 89070240841860) (lf 89070240841860)) (lf 103916265447589) (lf 134705812644005) (lf 3408215)) (node (node (lf 46732801187861) (lf 127556637229126) (lf 46732801187861) (lf 46732801187861)) (lf 139100905971885) (lf 62129856929895) (lf 6641530511643681980440)) (node (lf 52229017165851) (lf 15638012101) (lf 17114833147) (lf 900815590502498350)) (node (lf 128105521225897) (lf 1646745) (lf 3211535) (lf 16577511494))) (node (node (node (lf 13355835527) (lf 11006197796) (lf 13355835527) (lf 13355835527)) (lf 1466535) (lf 9076870068535266164902) (lf 3178861)) (node (node (lf 7895918115861830975622) (lf 129757271130206) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 17114325179) (lf 70926084186217) (lf 7084360458003596869660)) (node (lf 35736342749213) (lf 7315628109) (lf 141304224653533) (lf 1035933474928508992)) (node (lf 59926403964965) (lf 12839492372788972978204) (lf 3293467) (lf 17181335680))) (node (node (node (lf 11745222791) (lf 15570108458) (lf 11745222791) (lf 11745222791)) (lf 16711622825) (lf 66527500738633) (lf 3359091)) (node (node (lf 837756402579759250) (lf 8781587024572645507120) (lf 837756402579759250) (lf 837756402579759250)) (lf 9445602264933595545776) (lf 2056419) (lf 774706004842872862)) (node (lf 88255274378863047984037892) (lf 117661972979858) (lf 9445881518900173848766) (lf 1144030862041284692)) (node (lf 97318524477583) (lf 17248805073) (lf 3408183) (lf 108861181181966)))) (node (node (node (node (lf 286727) (lf 129752305074196) (lf 286727) (lf 286727)) (lf 417827) (lf 64328745918533) (lf 3162443)) (node (node (lf 14161240211) (lf 130854501072956) (lf 14161240211) (lf 14161240211)) (lf 33539064438813) (lf 110016824881924623630630988) (lf 900818886352863243)) (node (lf 121506572230805) (lf 4899528773) (lf 2040055) (lf 7084360466799689891884)) (node (lf 1384489) (lf 52232641470535) (lf 3227907) (lf 16577151002))) (node (node (node (lf 565253) (lf 10737762336) (lf 565253) (lf 565253)) (lf 134702322458773) (lf 130307497435301) (lf 3277149)) (node (node (lf 83418980840616371454885892) (lf 120960238452816) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 9298023808194401697964) (lf 13503584177088541573222) (lf 810731503327019032)) (node (lf 88521357615247) (lf 745549) (lf 2072701) (lf 7379535397975390371892)) (node (lf 1044936280432255140) (lf 6241869907) (lf 3424531) (lf 16577593424))) (node (node (node (lf 2751668231) (lf 114360215797796) (lf 2751668231) (lf 2751668231)) (lf 1515577) (lf 66527500755045) (lf 3309933)) (node (node (lf 88520954929301) (lf 140753058660456) (lf 88520954929301) (lf 88520954929301)) (lf 70922862567473) (lf 70926084186161) (lf 9150395794262824747036)) (node (lf 10805829789) (lf 1712271) (lf 139104664395965) (lf 9298276011418640646208)) (node (lf 59927477723173) (lf 16980353181) (lf 3195173) (lf 108863664209962))) (node (node (node (lf 401423) (lf 103365904662576) (lf 401423) (lf 401423)) (lf 67624059232299) (lf 66527500509225) (lf 3539315)) (node (node (lf 102265185853586) (lf 8560181070686570725444) (lf 102265185853586) (lf 102265185853586)) (lf 55531042086981) (lf 8121131109) (lf 1144001175227334686)) (node (lf 125905424130211) (lf 51132995510293) (lf 70927023841393) (lf 1117018059967430756)) (node (lf 1071961176731410598) (lf 1810593) (lf 3326269) (lf 127552879132686)))) (node (node (node (node (lf 548899) (lf 10335109146) (lf 548899) (lf 548899)) (lf 1466531) (lf 130307766132963) (lf 3293515)) (node (node (lf 46730922074131) (lf 120959433146436) (lf 46730922074131) (lf 46730922074131)) (lf 33538661785629) (lf 110016824868412175078228012) (lf 109958679560203)) (node (lf 121508719763613) (lf 57729796874309) (lf 2039929) (lf 864785693971841068)) (node (lf 7046766629) (lf 1761493) (lf 3326211) (lf 16577200160))) (node (node (node (lf 11074183301) (lf 108862389141536) (lf 11074183301) (lf 11074183301)) (lf 9002839869819446395028) (lf 61029942616135) (lf 3277151)) (node (node (lf 7822230220957885309074) (lf 130855843250256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 9298023808193998979228) (lf 62129856946281) (lf 1143997876692451352)) (node (lf 122606352326807) (lf 876611) (lf 70926889492573) (lf 1144013269855240244)) (node (lf 90068884478223274941366282) (lf 8255168603) (lf 3227925) (lf 16577708126))) (node (node (node (lf 4899282969) (lf 130852890460196) (lf 4899282969) (lf 4899282969)) (lf 8120639529) (lf 62129454243913) (lf 3244399)) (node (node (lf 12416458905) (lf 8781496940485470027802) (lf 12416458905) (lf 12416458905)) (lf 106115691421857) (lf 70926083956785) (lf 864776897878818844)) (node (lf 12953329817) (lf 1958111) (lf 9445872513899808129212) (lf 1026930673720262728)) (node (lf 130304812884133) (lf 52232909938719) (lf 3326245) (lf 81373390077966))) (node (node (node (lf 663601) (lf 120958090969136) (lf 663601) (lf 663601)) (lf 855787295844221082) (lf 1117020816129425608) (lf 3424633)) (node (lf 51129505521691) (lf 97926681115943859833552900) (lf 7852433461) (lf 8412616109902717845544)) (node (lf 8412526040113757855906) (lf 14295916741) (lf 70927023743041) (lf 1144040757645934694)) (node (lf 97318524526761) (lf 2105505) (lf 3547567) (lf 84672327663636)))) (node (node (node (node (lf 1335429) (lf 108861986488346) (lf 1335429) (lf 1335429)) (lf 33538661720085) (lf 130307497681061) (lf 3244369)) (node (node (lf 29139004497941) (lf 140750642741316) (lf 29139004497941) (lf 29139004497941)) (lf 139101174472891) (lf 138554371768492) (lf 139646433361931)) (node (lf 990895282651873428) (lf 13490512069) (lf 17249018089) (lf 1135001672419770412)) (node (lf 128104984289447) (lf 2040021) (lf 3227913) (lf 12013928496))) (node (node (node (lf 581639) (lf 127554087092256) (lf 581639) (lf 581639)) (lf 1564857) (lf 131407277777063) (lf 3391845)) (node (node (lf 2080579607) (lf 129757136912476) (lf 2080579607) (lf 2080579607)) (lf 12953575583) (lf 70926084202601) (lf 7379472334386467536924)) (node (lf 122606218076303) (lf 6241787981) (lf 114852675792889672658288700) (lf 9298059835337991585850)) (node (lf 1417261) (lf 1810525) (lf 3162395) (lf 15972810803))) (node (node (node (lf 352267) (lf 13288128554) (lf 352267) (lf 352267)) (lf 12416622745) (lf 57731273269289) (lf 3342703)) (node (node (lf 50031738707987) (lf 8117360116132747804708) (lf 50031738707987) (lf 50031738707987)) (lf 141300197728433) (lf 2056437) (lf 1134992876326748188)) (node (lf 15235063971) (lf 7583965257) (lf 141304358985951) (lf 1117002666804641864)) (node (lf 61026184060971) (lf 14967087265) (lf 3260715) (lf 9529802766))) (node (node (node (lf 5570207763) (lf 130853695766576) (lf 5570207763) (lf 5570207763)) (lf 1548349) (lf 1117020815994978472) (lf 3375485)) (node (lf 33537319477269) (lf 1026937276696404100) (lf 16980549861) (lf 1026913081534218280)) (node (lf 8412526040113757855876) (lf 14832804037) (lf 70926621089857) (lf 9372081032898448162936)) (node (lf 864788446912544936) (lf 15504007331) (lf 3260741) (lf 96766955749396))))) (node (node (node (node (node (lf 155653) (lf 120956211920916) (lf 155653) (lf 155653)) (lf 1466419) (lf 59930430971973) (lf 3227975)) (node (node (lf 14161191059) (lf 120958896275516) (lf 14161191059) (lf 14161191059)) (lf 33539064504365) (lf 7181459499) (lf 1135002771931029550)) (node (lf 103914654638235) (lf 1646665) (lf 991351) (lf 1134999473396514856)) (node (lf 15503515811) (lf 121510330671253) (lf 1157564759124410560) (lf 16577052686))) (node (node (node (lf 1089541) (lf 129752707727386) (lf 1089541) (lf 1089541)) (lf 103916265447573) (lf 128108474179749) (lf 3178845)) (node (node (lf 83417800140907063963435012) (lf 129755660517446) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 139100905971869) (lf 69826572574827) (lf 6641584554839210524696)) (node (lf 52229017165839) (lf 15638077641) (lf 16980598971) (lf 9371846805035894243374)) (node (lf 8560118009301034123428) (lf 2039961) (lf 3260687) (lf 13959299123))) (node (node (node (lf 204807) (lf 96768029491236) (lf 204807) (lf 204807)) (lf 1466519) (lf 9076870067985174806694) (lf 3195245)) (node (node (lf 1253401) (lf 130856782774366) (lf 1253401) (lf 1253401)) (lf 17114325167) (lf 62129722695761) (lf 7379508363183486566428)) (node (lf 35736342749209) (lf 1712327) (lf 141304224653501) (lf 1116998268758130752)) (node (lf 59927477723179) (lf 105181121517887267174711324) (lf 3326235) (lf 98417028448288))) (node (node (node (lf 11745353871) (lf 15838576682) (lf 11745353871) (lf 11745353871)) (lf 1531963) (lf 66527500738601) (lf 3391859)) (node (node (lf 86871888846994) (lf 8560280138883256778800) (lf 86871888846994) (lf 86871888846994)) (lf 565315) (lf 2056371) (lf 8486285987109820284958)) (node (lf 88255274414891845003001860) (lf 1744981) (lf 9408965512754617893054) (lf 1144031961552912470)) (node (lf 131403519221927) (lf 17248805025) (lf 3440955) (lf 114358739402766)))) (node (node (node (node (lf 548871) (lf 130851816718356) (lf 548871) (lf 548871)) (lf 417811) (lf 59930162274341) (lf 3195211)) (node (node (lf 1220629) (lf 140750105870396) (lf 1220629) (lf 1220629)) (lf 35738221977645) (lf 110016824881924623630630956) (lf 1144013269854871604)) (node (lf 121508719730843) (lf 57729796874311) (lf 2089207) (lf 810742498443296812)) (node (lf 2751782949) (lf 52232641372183) (lf 3260675) (lf 10737836064))) (node (node (node (lf 2483200005) (lf 96767761055776) (lf 2483200005) (lf 2483200005)) (lf 6936804533563976614036) (lf 9003074085041039229124) (lf 3293533)) (node (node (lf 83418980840616371656237060) (lf 122059750096976) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 9298023808194401697948) (lf 13503521126143666995246) (lf 9371756720948718764056)) (node (lf 105014166282395) (lf 876621) (lf 70926889607261) (lf 837768494254080052)) (node (lf 32438747504683) (lf 8255152219) (lf 3490067) (lf 14765416540))) (node (node (node (lf 335897) (lf 120957285662756) (lf 335897) (lf 335897)) (lf 4362543157) (lf 57731273498697) (lf 3342701)) (node (node (lf 10805780631) (lf 130857722298476) (lf 10805780631) (lf 10805780631)) (lf 70922862567457) (lf 70926084153425) (lf 7084387479601361141788)) (node (lf 12953329823) (lf 1827015) (lf 139104127525053) (lf 9372062987713613070400)) (node (lf 103915728511141) (lf 139103053717661) (lf 3227941) (lf 1112503470323793988))) (node (node (node (lf 663567) (lf 107763951239216) (lf 663567) (lf 663567)) (lf 94905178124558541550665754) (lf 108807456308923179341512744) (lf 3252619)) (node (node (lf 1286173) (lf 8560226106682844512324) (lf 1286173) (lf 1286173)) (lf 97926090784102505085681668) (lf 8121131093) (lf 6862999535715749363752)) (node (lf 125906229469349) (lf 64327135043605) (lf 70927023841345) (lf 1144039658134306916)) (node (lf 1071961176664227982) (lf 17248788641) (lf 3350935) (lf 129751902421006)))) (node (node (node (node (lf 77978150488493595035746308) (lf 96767358402586) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1466515) (lf 128108474425541) (lf 3342667)) (node (node (lf 29139004465171) (lf 122058944790596) (lf 29139004465171) (lf 29139004465171)) (lf 68723570810909) (lf 110016824881924623227781164) (lf 109958679560259)) (node (lf 121508719730837) (lf 5436416069) (lf 13872528070710259515496) (lf 8486403088396713525292)) (node (lf 7046832169) (lf 1761481) (lf 3383707) (lf 12013830180))) (node (node (node (lf 13221666949) (lf 114359947362336) (lf 13221666949) (lf 13221666949)) (lf 9002857884217955877012) (lf 61029808365639) (lf 3318163)) (node (node (lf 7822230218758660702340) (lf 140751448047696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4362592287) (lf 70926084202605) (lf 6641602571436743295004)) (node (lf 105014166282383) (lf 876635) (lf 70926889492541) (lf 8486403096093294919738)) (node (lf 90068884532267570048622602) (lf 6376087579) (lf 3277077) (lf 15570722920))) (node (node (node (lf 9740205152083657146372) (lf 11811553322) (lf 9740205152083657146372) (lf 9740205152083657146372)) (lf 8120639513) (lf 62129454243881) (lf 3260783)) (node (node (lf 828750302635278484) (lf 8117504225823265783834) (lf 828750302635278484) (lf 828750302635278484)) (lf 106115691323553) (lf 111225344864161882050265136) (lf 900805694897848348)) (node (lf 864779649745649816) (lf 1826959) (lf 9445872510601273245884) (lf 9150611991234194735176)) (node (lf 129754989985965) (lf 1576329145188302878) (lf 3162411) (lf 84671925010446))) (node (node (node (lf 1204243) (lf 122057602613296) (lf 1204243) (lf 1204243)) (lf 1126004373065261234) (lf 1117020816129425576) (lf 3449251)) (node (lf 33537051025429) (lf 125358554284229) (lf 16980582645) (lf 8486403086197690269736)) (node (lf 8412490009117514285188) (lf 14295916693) (lf 70926889590897) (lf 1135043453861691504)) (node (lf 106114751783085) (lf 1153043565163184288) (lf 3178821) (lf 87970862596116)))) (node (node (node (node (lf 1204359) (lf 114359544709146) (lf 1204359) (lf 1204359)) (lf 64325524299813) (lf 134706081112293) (lf 3260753)) (node (node (lf 46731190542357) (lf 114362497499206) (lf 46731190542357) (lf 46731190542357)) (lf 139100906021045) (lf 15906668716) (lf 139646433361987)) (node (lf 990895282853224596) (lf 128106595147973) (lf 16712016057) (lf 1144008871808729132)) (node (lf 101716705222821) (lf 1745049) (lf 3293449) (lf 12617932860))) (node (node (node (lf 4764852231) (lf 129753110380576) (lf 4764852231) (lf 4764852231)) (lf 1515687) (lf 9076870068535266394310) (lf 3408231)) (node (node (lf 5838675991) (lf 130856648556636) (lf 5838675991) (lf 5838675991)) (lf 17114341567) (lf 62129856913489) (lf 774704905331245084)) (node (lf 8191210140627843072142) (lf 7315529805) (lf 139105067180253) (lf 9371846811632964010042)) (node (lf 26941055131685) (lf 68725718491165) (lf 3195163) (lf 15973376110))) (node (node (node (lf 1171471) (lf 13959299114) (lf 1171471) (lf 1171471)) (lf 16711622837) (lf 66528037642341) (lf 3375473)) (node (node (lf 85232590831888008332066826) (lf 7674728330355460833316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 141300197728417) (lf 2007267) (lf 1144000075715706908)) (node (lf 1351717) (lf 1513271052884082760) (lf 140204578824415) (lf 1135017065582559304)) (node (lf 61026049810471) (lf 1827025) (lf 3309867) (lf 96766553096206))) (node (node (node (lf 5570256915) (lf 140749300564016) (lf 5570256915) (lf 5570256915)) (lf 35738222026805) (lf 7449976939) (lf 3416479)) (node (lf 51129505521685) (lf 125358554259588) (lf 16980549845) (lf 9150611973642008690728)) (node (lf 6912598055) (lf 14832803989) (lf 14167680482238421467248) (lf 1466487)) (node (lf 97318457409704) (lf 126459139874978) (lf 3293509) (lf 103364025614356))))) (node (node (node (node (node (lf 286725) (lf 122055723565076) (lf 286725) (lf 286725)) (lf 434227) (lf 59930430971941) (lf 3293511)) (node (node (lf 10403111059) (lf 122058407919676) (lf 10403111059) (lf 10403111059)) (lf 33539064504349) (lf 8255266859) (lf 1144009971319988270)) (node (lf 121506840682651) (lf 44535120453701) (lf 974951) (lf 1144006672785473576)) (node (lf 15503581351) (lf 134704470204565) (lf 3162371) (lf 12013699092))) (node (node (node (lf 172037) (lf 130852219371546) (lf 172037) (lf 172037)) (lf 103915996881045) (lf 134706081079493) (lf 3195229)) (node (node (lf 83418980732527781374738436) (lf 130855172161606) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 139100905906333) (lf 69826572574823) (lf 9371702677753190219800)) (node (lf 52228882915343) (lf 1044949476249747652) (lf 17114816699) (lf 1144009971320356910)) (node (lf 1044931881915957412) (lf 1117010369560772760) (lf 3326223) (lf 13960110160))) (node (node (node (lf 335879) (lf 107763145932836) (lf 335879) (lf 335879)) (lf 1564839) (lf 1908841) (lf 3244397)) (node (node (lf 2214797333) (lf 140752387571806) (lf 2214797333) (lf 2214797333)) (lf 17114325151) (lf 62129722695729) (lf 8412526031313100505116)) (node (lf 4362346525) (lf 1827025) (lf 141304224522429) (lf 1135012667536048192)) (node (lf 59926672416805) (lf 12839492372788570325020) (lf 3277089) (lf 891811143248035872))) (node (node (node (lf 95668115988614) (lf 15972810794) (lf 95668115988614) (lf 95668115988614)) (lf 34638710399019) (lf 66528037642313) (lf 3473779)) (node (node (lf 102265185861787) (lf 8781695110963702595632) (lf 102265185861787) (lf 102265185861787)) (lf 581699) (lf 1859763) (lf 783713204097630238)) (node (lf 88255274414894044026257412) (lf 51132995625029) (lf 2105473) (lf 1035953266137808996)) (node (lf 105015240155279) (lf 1810641) (lf 3244349) (lf 120955809267726)))) (node (node (node (node (lf 286739) (lf 87971265249306) (lf 286739) (lf 286739)) (lf 1482931) (lf 64328208785445) (lf 3244363)) (node (node (lf 15944596496403) (lf 108864805060676) (lf 15944596496403) (lf 15944596496403)) (lf 35738221977629) (lf 110016382146554406048989228) (lf 1144019866924638272)) (node (lf 103914654638229) (lf 5436416071) (lf 2023655) (lf 7084387488397454164012)) (node (lf 3288670245) (lf 12618104422856248672278) (lf 3293443) (lf 12013797408))) (node (node (node (lf 4630683653) (lf 103364830920736) (lf 4630683653) (lf 4630683653)) (lf 9002857885867424759972) (lf 9003056068993060733092) (lf 3162463)) (node (node (lf 6641530511650192507012) (lf 127557308317776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9298023808194401632412) (lf 13503584177088541573166) (lf 7379535382582227583000)) (node (lf 122606352326811) (lf 630795) (lf 68727731888189) (lf 900818889037381684)) (node (lf 32438747488291) (lf 6241869851) (lf 3522835) (lf 16577691740))) (node (node (node (lf 598041) (lf 122056797306916) (lf 598041) (lf 598041)) (lf 3825639449) (lf 57731273498665) (lf 3162479)) (node (node (lf 101715631349909) (lf 140753327095916) (lf 101715631349909) (lf 101715631349909)) (lf 96716463925156082222497824) (lf 70926084153393) (lf 7379535384781250838556)) (node (lf 10805813401) (lf 1958087) (lf 9445872513900345131228) (lf 9372081002112122585152)) (node (lf 130304007577765) (lf 138553297895580) (lf 3260709) (lf 999907980940656710))) (node (node (node (lf 401441) (lf 108863462883376) (lf 401441) (lf 401441)) (lf 105016045559963) (lf 136904835899561) (lf 3375481)) (node (node (lf 18143888236565) (lf 8191291226307494019142) (lf 18143888236565) (lf 18143888236565)) (lf 97926681079912863791333380) (lf 8121131061) (lf 7379535391378320605224)) (node (lf 125905424130181) (lf 12544308438262509879316) (lf 70927023808625) (lf 1117019159479058534)) (node (lf 1450033) (lf 2105553) (lf 3408193) (lf 130851414065166)))) (node (node (node (node (lf 1106053) (lf 103364428267546) (lf 1106053) (lf 1106053)) (lf 1482805) (lf 128108474425509) (lf 3178833)) (node (node (lf 46731190509587) (lf 127556503011396) (lf 46731190509587) (lf 46731190509587)) (lf 95509714830349899516968988) (lf 139104127590573) (lf 138546787516427)) (node (lf 990879889489084564) (lf 7047028805) (lf 13872496543863466164280) (lf 1035922479812231212)) (node (lf 97318121824421) (lf 1761433) (lf 3178761) (lf 1466410))) (node (node (node (lf 13221798021) (lf 120957017227296) (lf 13221798021) (lf 13221798021)) (lf 93696104730989123072213014) (lf 108203214782563847118798886) (lf 3342687)) (node (node (lf 7822230220957683957892) (lf 122060555403356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953575611) (lf 62129856946257) (lf 6862963500321660567580)) (node (lf 87421577519247) (lf 12175328519691929403402) (lf 70926889361469) (lf 900822187572265018)) (node (lf 90068884532266470469812234) (lf 6107586587) (lf 3293461) (lf 16577790056))) (node (node (node (lf 122891) (lf 12616957994) (lf 122891) (lf 122891)) (lf 12953526453) (lf 66527500755017) (lf 3285391)) (node (node (lf 1269787) (lf 8191291202118238208026) (lf 1269787) (lf 1269787)) (lf 106115557171377) (lf 111225898279994892218925104) (lf 9371846795140289593372)) (node (lf 2885984291) (lf 1958031) (lf 2089087) (lf 1035937872975020104)) (node (lf 129754989961380) (lf 17114587295) (lf 3195179) (lf 87970459942926))) (node (node (node (lf 1543675923) (lf 127555160834096) (lf 1543675923) (lf 1543675923)) (lf 1126003273486450842) (lf 1049465172316979368) (lf 3187075)) (node (lf 51129237069845) (lf 116561655931012) (lf 16712114405) (lf 9150485872852442087464)) (node (lf 8412526037914533249156) (lf 121510330785941) (lf 70926889590849) (lf 1144050653250650224)) (node (lf 106114751766697) (lf 6913040483) (lf 3195205) (lf 90169885884436)))) (node (node (node (node (lf 1335431) (lf 120956614574106) (lf 1335431) (lf 1335431)) (lf 93091568025198314593337364) (lf 130307766132933) (lf 3293521)) (node (node (lf 46732801155093) (lf 120959567364166) (lf 46732801155093) (lf 46732801155093)) (lf 139100906021037) (lf 16913375404) (lf 1144050653250650179)) (node (lf 1302559) (lf 14027399365) (lf 9445854497302812360888) (lf 864786793483468846)) (node (lf 128104984289445) (lf 14295834777) (lf 3326217) (lf 13154803780))) (node (node (node (lf 10134610055) (lf 130852622024736) (lf 10134610055) (lf 10134610055)) (lf 2023609) (lf 9076870068535266394278) (lf 3457383)) (node (node (lf 5838659603) (lf 140752253354076) (lf 5838659603) (lf 5838659603)) (lf 12819325103) (lf 70926084202577) (lf 9371720694350722990108)) (node (lf 1318945) (lf 6241755205) (lf 139105067180221) (lf 1144016568390123578)) (node (lf 59926672416811) (lf 12839492372788973043788) (lf 3244315) (lf 15972884590))) (node (node (node (lf 3154370575) (lf 14764703786) (lf 3154370575) (lf 3154370575)) (lf 16711688377) (lf 62129454227529) (lf 3441009)) (node (node (lf 85232590957989897477251082) (lf 8117504231320823922724) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 106115288670369) (lf 2007219) (lf 9298275991627431346204)) (node (lf 29140078370853) (lf 5839167571) (lf 9445881521099734106334) (lf 1144024264971518024)) (node (lf 61027123585067) (lf 2105567) (lf 3326251) (lf 103363622961166))) (node (node (node (lf 82814444134824463330082835) (lf 107764756545596) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35738222026797) (lf 7315742763) (lf 3277185)) (node (lf 51131384602653) (lf 1630279) (lf 16980549813) (lf 1035920280788975656)) (node (lf 11745435815) (lf 16443416773) (lf 14167680482238421401664) (lf 9529876494)) (node (lf 105564995961004) (lf 1876069) (lf 3342661) (lf 107762072190996))))) (node (node (node (node (node (lf 155655) (lf 127553281785876) (lf 155655) (lf 155655)) (lf 483379) (lf 57731139018789) (lf 3342663)) (node (node (lf 14161207443) (lf 127555966140476) (lf 14161207443) (lf 14161207443)) (lf 68723570860085) (lf 1941613) (lf 837768491234181172)) (node (lf 103914386186389) (lf 57729259987013) (lf 974935) (lf 6862999537914772619308)) (node (lf 8486285992611741450374) (lf 1761367) (lf 3195139) (lf 12013748250))) (node (node (node (lf 303109) (lf 90170691190816) (lf 303109) (lf 303109)) (lf 134702859460757) (lf 134706081079461) (lf 3244381)) (node (node (lf 83418980840616371656237074) (lf 140750776959046) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 7084401006900703232156) (lf 62129856897071) (lf 9371720692151699734552)) (node (lf 88521357615255) (lf 630851) (lf 139654890217658) (lf 7084387492795500675124)) (node (lf 1044936279962468516) (lf 6376104027) (lf 3391763) (lf 13959618640))) (node (node (node (lf 598023) (lf 108862657576996) (lf 598023) (lf 598023)) (lf 9076653869361316282518) (lf 62129454243941) (lf 3260781)) (node (node (lf 10330428900450345598996) (lf 130857453863016) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1581121) (lf 70926084186193) (lf 810733702350274588)) (node (lf 10625612834976808796184) (lf 1958097) (lf 139104664527069) (lf 1144019866925006912)) (node (lf 59927477755949) (lf 16980353237) (lf 3178789) (lf 1071955128343183392))) (node (node (node (lf 270351) (lf 17180917802) (lf 270351) (lf 270351)) (lf 33539064422427) (lf 66528037642281) (lf 3506547)) (node (node (lf 102265051635858) (lf 7674737355146901635140) (lf 102265051635858) (lf 102265051635858)) (lf 1613893) (lf 9224480056518695862450) (lf 9371729702649489375262)) (node (lf 88255274414894044227608580) (lf 64327672045637) (lf 70927023841401) (lf 9150621013826612281444)) (node (lf 131404458762415) (lf 2105565) (lf 3277117) (lf 122055320911886)))) (node (node (node (node (lf 548883) (lf 90170288537626) (lf 548883) (lf 548883)) (lf 1532083) (lf 107598678076773038304280644) (lf 3260747)) (node (node (lf 29138736029715) (lf 114362363281476) (lf 29138736029715) (lf 29138736029715)) (lf 35738221912093) (lf 110016824881924623630434348) (lf 1035937872303685643)) (node (lf 121506840682645) (lf 7047028807) (lf 2023639) (lf 837764096207568940)) (node (lf 3825541157) (lf 14430134423) (lf 3318163) (lf 10738393120))) (node (node (node (lf 4630814725) (lf 107762877497376) (lf 4630814725) (lf 4630814725)) (lf 9002857885867424759956) (lf 1892455) (lf 3211615)) (node (node (lf 7822122132367603810436) (lf 129756331606096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 9298010295745849426076) (lf 139654017630382) (lf 1116976278525575192)) (node (lf 88521357582479) (lf 745539) (lf 70926889558125) (lf 954862084565925940)) (node (lf 90067113590792198824411146) (lf 6376087635) (lf 3195157) (lf 14899634270))) (node (node (node (lf 598057) (lf 127554355527716) (lf 598057) (lf 598057)) (lf 8120705081) (lf 66528037642343) (lf 3211631)) (node (node (lf 10805780629) (lf 140753461313646) (lf 10805780629) (lf 10805780629)) (lf 96718788228420168508112928) (lf 62129454063665) (lf 837755300114546716)) (node (lf 12953329821) (lf 1630351) (lf 9445872513900345000124) (lf 8486529204579442917448)) (node (lf 130304812916909) (lf 1826911) (lf 3309861) (lf 1071965574978715718))) (node (node (node (lf 663585) (lf 114361021104176) (lf 663585) (lf 663585)) (lf 138001394393243) (lf 128108474212521) (lf 3408249)) (node (node (lf 33537319477275) (lf 8781695128555888640080) (lf 33537319477275) (lf 33537319477275)) (lf 97926681115941660810297348) (lf 8389566517) (lf 864783494948585512)) (node (lf 6641602578041397330052) (lf 14832804051) (lf 70927023808577) (lf 1135033558256975974)) (node (lf 26941189365801) (lf 1712289) (lf 3440961) (lf 140747018862606)))) (node (node (node (node (lf 1204357) (lf 107762474844186) (lf 1204357) (lf 1204357)) (lf 33538930286629) (lf 130307497681093) (lf 3211601)) (node (node (lf 46732801122323) (lf 130855037943876) (lf 46732801122323) (lf 46732801122323)) (lf 106115557187765) (lf 16913375460) (lf 138546787516483)) (node (lf 990895282853224602) (lf 7047094345) (lf 13872528070710259417144) (lf 1116987273641852972)) (node (lf 128104447402149) (lf 1745097) (lf 3211529) (lf 2023466))) (node (node (node (lf 122887) (lf 122056528871456) (lf 122887) (lf 122887)) (lf 1515699) (lf 131407277777123) (lf 3514795)) (node (node (lf 7822230220957885309060) (lf 127558113624156) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12953575599) (lf 62129856946225) (lf 7084324429206577840156)) (node (lf 105014032031887) (lf 5436448837) (lf 68726792364093) (lf 9150485882748046737466)) (node (lf 90068884532267569981440010) (lf 8255135771) (lf 3408153) (lf 15839158380))) (node (node (node (lf 221195) (lf 13153894442) (lf 221195) (lf 221195)) (lf 12416622761) (lf 66527500754985) (lf 3309935)) (node (node (lf 32437673631771) (lf 7674638258362913259556) (lf 32437673631771) (lf 32437673631771)) (lf 106115557105825) (lf 111830139851395718072385586) (lf 1116978477548830748)) (node (lf 11208532131) (lf 1712209) (lf 70927023726687) (lf 9150620998433449492552)) (node (lf 1433647) (lf 1827037) (lf 3244331) (lf 90169483231246))) (node (node (node (lf 1812111379) (lf 129754184122416) (lf 1812111379) (lf 1812111379)) (lf 1126004372998078618) (lf 1117020816129196200) (lf 3219847)) (node (lf 51131384569883) (lf 125357748953220) (lf 16712114357) (lf 8486529186987256873000)) (node (lf 8412526040113556504708) (lf 117112149942421) (lf 70926889525313) (lf 1144052852273938544)) (node (lf 864788446912544936) (lf 15504023779) (lf 3227973) (lf 9932455956)))) (node (node (node (node (lf 1335443) (lf 122056126218266) (lf 1335443) (lf 1335443)) (lf 93091568007182266614972436) (lf 130307766132901) (lf 3490133)) (node (node (lf 46731190509573) (lf 122059079008326) (lf 46731190509573) (lf 46731190509573)) (lf 139101174472885) (lf 1957999) (lf 6346382606463792283672)) (node (lf 34636831121435) (lf 128107132035269) (lf 2056315) (lf 8486403089496225153070)) (node (lf 128105521160357) (lf 2040009) (lf 3162383) (lf 13289021510))) (node (node (node (lf 11208351879) (lf 140748226822176) (lf 11208351879) (lf 11208351879)) (lf 1564851) (lf 9076843046387410583718) (lf 3309929)) (node (node (lf 14429708439) (lf 127558247841886) (lf 14429708439) (lf 14429708439)) (lf 12819325087) (lf 70926084202545) (lf 6862999529118679597084)) (node (lf 2214846493) (lf 7315497029) (lf 139105067049149) (lf 900825486107148352)) (node (lf 33538124898341) (lf 12839352759550854397980) (lf 3277083) (lf 16577839214))) (node (node (node (lf 9961448981879698046982) (lf 14898937898) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 12416524441) (lf 62129454227497) (lf 3482023)) (node (node (lf 85232590957988797898440714) (lf 8560226095687728234544) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 141300197630113) (lf 2056439) (lf 9372080982320913285148)) (node (lf 88253503491431971867082756) (lf 6107586579) (lf 9445881521099733975230) (lf 9372081006510169096264)) (node (lf 61026049810447) (lf 1826977) (lf 3391797) (lf 107761669537806))) (node (node (node (lf 10134659219) (lf 108864268189756) (lf 10134659219) (lf 10134659219)) (lf 35738222026781) (lf 8255299691) (lf 3309953)) (node (lf 51131384569877) (lf 12027664485213765386246) (lf 16443547829) (lf 9150620980841263448104)) (node (lf 15503532199) (lf 14295802005) (lf 14167680482238152966208) (lf 12013649934)) (node (lf 105564995961000) (lf 59930162520133) (lf 3162439) (lf 108861583835156))))))
set_option maxRecDepth 524288 in
private def p17633 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xda44c089a78c5225b24d2c5d305d9036e03b80da930300b44c0445f83be117a4d1c9070669268618c82f491ef102c23d88f6933f0d8427349558212020407340db82420ecc06d461f890206c21dbc13712a90ed607381370bd50db61da83b706da187c3064525839a05c2160c2c10a4a09ca4cec03313370dfc17a4999806208b24cbc47b094e12324cac4290dfd264e1bd80b0932302b4057898f8a0208b24c6c529077919de24081550ced262e24085e093130ff41764987806202ba4adc01f02e508be2148952816f256c11740b1816e005c058453b8a76139a33dc1290cf5261615e85ea927700cc49d45b58bb616d24c0c33d1301260e20382ec93030da4175497f806a10a417d497d86420bda4bdc2c10a4a158a493c41b124d25e61fb843c92ef00f4123497586fe0bea047c08f00a525ce2df833492e3066c100496f8766184c2e180da86e30dc41be84e692db0e9c1df4969880e0c1c4b4496b8bfe17ca4b4c2ed086217cc2ff830092cf0b4c0ab81ea92cb107c24d49638852126a27dc4fb0a9d16562ff859492c3107424d495980ee03d406d445f80be117c0d8494382aa06c249ec5f3075a16a2491c08f02bd242623e81550b22184a47dc30905d519fe0d8867d8bba184a33dc101127d19de0ef81b08ceb0e9c3094673875a03721bbc37709cd19ae01982fa8c6f040431b42f186d20bc2334c6570955199e2e583ad01be003c2d44665875a198e03b80de8cab10c4180463f8956195c302443780660e0c17d40cd8192033412343fb886e0fea31bc081015d17c60ce82008a2f0b8c31f4505862a24f20d7c059035d06d602c81b4886b141421a42eb85c60baa0dbc059036d06ce02c81b28a0f016447d42ef85c60bba178c2e305e10bb617182ec871b141c1c645158a06145a225c5030a29037e02b80de81bb015c06e430185ca0c0210fc4490895036e02b80da840b081410f405f80aa017a17fc2e505fd17ae10789428b4f17c42d3407d8ce601f22c8c5eb0b2117a62f585e88bbb17ac2ee45d18bd617422e1c5eb0b8516962f585a48bc319dc2f045878cee161a2e4c6770b9116ae31b85aa8c3f18dc30f464d8cf6198a2c5c67b0b1518e633d86388c6718cc33f462d8caa19f22c4c66b0b11180e33586028b5319d42d445858cea1612308c6750c99183e33a862c89af19a426b460d8cce135a305c66509ad0cd630783348c13183419a45e18c160cd22d6c611066916a63048334846b178411a407d8b5201f22d5c5ab00f9169e2d6807c8b17169c03e40138b16004a2c3c587002516462c880128b1b163400945898b12004a2c2c585002514361718315080600a419f895884c3098449141a98a1a06a22aec3151211142e285855c84ef083c13b45638a16158a28ec5090a3915862858560845f0834117443f8a1a10fa221c50d088510ee286843a91e71434479443d8a1a10f2220c50d088118c632a86308caf18cc32b495f86f20bea4aec5570959256e018817292b30bb44abc90d091916762f5859c833f14dc1e04179833e091a0b8c179003205c24aac135048d25364a688328b7719dc2dd4953806a0bda314c6290caa17e24a2c537091d174e4a285d284e7083c1394951842a02ca331c66309ad007600e8172929f0f5c455494d81de206a4a5c26710b525261df89478c4a185a321c6430cee185a2d7c6770b5d16c633585b08b7316e44a2c6750be5250e291827292830d8c1e145e78caa179a2e2c6550b89189633b8624927f0204071493d8052101c0c8863f8c7e0bb22dfc6550b7d24ee067837f015d07de0e581f69273033c1bf8081006602ba315c48f0c9218aa49bc2130422008249ac03307060bd2499c12f0266091a324c6330c9124c601a82f88abf142c160855e8c27184c19a492f8bea185a2ccc66b0b3109ae33b8642840f081c135492d8a12098428e45f58cee17d2495c5ff0c8117b604e821c859b17b41664929819e02ba493c41109cd244e28482611225249604c86618cc20872491c50908da1472490c4fd0461247e07f881c843b081410e491d8a1614842ae491b80d61f9248cc20d053e095427e822e8bdf17bc338c6730ce113e627c854e84670834119491786f602d232fc4fd0a9d18f632f863c922b142427b825b0a3919862db80c68b27164c33084d68b6f16dc2efc67b0bbd157e292855e922713cc28e4911861a2232116c20d045908c61068230921f243c3b9c06b00d221ba2d9c7d700d621220c3c157030d154e32a85b28457083411545518aa613642a84275841e148c13a4271841e09c21fcc7d500de1f8a0c1c50d03060fe421e47438e861dcc2b587748c7f17ec235858f8b1e18fa487c7e300e21f6a486c6450bef19ac2fb42e1848a0b820d4c17f088106960d2823b035106c602c81b0921719d42e9490985c60cfc201802905d9241e32a8628920b0b8c20582ec92070b8c19f840b005e0bb22edc58f0bb5240601782e305da059447fc5fb0b9f18cc2e748fd868e0d240f545d58cee175222fc45f0ba923ee24081d9036123e62e385ff8cea17fa47bc4b7091923d623e848c8dff073424d459f8cea167a2e5c6750b71117e33b85a082db19ac2e5416982d205b40104447888e1db422f86fe888f111c22687008897111c225875891e705fc21e48f183420664123443587ea10d2289c5030a25) (q (ReplayFast.packedGroup 6 0x23de17188f6833f188c0cf4539842a02aa1d7c1d908fa06f402c84b705c609e408580e504c6279c2ed890b0baa16b4320864f075e0ec4246848f12ba102429c4197936a18520bcc19702f106064ad80e9057a060253bc057076625cc06d40ef81de27a2539c0fb14e529d6040810713fd29ce1b4896c94e320cc036886e94b3015c52c4a6f862622b4183889a923305c448c820092b7005c4ad41178236293c08b4a6d803603a2535c225021a29a616b82b094cf04a40724a6583ca04cc0324a63930216e44ac4a6185ba06841004a5f839e152c24c4a5d880e05543334a5b839e152230fc1550c3d24fe25d835a876b02041da893e94b30ecc2d44a57874e12042d44a438072290a110c19b044123561d683a711a929561d9812101b9294e109820f01cd294604081070062089405a4987819e261a110c22102e1293e04080e8845b13fc116450f8552040c13b442d89b2138421640bf8a1e02fc1234a4d821a03340a94a4b826a23c2524c92f05d9283e21884b90aae1dc24dbc22502e1199e01789b68abf03dc333428f923a157a13fc28f04fd26d619d89fa8de70934379498b80b2262a4b4c02f12d100461d68a0e801f004400744c5837a13124abc1cd12c901f6105807c8b57082c2d545a78416169a2c5c20b0b150bc601682f08ccb00cc4da44f581ea199214fc33f12ae0bb212ac29f04a9098627a8260948f193c2564a45890206d205bc0b702e1290e183865494830c24176416f806205ba51fc423126128f62a980129477042449f4a39861a239a51bc10b079924be497835a935303ec4d44a35820609b409580e0946704b408180e28cf30c1448145398b2619e429c40db81da036a4e9c02713a50c7e18f8a318846254a517c2e5144528b618789d094570ff417949d38322274a4bac03312e928a620e8970944f0c7c20e82f6936f26dc1764a2586120bfa511c3a70b5128861878654943f0a744c249b980ae099c24089b8943b0204070455f8ac2157c15d82ac9437173c2c6425584aa286627e822c942f20a40e0883a942b01ac3ee42c3858615824eac2bd04ed13de01589d4835f242c2e581b3035e0ccc00680de8463095c27f816b0461096e12d84f70459284e2a1849c8a93152c24e450782aa141a020c54909cd0086020802093cf12044f3425984b208aa4fcc33913f1199e02b82670902199a4a3c9470781275e4eb835a8cb30794065401d802a007231fc63f11cd16562ee865887ef0fdc21d43318b2a014a197c0c302a5003e197800f0662283c13385c11423176c0da4a0f84ce03dc06f4a0d810a049c071416f844a05ba505c107137519be240866e9413109c20c84e6940f0cdc4c0892f138d131623e84c493d3015c23e81c304ce0cd42d685bf0bb6037c0068936833f03f41d38341033d2666014831313d125c6190837905e5239e01c83008e4f0bac31483bc8e1b107c24c47098a86126216ac2d512e1031e12680c68d6f02c404084f704b62664057466f8aae12a231cc0c504321a82215c44b0c7219ba1eac54b0a9210aa162c3d5058a1582147c28f05220a243934493892609fc359827b0d6d09fe249827f050a1c22383c1cd09391ad619f8337115d124e35a8707051a1c32155c20f041a0aaa245c48b0656124a2a2c10f070600cc05a42db862e239a155c11105b615141554a058b9e057a47fc2ed02cf23fc0b3450585c61412501c8ad066e2252500c03b00bd239e18a830f11cd27fe01880ac93fb01fc05649fb88f616a24fcc3a70bc126be02c89ae93ef00ec18049f581ce0e1407149f38aae0f4a12fc25f034d27c616b81fc93df041407142ff80760bfa4f6c537078525661d6895893d70bac31483be93d30cdc175493788fa06d2289c03905fd10f62748512830b061421e4181804224dc0c08246934300cc4d049e783b206ca37ac3a7067216b2379c0b9018f027406346f193ce1bd437984490de1279e4f3846308ae1d3a4f3c757089a1d4a4f2c3a70781274617289d093c711ac4e0c58f0c090dde44083771381271e25e835a86ef01bc1bb4385857e17aa1bbc33705c60c0c1bb806b0fba2154416888300b20e143fd89e506b6185c4f1898b138d278e1d683a7102a278c44249e586aa222425e83f111150e1602c833705c626042f98355111212042d483a707be22121bbc3e9105903461c2837681970344065824693c704044dd49e1866a241c1de49df820204b449f49dd883a10da4edc19d039a08024e0c9c1064221f24ecc1550b0d275e2d4861493ab01dc1d6890893a7070419d84c308fa101424689cd0ba3174432549d18caa11ec4d849c38b1608d24a8c5c90b0e058c03989509383270c4e04525885214924e0c9c1110d273e2f580e8939b05540b049c18606220441689c10976222403583550fb9270644089c106720fa444149c190fe00e403589c10fb9272e30186188c3b192430e835a93930eb42f049c786aa22224b7c07712dd27061aa89c0938b18641ad49c380de22024e0c8890caa26fe2ff861506b5241601785d3067e24124dec5a10bea0baa4ddc139127d26e64b980de898b131428648f7838a23da4dac37f06420bd247bc47b136a23da4dbc8ff02c126d632485ac936711f42d449b18c0618224d7c47d0bc126861bf89a0935b11f40de81b0935711f40d849a7867a269c17549a9867a) (ReplayFast.packedGroup 6 0xff4206840101a6175c2cc860300a6239c0c4842f026f11d41cf847281a708640df8ac10c3e098c132826903b601d203cca3d158d01d6039807900ea03a43268135026e08d44788249031e08ac06986a283a702f40e942b983fa07ec03282b914951ace1318139149d100e20183491091100e5358a930612240c2f985ff11ce240c2fd864908160cfc1f28403038221744db86b29577099c5604a9394d60c2448185f30bfe239c55c89030bf61924205833f132e2aea535c845111e0f945354a2d807228b2535c891158a0d0417283ed07b6226444989e30c82295c42b49e3868229aa4b5c55d12d6290a4dbc53113dd100e48185fb0c92102c017833f136e265c20186b387da219a34fc00d036d19561f388b2880b10c4258830f032210144f188e686630c3c01c8191066219522f4ca930bd2122a12cc69f04b21aca27bc34100b213da566c1c31359178e52b8a74840f178c1034acb8432099c35f4ac9825203a2548c33b111d0c2e1858a90958f00ac07c821901452b160e08856958726b42f48a92958305545224abf8382273255ec47d10c92aee201885a950300bc5404ab98382216a3c4c7890f0e091a55bc7970f2a091a541c07701e62a0a55ac85b037e22022ddc5bb0c5e0f4a559c795037e1e6a4d2c02f134a187a558c837074e20d2557c833100222ac4d488a8955b0cdc19e88a882cf29fc20381669547132c1ad4a8b82522a2a4f3ca570c2914fe0e78aa280c7018c07440418a7e01021bac10d044a0a9a041c375010602ba334c225006219a2339c05d0ce50dbe1b78360923305c44ad89e68337066c0ca82468cd30bb417583fd06c619a21e1c3ad078501260e68918800f057c0038049014524660ce841f12321c32554c23b15512aae24b8a1901652aa611c81ea954f020408080e681bf037c00681b49477073c24d45eb8a6a279215fc95514760afc52f85eb092d1c260e78708878b14d41e240ad8102040405645ef883e24a2167c5ef059d2a961d9812513e512be21784ae9543078c55041bd842606f2551c2d9040117c616c85f09543079c1234a9f85da0bac1fe83630062072c11281130cd10e160c889cc870328ec4aa838507012a760e5810b12b6038a549c53305960a52545c10302a526b629989ac8443072c1104987820202044c34a758c4627922efc40b092107de16b81f6859b177c1664a71855a24841534a6b8a6226b2531c5f90aa602aa49ec93d130127be23d84b3091127b61d383bc93cf0a6c07349ad896626b24dbc4b313cd24a60e589b691ef0d8c31b44c585ae131228dc1cb14d5123e23d84b5091d123623d84b5091913f608e8a00898b072c10044b7884213f40b8447f8a620f021d8c51908f10ebe1128a74870304241e6436d84ce06ba197c10913750a661d6836c83df0da41d389ec83d30ad414c85ea83a716ac30641c7820a299a0e2c3fd08e106f610680b2830311fc1d885a8810b10bc51c4005800a2a4c1a781d280c30cbc02940059526192c17186b5115e21bc0028017010a075c03081c706aa22c423d84b7038a212401888010302206c4f781bd1151071e549812f86a622aa042c01500ca01861a988ab023a04a440d805707660d5445888f7109200c44008a6307d222a2002c12f00c22a4c32588af10de0d5445886b5010a04bc0eb8181103604a41c088ad069e0b8c00288a90cf620040dec9810be6061e52b885a830312dc23d82e300ae0ecc2f0864f12ba05e61f888b2825f192c54986b5115e21bc1aa88b1010a00a40978065003605e440d867b13de038c40088a9020613120bcc4b708f60b8c52c86410be60bac1b183e91152071c4c0888110020434494412f952621bc457864b00520d5445886b5010a0d3c44d81ef115a11ec25b81c510921ea43d282e3026604bc09481791036015c1d98a5914e217cc30082ed11ce0ff42178181007e061a0c0c9330a3611ca042c3df1155001654983551162226c457847b10de12dc32581d70c7e10cc0e288490f521e945458105010a299c15e81790772075c457886f116211ec25b81c510921ea43d187a70d6a216c0f481bd000a0ebc11d8180898b220425b847b130224340e34381898a216a114c381045202ca255c47b09552a0625a8a80953726043148a99875a0da407a83be95270c4c5494a978bc2193a549c07110ee192c1f488711526131c1f8887a95270cdc1718a95074e2a4a54ac3df10e526ce02c89b295270d6c30b89af10a52a46218846a951f043411280b0951b146c1234a8b825227ba111c10d04460e5c05842b7856e07a2248c33f05da24342484a8988f6288a538c47b0bc1192e3258a7085770aec2b044af83ae12ba543c12107660f4a542c51908e529e623e81bd091d295e02c8a5684a3094428b844a935b11ec247490582ea007c05a4669816a007c0bb464b80e201bc41545178b2619b2201c90514f107be2188403096e11ec19f82ed053e145c2fd81ef0cd1065e0cb835a800b11f4325829f0c82001448589ac92df015c4b74a83876626e2540c40b13cd0716017840b038a0a7a53fc02f130529f613181b6858f0b1c1564a7b820e039a53cc47d0382250a4f3c47b053d23d61d680f713d1071e0e389448c9706f447a45d188fa27342e884908bd317a432549b580b211f40aa85a90b8e05920e9c309113506061fe81d30301))) (q (q (ReplayFast.packedGroup 6 0xb944558a771036216c06988810386039c56188b281cf0094542842f11ce18042d785d5014600340d881d70571034e0ce895b02e2042c11080e703c20a5c0fc4049852a0124069888e80930a544548097009222bc419880110b6108c0ce835905d222ca1acc34101f60b94298832d8bc604ba194c03512bd0ba619083b085b30d8c29c4295852a0b640378305066e20e425d89bf1485088611083b715390b6603782950052025c182833705b2012441d84b505d20bd61fe8a4885df20b40e1882885d3067441484b5060a0cdc1f3883f05de0bd441681c305d10bd625a847b060a0cdc1728353106e0d6c30b86150bea29644cc880d06c6042c48c83cc85df20fc25a81b9039620b4174c61d13590b663f98295060a0cdc41a89810bee186416c883b096a0d6a16cc049012d0b3e220843b030608ec26d80b6852b01bc04b882f061a0a5441c81350c0618644ca82bf90760cec49f4295905e012441d833b1052120402c8423033a00d4172832102ba0be441a8363076220fc29889e104630d4c558415d884625c204bc15d012e0b9c118825b8f5201d2118c06f012e096c50b825b046220a40df8a5b105908c612d8337007225a441c81b90fe60c1424f8835140e20fc28c82bf0e12150c29f82d904620aa42c183dd12f5096e19b803912d220e43f98305005e0b9417e849f150220ec1368295106a20a402c83e7107e12f452d882d04b6086439682e913321cbc2fd839d0b9e0b3c35442e98e5a1fcc1ad86170742161c04886a8852b2a0441d8337005e281c1b48981107e17ec2fc85cf0aa60a54416821901fe02ac167c04b02bd0a56384853f07fa0624333426d82aa20a204bc09702bb21240378826812f057404b830d00de0a541368839086212ec0c88405026a20ec30286030cae163c30c846b07fa0b3c41f829d106a20a433783d7106d0b3e38482bf905a06fc414426d80de0a5417e849f04da285a14ac06f061a009c01c82e50fe60a5441c8191066204d430086070b9220a402c81551246164214ec339138d0a5617e849f064209b441d84b506760a5441f829b106a25c41fe861d09190a563f98295105a096c10c872c85370cec4e3864313c50a5613c844503da159428c82d90eb21cfc12782cf0a2909b63f9824904d20de4416811b106a086407f82be84b30c8423a41878a3211c209cc41d0e11025e04b8832826b00e45104097804e00e40ae82fd1002031419888ad026a22a409c8269115e2ae413488af068203ec04b88b313c614c4323890713ca04ba04bc269115e0d0404b836303aa03ec172896d030e188a04bc269115e0c8417983fd012e07561ee88aa812f216c1d3834101f60b9402c8a57136a2424311809712d904e655a88011102086408d88a901f622b412c8139116614d416582950bca179c2d886470156278c1b18249115d04e640088810432046c45480fb115a127c0f685650a32096c36486c7027222bc26a841d0cba1b14338843c8273121c0ea4135864220043d287a9093e0de44b8824905ea0ff420988af002e0f9c45984b305d222041eb88ab0aae048440d810b146e039c0718041123a09b414e829b026a0d8447883950271048609080db076616ea174c0f90432072429985e884b708cc27f825a857f0c8420e825b0d860d64363425b84b608cc115825708e6136c11d844284d3107451d4249864208d620e82f28437195c337421780de20ba0edc7cb00e90576417806f111d04e635386a502ba1aaa06ec07704ce16242eb8ac080f306fc55d4075911e100c03a80dd115e047c42d81cf155a22a44198309005e0b9402c848102720eb407885a90be6188c17683fd00f2126209ccaad11520c2401782e51036041c4dd88ab14ae17cc17683fd0e120fca08fc88111522ab4419808b05ca216c55a80590902047c2f98139075a099c30985dd158104e6184802f05d60d941768401081a055424080590f4e1e8c17281390c12062e1d3812e8273016407e803905ca180c2c48513017a162c2d586210c1a0e3429685e2823f216c55a888111520b944858a570abe2b04455881b022f098c09c81171375037603a888f080601ec52d88ae80f722bc419830900f622b420384310322290c302858f08d612e432a407b9102216c0aa8ab503b60cb419487a50f4e1e8c01c8309005e0b9412483fd0822106c132881b129a099c56085d70bb205b42fb86030b1216fc0b2816105de239c2898073017a01ec06e821b042e062c1b18433070e047c11a83610c9a147c273426586f60e02124cab510b6220415f881b129a099c56085d90b7e29544a741db811622043d387a300720c2401782e510b62ad402c848102aa092417689a50cce17ec2f981dd03b6063c2ed85ff0b0a16a4560851301b20d7c05e89c28493120402c808b0f4e1e8c184802f05ca0ff42068401057e206c1338ac10bae176c2fb85ad05320baa03ac88f00ea034e1848353155d01e629483c080eb223c20188af14b620cc4408039061200bc172885b00b205540df88010f461e9c3d280c501f2086419888ad00f201dc40d824901a605942e385cd121617fc2a98ac10c3e239c055826304ca09a40ed843306d601d2069c219005e103420082e901a616d4055424990b62004172802f0072220402c8155018a01e403b881b066222b410c87a50f4e1e8c0df83091202) (ReplayFast.packedGroup 6 0x20343598836821301d4024801d011602f441d82fd010a03bc413826d105e0cdc01487910f161e3c3c6882d061a00e4172899905da034c1b183fd101a02040848597020e06240cc81a103e2014c1db80c300ca0054555410985ca17544c58a45022e2ac2083c82f066e0c3430086171472271c2178a85107d03be24f8031039a107c0ce817302b2055c2218136810b01d4024808514b620ea042c075017a012400e8085105a20ec4148957037e209a042c30d01160b94416878f0f1620ec417882912ae209c04280d3101902164aa838104c60d8c56085d3133101d605e8049003a01d4042830d020e0cec25a882f105200a40e08827033a0bd4494408585de0cec23d830d105a20bc41a853700522a0414d848f0922209c41f864107fa06742ff8085150901d605e830d009200740778107022620a40e08075104d041e25a847b105e00a4540829f104e0ff40ce892881df01241778049017a20bc416801d011620a4077880d00b20c3425a847b00520a7c1ff84090f161e3c19d82e507ce20fc4d686410c8a27ec2fb8299133103be186882f1502209c416808112aa042419782c1076a00c4186883707ce0dec41f80af0a66155c1d0875e817b0124419407586f601d205ac1a907ee060c0b9404980de012204bc03306fe0c8417c407d837e250a03ac0310396067411280b48093216c0248075003a01f404b803300b200e41728849004e055405e8269115a25d40c8813506620ff430080c306fe254205ec01d00ea012403e8849012e2ad44ba802707fa1074456813511f20e1203ec88f085225d2024c075003a01240778097115e212420288ad020e22a41a081c1004e00cc172807d0606013c1bf82f907fa2afc2e885c70a62295c0ea88b280fb00e401381c1068204bc300815504f2120402c808b05ca144c0a2890b0b52161430f8ac107520eac1d680bd00fa077410341458072009c0e08341025e1804180842f080a22b432085c713c622cc019837f0642146417c847707fa062455f412f82aa016417285d51316161c56083ad00e6098c53d881a81df016407740b5816a007c0b740ef911e22bc07788a9068204bc4568a2d074e0eb44558a0b103504be0ce8423125103be1128113126a0e0c1d080b0809301d40248097115e212420288ad11020b94077801d020f0c8449a404980ea00740248106823f067421183b0820f220417288af01df22a41a0853701fa0cb2024c88105fa127c44788af086e070c21183f7115a012421884b10e2901d6037807480f714d41e0407590b601bc03d82e7003a03bc3d48075109103be240805901de047c556812f039622a4014830905ca22b409a86010bea178433483ad020e206a097c19d0bdd047e35a88a9115e072c014830912d622b40ce85f1125222cc1fe82ed121a26da077ca5b00520c2435a8a9f0be617fc5218113044a072c01888ad033a05bc00f891680f7007403d80ef00de047a069c1bf066e120402c802901a5047e08f884881df01bc440807b155a22a407e814501de04bc17283a70bc6262c29486010e1a290c45640ef915203f455682e501dd051644088a901fa2ab417281cd01df22bc29b832c80f701bc03d40d384ce2b042eb85db0bee16b44cc80d305d901ee07782e7003a1ea4424840300f503be44080ef003a0514132881b129a099c4a786b505ce29542de860314862594501414591020074132894d04ca2204240805905ca206c1338145129d03be03780ee828b0ecc4b98a5481df03bc45781cd10920b9c12d40ef80de0cfc00e82e51102099440d80ef076604ba085c42f150903b61fe870881cf17cc4c440dd867227e430b835a81a7103420082988147055402c80dc812f076c46d404194c60baa00ec097052a20cc40080c50072009400e88ad061e04d430086070b5e17d42ce80530312010445480fb1302223c06988af0146216a069c97f05b21492051c059061e00e41a0818b13a1010614a801d115a0c3c4008833018a009401c81350c0e16740298189012e22b4187843105fa127c02083f7014622bc214832507ce22cc25c8754814722b4024830f086211ec258863f03ae07ea024c3fd026a180413581b9039a072c45788810962122c2998654808322b418782fd093e0ca4192888f12d622bc0e683e702e2245452f82cf0de1007614a8801004a00e441980c50f4a1e9c3d187a9012e11140248957115e057444783090d6a00741fe841508420bb42fd85f30bfa192431985ff0b3a239c289805308660e1c02080f901da0514440881b039617c41a980e7116622ac27384b30aae27bc2bf83890a3e14bc1284041929e0314012830905da17cc2ff88e70146144c1c385f90b8a1ea43d2847b05ca29dc40d80e709ce216c02c80d313f622041e8810b008209bc163814681cf02241b740d385da17e42e285fb0bb619242f9847b05ca01640e189fb0922265c1e881b30502051a051c2ed0bf2154c2fd85db0c9211ec0dc81cb0922265c440885b135606cc00682870145007614a80970092200441987a50f52007407c80ed1102206c0e580d2803b01241eb8295012e00740e58881037201244ab815d111e1ad4457883311560f9c45984b30aae0b2c29989ad0afa18b4323401d812e01244ab829502ba223c35a830910660f5c0ce8171042a00744ab88af08f6200406287a50f52)) (q (ReplayFast.packedGroup 6 0xdac3cd835f053e06741fe81570f0a0d4c09b87af15061e22022c0450f4a0f9402287a5048208fc11b8243068e1eec1a287af022a294c3c483ef07da05143c687c10f0a155c0904115808a1e941a28349047e090c107821307de051409d80e9022901161c080450f3d0e06198830d05ca002419d8109048208fc11b824306aa04dc1a987bb0f121ebc25a847b06f3015c1d989d682eb05bc0ba874c86d70dac3ca436f86aa0cc21b5c1c30f350d7e23d879d0a1a1eca1acc36313c10cc6035877e81b3036449b42db902e224407a87fc84db0b6c136432f81ea204a002c005121d0b1e41580711065087e10f82c683330664434432d90d203dc40942d585aa15cc2b386da859f208444380f7116d037e16780de86530bd418dc34f06030be403782f500ea22c217cc83d003a20c217ac3f905e301ac033883285df01ac3ec42e991e211e216cc31311590b5636c86dd0ada1b7a168c1cd03f509b653788e9061a23aa10fc21f04da1d5c22d8754859f0b3c3f880f710050b3e079891e8597285444042c7858e0b2c3b284650ecd0b2e22a84510ed10b1e3a9874f089e1d42136c45d08c21db212dc25b088e1da413687668583019c41742bf80de22b201fc03f03c2019215cc03f00c9065e19d8196855f055450d89cc855314c44f2429986320dda14bc4a111cd0a5623e8a1083270b8c19e8a56831b06340c988d8831b06440c688e284ff120422f427d805e177a136c4530df5067e1a0819e84cb077c37386e3094a1b9212dc25b04ca1be422486fc84cb118c22b876484b7119c227845b0ded09661228239034e07fa0cfc3a70356067a128c257143105760b7874302ba1d1a11ac18d0327064c427416f8aaa05ba118c341136d012609e804884530b9452c4221867a2a6210dc0310451084619e8a9a841b0ce41ad420783960b52102c2e51315080e0dd8506813b13c404e41f9867a0bc20eec0591211076e02c867e83ab12044d88134838f04d4218821b0c0906d60138330835f00cc067837f0c6d06ae17289fa83530bb431483c083430c4c540419980e222020a2c0330289062e29885371115060e49082ac82ef12c421884aa82eb05743a1817382ba05ca0b7c1750e8605740b741758ada15c42b4874882e715dc3bc415d8af215bc0ae416f8ada159c3a2415d8aea1dda0acc23905a20af45384145863a266a088c33d14e50276126809d04090416249827f020a1afc13e86c0820b0a2c14186ca81c300c4112817681bf220c3fd80f51029034e41c88b701f6201a051c5410939011e2e185dd01bd008600484870212138c26e820f041a0b5c08381cb02221534154400980d61dfc1a780d3047e08dc12182410f6e011c55b80090f3a0c4c035877f09ca083c106879f007200843c98159039a1ecc21f83550f76120421884bb0e261ccc0d5863e80430084004879d0052011c035877f0f6e028c08440d3804200243ce8029008e01ac3bf87b702120d5c10680450f3e0c9401c81590f26028e0518172808b01ac1a7877e8043042401083df0f5d0086084806b0efe05743c280e10f0e1edc02381050f3608fc11b824304822adc004879d00520c4c3bd833705c6080c10680cf00421eac07b89eb06c606f41aa80310f76034c3c94021821e033c4c94009808a01ac3db87850212090411f823704860834109854500661eac3bf80470672008408280090f3e2adc3cd8ab302aa0b9402c80e10f0e0eb413381450cfa06d20a2c48102e903861078213025204040704105821a05ba022c7b7008e01ac022404780e21e62022c77f008a002401a8792808b0424012823f046e090c1208ab7041e08340ad8173020a05143c3879b0432099c0518039008e01143cf87290dd60c6c0d340a3828a1e6c10c820f041a08fc11b824304822adc082878704ce1a1c55980a302eb0d543dd41738212083c1098ac90f560ce411f82370486090455b80590212083c1068787075a03d40b982d7039e0aa41aa85290f7612041e086230b520b941a7879e82e71eac3c380f50116083c106879b02322b2a0b8c5cb0ce606ba0b7c20f041a0b5c0e782a6828b073c0a2415d848208fc11b8243041e0e9c1d987ab038e1e220acc1cd033a107c0b84157842208340188174804308441098020820b04145294107841e083416b81cb054d00260838792800f00240034147841e084c094810301c10516107820d0a9604441574137841e084c564412f883a0962089c41d092d0426037878c820f0734108820d085205da077c31b046903b61b18a50817b0c6c51840b58c22188a03ac06f00e9021619f8a9080eb00741a7889a803b021403a8049003a20cc41c830d026a180c30c82bf107204d4302858f106612ec4ca8975104e0ff40c8830a810b01d4332801c80eb012400e82fd017a01d4192830d05fa127c41c882f086212ec4b583370a0a20ec4138031039a02d43aa4075817a012400e8075010a03bc186883b105e00a408380ed1051041e41a8ab1075a282c40640ed8902016419b82e5131616a430b85f3138e0bb4076883e81df03bc024882d105202f4024882f066e021403a883b05ca06fc413841f033a041c118898a81df012441480750092007405e883b05fa021441a80ef104e09b44178337005220b418682e502260bb4084811787fa126a089c5fb0be6176c2af8a57148a) (ReplayFast.packedGroup 6 0xf0620e824906420bdc00b801907f60dc429180e88443015c17288491002216c3f1802b00ee099c0aa81bf0799074607b881a8247048c11040e18a560f0200fc1d10832007c070441b88722a3211ac23511be064446b4411819e104208fc321023d0ebe06783ae8833089408689fe843b152c10e4415845e0e5c4bf43d787ae1f9a063c10d018d104e19c89ec88230dfc547440f87e2233a137c10304de0392204c33706722242202c60111cd090e190822e81e303c41d68242876b0eac1da44038e12220a1eec3dd0fbd0ffe19d833911710f9e4fa83c7002e0bea1f0c4b5097a23321eec355112d0f5e1aa88c287ab0d5446743d1839e27c214bc2e50b5217fc14b43cd80760f0c199c58d066628421e5c02b13b10f0e079807700ae055413385890b7a198a15fc13513820afa1dbc0cf11ed082607b8208876b12142f040038432000a1d8c05713910e7625381bf0c3d0e0e188898286f7073c29e849c86e70d5417a43458bee132c4e2432f810e28220e2c519085e0714176430b837e19da17cc90b0bfe250c25789f6814f00bc053423f874e08fa023c047065d08461828210858f003c47a420b86ae0b1c17a835505f1082624083ad04ce011c08440d9805220ba055c20904161612053c33f08fa055448185fb0be6176c2d480d90b09000e0558003014d0b8612b816b04590ae627184df00ca0ae44bb404985f222c4024889a851b0c4c18488ec82830a340a042d991120b3e42881bf10c90ad61ab890e84e70ad413941ef81fe07ba14fc341053d08de1a082368553073c509410985ca0422149c341055105ce2b8817284a7094c14941d589e60e0a003c05903a900060008006808300b40204167805e059a162c33d13d507be1a081ee857f12ec1854075827a01d2121c34108fd088e0678222847701ac3f54221824a20320bdc17b0869084e215840e83f308ec170412d80d61f7a088c17f0885043e280823281b701ac3f740d380e222ca052c1c10ba1020e40d880101ea22a2008c41f014a22fc214889507fa004440380d3116e07e419e808306d217e448380db03a2127206dc3a71319034e20f84290832020c0e883d50939029620f80d31042020c3da83fd085200440528213146620e41a282be81a7107c1fe84290022201c44a83d7116e07e43148220814b2254403802d0a7a036c07c88b706d207e42f985f90aa6241c08788bf0a4e15642ad82211042044441c80d3058a03a403980c501490446081812d01c9043e3078527074e0da419e855504420efc41080eb01ca04741e940f983a2152206dc807112a098c1378821048622dc1f480db07ae22fa06dc839112a00b406d85bd0bee0f9450180f88107107c4438083116e10a444a833d0022201c1b480ff07fa07e42fc8907078a232420f8011100e10a444a8083073a22da041c3e9010503e616c82ec8107107c41c82bf083e221c0088807107203e4214889507fa0f9445b833d06d207e42fc890702220f1445f83e11191004620f801110720afc20f801110720d2403387e880f701c443a40118852107c44a842708321ed40188083116e0cf406780290f660ff41f888c9076a0ec417688750be617e42e5890700220d8c1b98a0900f614f428d407b916e0cf44438535070a22fc4ef8821059e0f0a008c8b7006218dc41083ad00f602bc0588073044a221c008886080f703ac086807b110d020e067837b021e020a1dac3ef05b10ec620f807107de22b21cec3fd03f217e448383f107ba0e7441c43a9832621821cec111117d084e109808914110e1619e838487132ab445588a9071220021cac4cb10f50e3619e872687130da41c2c3a70e4d0e0e2c081c6870301ac3f4436f87d20bd21b5c34f06490d7e100890e854b0d5448741bd854a06f2198c02506d20cf418a89ea865f0b8c19b8612859b0cbc43841bd879613ea0a0c1bd02820b32149c4eb08950266126809909de0a4c33042ab89da2492140c73f0eb60a0439a421d83a212620dec0a10439020e0de80830a760f32151c2fd08620fdc3b6429f874e14c41de41a9867a127424d852907fa06a214ac3a713c1083e1d3820e84fb0b8c19c89d684cb0d8c515425d88460c84498424389ea16e40fc4241863a08ba11fc33912920d6a11bc47d03862512107c0550b51050e12784eb02861bcc2db85ec838f097428e40c7844a00c4482409d813a16dc06341578546197a09dc91d093904de222849f0aca12e42ab891d0eba1dc422a84590eea24b43824021804201143ce41158612239a084c0590902184a010c021021200243d2410987de1e341a1834502121ecc3d7879f0f2a04541aa83ed0f761f04090c4b9038d04261a4823f068a0d1c1a18323048223f43bf84e3047e158c12084e50886090c09d8109061204dc09080670f8504de03387c68243077c3918721094a1c7a084c4e3047e158c12084e508861f343e287c90f9e048c132402180420fbc084411580ce1dfa084c0210f1a019c1a4877e820f070c08340218f4a00841b787ba820f0554205847d067e240c13e89010bf60a1c14a4021848208fc11b824300421e4c0d081c1156d00863cc810906260cc423d833f05c6090411f823704861e5402c8115028e041c01082ab021a1e243d5893d0f0904563cc810906621e541898029096a11ec19f82e3008a090411f82370486)))) (q (q (q (ReplayFast.packedGroup 6 0x66c489807f0e6e086c2b6854f0a421cea044c1e705a607f203ec9df11560edc1c24033955a22a4400898101fe0da42fc890700660f14459403387c6269c455402d86aa00b4009890f0dfe0ff40e680a3001a0bf44ca826d002201ac3ef87ef066e00a41a282ec805b003417e8013121e26541368487001200b410382d707a213140f381e3031201ac3c187df0fca2a8403e80330fa101f60148039130208442fe87d300c31674081812700c100ce0188225021a03344fe402d8026243c4ca8409001a0bf4136806b0fd21f7c3f287dd005200b43e880330fa60eb407b83f100321fba019c0310fca1f7c20489df07e21f9c3f783a70a6a0edc393402d86d2260407f85f9120e0f143f783e30fce0e9c198402386d200b4162401386aa243c00682fd002609b4019807d14b6073c16b83d1021a0d7c0eb81e703c6069c12f825702a602c404482b1054e04741b1853d04ee02b401180910fc6223c5008aad1379024617e826d012216ca03ec013001a02a444085b305fa09b444788ad10b6101c0c881bf02aa01f433340a9801a004c1f482fd04da01ac2d987df0fd21f643ee8409032202a2019c00d002600cc52d81cf05ae0f441af81d703ce078c0d3825f04ae022417e826d0b6602443f18801115a223c0458aad14fe040c2f981530b3e13f2048c40900d6009c3ef87e90fde023e1a2838281130b5c0e787090a8610b42878a688067003417e801304da00cc440888f100200b42d988ad10b608642038191037e23fc03ec3e9155900ce00682fd002609b401983e9081100ce2d9806b0fbe1f743e887e90fb208640c881bf02cd004e0f68021001a004c4ba84170066073c16b83d1021a0dec1af81e3034e097c11e825701a202c2019c00d002625d41fe803300fa22041f4837f019e18dc2d988ad10b61f8c454881b004e06440df815504ce03dc0b081710b8d01f600682fd002625d41a8899d06060ddc067803306fe18dc1f483fd05ca16cc0358039004e1fa43ec87e50fce1f4c0c88059037e05541d380f702c20abc00c85c700e61fbc1b680b305be075c17081fe802707b4010800d00fa296c0e782d707a20aa41bd835f093612740f18189034e08f405f8091082e0dc421284e707fa0b942d9880110b61f8c4548039004e01640aa83511156004c1b0838705fe180430385c90b0e16740478162802701cc0448013103616fc0928958817f0c3400685b3070214a41fe82e500d61f443ec87e50fde00e4013805902aa0ce455183510c2e1f9c31285c90b0e2794049816280fb003405f807d01230c3c456407d91020b942d988ad1002216c3f180390322009c10c8059037e05541a883e902be22ac45485c70b9a173c1d380ff1216183c2c289070b36014c048896d06560be403e855500ba0f4a05fc30d001a0b942d9806b0fba1f443f487d900720644013821900b206fc0aa815f0b8e17342e7835107d21614483859b0fce1f9402983a7067203fc04883be815306fc52e408b9036223c4548307155a2a6a00cc3390a6a251c551400d86aa02a41b982a503da00841aa800d05d216cc04581cf07a2298418680270f062a8400c87d30206283200cc3d1039e29841aa87831542296c3f2849f12c20f740f181e705ae080410883ad0fa20434066807f02a6047409880bf07ae0fc43f7801906c60e644cc83850be614a4307816f07a5006605880af044e0064095846f08da0e92095c49907f614f44cf408b801a0a940f6802101160fa41e083550f0604aa1e0c3e901160ba41aa800d093e0c342d984090fba0f743f280270fb205540df80410fa20f0429a833287830d543f2849f13be0f5c1d3808102021f743ec81bf02aa1c9c1b180cf0162085448083fd076b27d424b4041804e0864020408b85d20d5400682e507d20ed401c85b30fb21f743e98059011619943e843b586aa127c18685b30fb210243ee87d307ba1f9401381bf076a0d443f343b584ce03dc02c83ad008e120c24287810efa1114162836706ca193431d817b0bd60cce1f887ee82f7188c31385ff06da17dc51c817b05d90ba61aa800d0fc50886037820a83a701c43fc418f939e1262020c0ff06d201020bcc0590115045e2b786da801b003402d80a992ae243a006c06b0019022e015815504ce06fc1e1807706650036178800d00761dcc0f68a5b039e0b5c1e8802112c2075c0f381e3111e2ab442480a9005e022c400810d0f5203341848153023a017c2d085f501ab045c17640a9839e29840f6802107a2040c3d48a0d1541022e556881b11520c2454d4041930201042fd804b1409003602d82f5025e1dcc02d800d111e19943d481ed00422204110812b1035003609788a911021dcc556800d109202a44ef88ab074e040406a8309011600bc3d187a703da015422282e5090e127c067885b02aa06fc1f888b30a6a0e141b1836706ca1adc058821512020ff420081790b8e057c0c4804b031e11cc21788e70c020ed42c9865b0cda134c22586ae82f300ec02a82e50bfe16a42c28a25090a074a054c8811036216c07b8267037e05c431183df103603dc45585eb02f10036424802f100203fc1b482190612260402085fb0bf2012c2e78553015200340af81bf10b504be02d836e8257044c20e8321079a0f04093812b11e20ba420d812e879b044c20e86650642046c17b801713e9) (ReplayFast.packedGroup 6 0x10e17183370626023c1ad86170c2a17d44cc82ed07fa103420081fb0d321d740c083a1073e0e4c35887750ec6010c281825306ba02aa04ec0910032155c25e801f013a15941f4800d025615844bd82bb058604cc53281fd069e006c0dc888d01d221f442b82071122082440b412b8d361a6442b8891090203741a78910813b009c00c84bd0aae159400683e907a2081c0eb82c30d361a6404e8313011e0d6c3ae86170c2a0e841cf8397072617d40c086b10eea1d843b182ed0086140c12984eb06ba1004055c0ab0a2d0276448816910ad007e00f812b1086006425e8557027a15940068845066e00a4189835b0c2e17d44cc82ed07fa02740fdc91d092d02763ae83a1073e0e4c3588763009602ec382809d0e62094424c81f5015104ae00f8019097a04ac435833706260d6c30b85f513320d8c0fd83e910e107ee25e833706b6185c3128869140e17ac3fc8987065904ae0e6895707d2024400c84bd0aae15940068207025600a4189835b0c2e17d417683fd093224741b5875c8257215c44a8121069e223200fc019097a007c42282e3066e0c4c1f4835b1082279c425401f803212f42438009025621ac19b802906260d6c30b85f505da0ff410e8871140e007c3fc412b8122159400682d707a2021c4ab82c30a120d3c0958325045d05ee09d871a82d312040fd401981e601c40068019116103ce00688b0810f0f440f281cf05ae08040cd803d093612740b4853d065d0066048808707d20062023ca1f092d000610c81bf07660f0c13380f30cc6170400085bc8033003400c8897066e00bc047815b062622ec4328889059e14d41c283691016011c33d8824808f0c4c29a838506ca0d9c02c83a70f7a1ee419b826701ee011c2f58483090a182c31e834f02f6229200cc00d112e21e4189802911762144444853512ae0e14463836306d2006440589871049021e1f4809100420034103821b112e00bc0478879001a073c16b83d1040207840f287bf118e29844788933007a127424d853d010e249a10dc207001a086c43c800d044a0c4455186170bea22ec428802913020bb440583fd003d08964288957118d086e006889684071c9415d871c83c712040f182028123243c1f48090842301ac3f641e38b2a12b20e8c71b040208443a3408f8622023a048c2070aca02b40068091111e0b8c2d988a90fc622c445583a703a222040f1885a83a31f8c01b888f005e003417181cf05ae0f441af817d11621f8c02a885b03d6055424085e10c2618bc2c88aa500e628d440d4091825a246c048800d03a1084614582510e6107ee4fc8a4683a301ac18987ed053a074430a41e382aa12040ef81bf03b507460c982ee820b065448740138026078c08288de832b073c24e416b8ace1c620b0c75b0e7e15ac3ae4127824e1aec38582850e1d049e093829105121caa093c6cf05061b1a08bc7170ade1c42082c4bf11dd02de06f8116815b243c0068161016e0fa405640b7839a107c0ce8a6113b612dc26281fb12ce02da056c1cd12c602b40b0810503a2081c006891d02d60b5c16581e9024d05ae0e68207001a24740fe801f05962614093caa7024e216c45888ad1156206c13384b90aae1cf2093c211025a049c30a831306b5049e03587d90fda1f942af87d2820b0584006852903a208f4096806b06261fb43f28a070fa102b62148207039a0584006810503d20b5c16581d102d62a9c126888f015a049a0b5c22502c104162148207039a003410081fd032a05ac0f582bd03a2086c165810501d60894553824d111e049e00888a9062a049a112c00d085207441038529049a223c01482250021093621483fd0422004409680290622292210dc00d039a07440fe8201032a07ac15e816b06ea0a9c0818429040e14a4006821b0a5208f644788ad0052089618a8388843710a41fe821100220c5c1ad86170c4a17d4112821a845f1cfc3ac856f0eb9089e0c2825a844b00a4176421b85b6224c0308890803f033c00f41178dae045c3684211899612f44634207955a1024447417382e61b5a0f1c4b9099a2382009c4d1002612f447241d181b622ca060c5610a1608e426c851c810f021c06580c081c30eac07041c780b20f2a0d4c341058d065e24f82a2826f0f3c09b4175896a065a003c2e5000d05ce28882d482e30e840a9416f8066226a0b3c4db09c2153a093c8d5024d0586383890e81830e3c060415d913a1ffc07a8818826301fc44d412b860608bc13640e3838e038a093c0290351038e130820081a304a407140cd820a2202064c0b1110102fe1f8864a816702b444040b1915203fc40040ad83a222a2054c16f02ea05740b985730e95028e18a89808003173c2d88000804703fc011404182aa06fc020406186722792006c34d00c2003444d409180d61f9a045c24d055501861a68060811303fc2f54019875a03dc00c406186aa018203fc07110d90186006803380d61f82016c6190419004e2678394801b0d5417a835507d2003417e8013121e265413681ed004200b43f188ad0f5200ec019820705ae0f442628aa103120184400807d8062089408680c913f9018644780291152260404580610bf900ce0168013132a223c01488a90f520734044800d05fa0c9413681ed00422204019803107e222cc29a807d103609c44a587350e72033c356804b0dda)) (q (ReplayFast.packedGroup 6 0x1dc4507845511360c643ae4043809201142b2803d001a24740048557082a0fcc00082790a7a073c16b88ad097201441e88201009a05f436d812b0f52020c0d38043155100f60068565007a004c0248415000201ec2b082bb0182091411c81a3046a035203dc00d0aca00f400980090aae012420a8001011500f6004856500921054000800d032a220403d82bb018200f203dc8a90aae14d403d87768117069411a870480f712e4456400981e600060248565001a000404880a9123a01ec04b890f0aae00242a589dd0a8e0f241e381d30db625fc3b080a104661cc2004c5650092002409e841d001a247405b824904f214f41cd83910732126c0de86b10ec61dd415086db0176022a03dc0010132159402480a9000201ec2ab800d123a024420a81a50e0a01443ba845708c611a43b8876b0eba0c641fb40518aae1594028408b81161cc2054c0490226024400080b90aae192c1f4800d01c601242b2841500a206940cc80a905761ddc3828535031902a6054890e81c701242b2800d082a04140d2807b00a202a415d87750e0a0d3c22b849707ee1dc2054c07b0aca0034054856103f609141a789790262065c21887410aea1dba06ac6ef0e0215d438140b980020266006809780e221e2048c001001a134425e8878801328a41f94001800202ac17a400181aa01242b2800d0002155c25e8091083a03d4004809713ba151c1e483c70db60f9c4bf80ef05e609d411983770e7a0a143984097801200342b2804901ea107405b841504920c8404b837d073213ec23c8961059608cc29181f50e621cf413d874681230fa40008557097a00342b280d50132247402480910eea04f40b3841501c6052c0a7815104aa1ba436d86b10e6202e4045828503d21cf2071c557097a1594048877505ce00342438747049e038c3b580e50ee2061447981fe81cb13a41fa84490425038e25e8557001a109424a820103a223cc4438299026d024648981d50402125404840998aca003404c82bb027603040e6803c81331ddc09e80490aca003420a805101520b740a5814f02a21ba40b986b101720264398822d131e19ac115405181820e8c1cf80910d621d7413080510e09000602480d5001a00041088009145202de024841d0aca00340b3824906420e642388479069e0442004c1130091000600080d501c600241f48495001a159448e804902ce084404888c7016e052c0fa834f007e110412d40b78122003407281f111e6087c4ba839705f600540328129029202da072c22703fd02461cc839f05e500261f48008807b159400680f88013003400080d501c6073424380090aca039415d82dd05a6052c0a7815103e6084415c8065007e09cc00d8015007a299c4c88247012214240b940e58aca003400080d501c6073407280f981521584161825881cb159400680c1073e0584108834f061a2292071c3e9009200344b182d9093603e42b2842501c613e408b85230296053c12a80e50e1e049c37086bb01ae234207cc565093210a421280e305b21c5c0b5817a8003012406a800d0996231c20e80f9039a050c4ee811310a22194444880b004e0f241e383e701de209445282e50001050e00680490aca132c4638211083a03541248321073211c41a78479022605fc099c167088503e6024800d0996258446340f5923a044a06ac56501aa296c1f940d581ea012400680d5082a09a413c8565039e04ec16b855707a208040be83e9032a244c095853d009a056412f80f9151607aa07cc3d105ae073c100817d034e095c4ea82a6809b1dd43a38565029205340ab86e90d621cc40a1804d0ec20e5c11740d58092003407c844501a903e61e882d7039e08040be8049001a0fa407a8487001206542948415025603e43df80430421045e2b2811702f503e606a809101f222ea095c99d0446069a07cc33913ca241c30d831706b503d625e84cb0092003406ac269118d024640588bb01ea2092024c0490032192a024c01901aa0244006834f0091035600c8091015701bc00f409180320bd2047c06f1079007e1a7820a80330fa400c88ab0122007c00c8893116a0034461834f051a281c33d8804808704a416b83d1007e1964545401f803222ac00c800d040e22d440f88931186015c1d684bd05c6217c240831313ad00662b2800d0032155c00f8043097e02ac06a88810592023c42d40d590b607640f180f91091023e0f681d904060b0c3a381f9011d02c60ec81e28157010c00f8019040e22a444783a705c6216c043c059010d023e0f681d9056e1c92043c4bf09020764043404387d2007c437808f0086007c00c855701221594006888f05c602ac44080d510b6255c4408059090204ac103889b115219ec5178535016229d2095c88105c602cc0998aad025504ce46a83b311a504ae24080590b5a0cd42ed89070bd6234c03c88dc81ab0c94136875d12f60aec48e828081570f44103885b1152075c02c8481074e021e54b895c80870fa4021801f0032023c043886f097222b44ab88a911020cf41d382e31136216c424830902aa06fc04ec48103b608142538404810f023c02180190042007c04882070f5222a4437889b010e073c424885b004e064c18485f301a9023e1a780908087223c00fc071003e006425e85570aca0034013804310d6007c0138019097a155c2b2800d013a) (ReplayFast.packedGroup 6 0x21740908063080622f203cc30d07fe02e2000c097083a0d5c44e88bb10ba00744ab884b012222d400088bd0272220c03185d70c0628e42178321030d018e0df8079103a04a4031409787fe22e4048889d061a0c8404b8a311095025e45d84b506ae007445a809706b502661f888bc812f11ec3d686170c2a1754114881d002a04a444181c900c62172048c357113a22ec1ef801c80ff0d3c032407586ae0dba032c00900c30d5c17a83e9123500ce4bd828f0a860ab2004c00900ea01841ab807f05ca0c343258357001a21dc429805908fa0f7c439803301b90186004886b00c201d400483570262025c172830d0122204c02b83ad00ca05d443b40658132204c1d68057061a0ce405c8875049219941b18065047e0efc14b86228123025c1ab81310c9606bc0e9809110ee11ec25a8a95061a0b9419c80dd017221d419086908123024404cc35310e502460d7830d06720e9c05c88750642090c124841d05ee210c1b1837d002e03440758103047e0efc43482330c460864344829680eb0d3c030406587720b343fc406180120ad2026c69b123a1a5a019c357098e004a00dc1df12b9002604c804d00360d3c004401b86ae0bd400d8033096a01ac3ee85370fb208dc05486470fa6241c1ef87e700c203ac07f89390fa100ce03587eb06ae0f7c3f380010665006e1ab82f5003600cc00482ef063212d403587e9062e0ccc19c829d0c2a1a4c52b80aa803700cc00482ef06ae0f7c00d80bd0b65006e03587e7004e07040aa801b0fa20fc43f7829b009e278c322864702da241c0af829301420a7a00dc3f100ca1fbc00d87d2806700cc00482ef06320164240807500d61fa41a583170fce1a4c06e4075897a12ec023406581020112019c2690475002603283570066002403a820b012202fc1ef80cd061a0b9425a847b00b2037445f8885026a24ac11b40bf914221fc18b84b5041a185c135823710b1024601983570042002403a820b00ca12d423d80bf05ca0ce41ef809101aa032c45f881f026a0ec430040cb861a0b9419c80dd0172015c410409187be0c34172833900b2037445f87b1000e005404840bf86ae0084019800900ea082c03284b511420c5c3d083df002a227c10686170c4a216440c8057077202fc208815d0526034a032c065061a00cc1ab801d05ca002406580df096a11ec19083df0d22035a06fc357003a0b9425a847b00b2037425a83df110a08dc05481c30c82207c14d890b02522314031811f1099032e032830d00660d5c00e82e50042002425a847b01960f7c06a881100ae035e06e885e81ab1e5c00a40cb861a0d5c00e82e508f612d402c80dd07be1ec400a881f075a05d2032c0330012008442c835700ea082c1ef889f064212d4032887f0a6e08dc05481c30c82191c40c890b120e04a4209806306c628fc423406586420194518884680cb1e841ab80750416005440c83df113e034c00dc15503820e9c29889e30aae1904323890b0c1e241c49b83d301ae018200ac2d702522a2c01f80cb14ca006c51a4009801200541ab801d07be0194066c30d067202e4430406586ae007418682e500ca0c3419c80b880cb120402c88bf01ba12f4023c3f11191002600a88a304420f7c1dc8357113e0024069401580ca0d5c00e83df0642035418682e5093e0ce41dc80cd0cca092420e824306c60df417b8233002e005453283f10ac2011c058811901be09c436986810daa1b0c36684bd09460a1c14a88c4819b0d5c00e83df019903561ab801d07be09a4066c8c110c60c341728059090203741f883e080cb0ee406a820b00ca0334451887f0cca092412187ff02360df442380c5043208cc1cd86a081ab0d5c1ef88a3113e0004069c3f1114d019613488a280c712044a18ac103ae098c5368064808f04a4032818f008e018a019c033044201ac1ab816f061a0b9405dc7d9096a11ec02c80dd01570f7c3f3403381560ce4019830d00d602e43f440ab84420c841ab8033061a01ac3f586650492090c13485b30fa20df43ee823304321cb425e80ba809b02ac02640cd81fa21fa055c0ab06aa03341a780c181a6229455e830d05ca219402c80dd098e0302066c0cd01a70f7c46140cd91960f3c1ab800101830fc41ea40bf89860c5c1068615067211f44e98a2f108d02de1f888cc809b01ac02640b186ae222c0008884809b0264058821106ae0f7c02687e9001a1fac1a683210fc202dc26380bb87e2036a05bc30d05ca1f9c1d38357001a1fac19c869113ae11f43ec404d86ae00343f584c3062e0ce41ef87e7074e083430b80b70fc20b9402640b786ae00343f584c3062e0c643f3820d0c2a0e9c1ab800d0fd60ce43ec8693136502c61ab82f4801f0eb4240805900f206fc2ed800f0b5902a60e181a8813302c4096806f105e02a4037882f06720e9c1a7888d061a026414e80b6817304d44e5893e816f0fc444c40b1912e0d5409640a987be224a04cc617040a215a048c3ad103d022e2ab80b080f70cec182892f0cf1014623d827c80470e9c0114013802602fc43d404d935e1f62022c10d1275010e1a088a8807b0a9c06640138c960fc40694009800201242b2800d082a00242ab803d123a010c009808a80871594024803d001a24740048557082a000402188ad097201443ba88ad0aca059c00684b90aae21240c8870511e6))) (q (q (ReplayFast.packedGroup 6 0x165c300862306060c8414989f70046026c04f800f0161025629883a7068200ec172805508fa26cc4f0862306c60a4c04a809f03ba011c12e893100460ff4058407d817e0fa4032402188c215ea004c0bf07de02fc1ef877300820b8c00680bf00c61ad403c800900e20ecc010807f07d2025c4f4806e80430024038801f001a01e435a80a7017e00dc1f4806507e201ac2988021008e01bc205802905c6028402780a4804307b4010807c806311f4037400980c6003403c86b505c6029c05f80cf00aa032403f83e900ca0e9c29b8009008e003403c834d00a20c24083806e8013003403c80310c6e002403740c98102003403c86b5019e1064023806f08fa0d34028830912060fa42f98a2f00c9030e1f28834817b02f403c40bf868e0bc2059c2e3067a19d2058c20f0161029e05380bf07de02cc02040bf858202ce05f80b30183019c1f7883a817f02cc03c40bd8aba008a059c0b307b602cc05cc3df05e102ce05980b907de019c3f940b9816602e405bc3ef016d02e605c80bd016502ae03380aa817b02f41f78067074e0cfc171834d10620c244c085f3136620a205ec3ef00ce20d2059c06100c602e405e833f05c601941d38981016617ca05ec30901770d3402840b987ca04ba05bc067106d02ce4d9806e80eb0fa403a40b18c8202ca03ec2d7039601f405840b38a62130424440b183fa08040f3819a815f0ee40008078815701a4415405d80ba12b2050c1c1014100560a38014813b092c04e40a7868e0032050c057014d02761598140813302a403f40038122000c03f404380ce01b43ed40018002010a01ec0010079025e00080b281230004064408f80022352041c001010501fe000888080f700044584079800222ba03ac001106501c6000881a80df000442d406b800222ca032c0011151018e00088aa80c3000440040518002226a023c00110910106000888e805b00044374023800222b200fc0010f51006600087e2801f1134029400988fa0d62002c3a7010d0006038801f00de002400082e706ae20ac002800f003221ea007c009001e01bc1f5882a803f01bc007800907b220aa007c00906ae192c004800106ae0fc41ef8871000a0024439887b00020c4c1ab800d10f20a7430a819310a5002600780650011003e03a800980120d541ab82f506ae0024006800106260b8c035891b0fd60f7c3f387d900b211f406e84c7066500260008021001200b40378061001e023c1ef82e706ae0124207400f80de018c007801f06260cdc17183df00820d3c01180590902011c02885f3130219ec03c40518bfe04d402840798172201a023c8a1113e12ec06e4041866e0d3c0118041103e206441083a7000d01062408313066e0b8c1d683b10c2e0a740208007008d010649f88a08047033442c400f80de018c00f802906260cdc4ab83df001e0d3c01181cf05ae2a2c51d820101860ff40c482ed0be617f42ce8053007221640c9889e80470d3c189833705c619ec0118059090201040c989f90dea03742f986010bb626043fd87ff0fea0e7451c4041909a221402088048047215442f80230fed003e4ab802906260cdc1a7800f039e0f4453081e103ca28ec1fe82ed0be601e440f8193102101e616b82e300ae0eb454d85a909021e5c3fb89331499003e189833705c6003c40f88111032203c40a83a700b212040aa81bf013a275a007c35705ce0124189833705c6015c1d6807900f6120410281090c02177451c800f01ba129c03f83f1016101fe24083ad01ee099c34f89b8801f2134007888480f70fc44334079908e2164007887e80c70c4c19b883500c622dc1a780b91139018e3d6802906260cdc173835712ae212c42e83df116a012445e8079103a00541a7889d10ba055401488830cf6018c0df88030bae08640b6860302ca057c51c83fd0312042a03cc48100b20b8c52c83b30be6184c17685dd07fa018c2014061917220ec465831310c6018441183df1182064c2f989810cf62022030c8cb10c61204189833705c60ec430b829d016d01461d488be805b0024000806b0fd60d5c03583f905ce0fc406d83df009100260008009005a01e4037820b00a2030445d40518416000418982e3004211ec25a807b07be014403f80dd041a016430b85f51302018433d87f680ff0f7c3d8881f002a217c442867b046e201432285f7130101ee25a820b00020c4c19b80210f5a21741ef88b500f6207400a8883038618744d6809880f712d423d8313066e0b8c1bc407980520c4c1ab891b00d60fe410880510fa601e43e880310202277c04080cf0fce02bc20c83f1074e0d8c0c5838c80f3281c199405186260142016c34f0059018640f80611021014625a8057075a0142016c00106260b8c1ab806b07f2084405d891a80130004004806f041600b442888a500f6131c207402d86260b8c23d84b5005a212c1ef8078805b12d418981a1120607040164009869e002203cc841109a018602c80dc805b17dc016885c801300041ab85b300d608440d081c10fb10006004800106ae0fa4325400980020024438401b8902006a000c00100120d540304065869e01e2000c009000222441f4821680030024032807f000101e61f482208003088401083e90002227445d88b700f202444ca884a8123227445b81350c0217541ab801d03220afc1fe83df116a) (ReplayFast.packedGroup 6 0xac18e8073009e00f401d84b30aae0e9c1a08531006206ac34a891d0d310066039804f0032002c001802b028a017c1f7805d018a022402581b5005d0226005800300560fbc02e814500be006412482691452014c08d810f073618e201dc3e500b5000e0058003005f0d1c026401787b6002a001c07d00b6002c1f683db00e6013c184808100ba006c4d483a7007a155c00c833d007200bc1728017000602241b28367006601640aa8109032608142c885f30c461804317808f0a2600ec5438401071604fc2d380e109ad022e1f6803c81130cf417182eb0be6295c019408187de002a03ec3e5001501ce1a1800a80d30d1c005401d80d200741a7805080d301ec1aa800a80cf01441a7800a8007000c3c0405f80061f4202ec0030fa9016e00187e480ab000c3e9405380061f72027c0030fc1013600187ec8097000c3f4403d80061fba01bc0030fb500ce00187d88057000c3ef402180061faa00dc0030fcd006600187d6802f000c3be400b80060062004c4bf0115000e00483ef0012000c03380c28013000c09780648007002c1a08009000601541f78017005611ec03383ed106e20bc41f83a705c612cc2ab85e10c5e193c02e803a802f0f6c001400b8016030400140098006002c06080030012006c00183db00060d0c00b806708f60d04001831d00aa0fbc4188a2f004200c631186410462099414f401780ce005c001400f86820eb44d180f08017003c055800b00570024001801b87de019c41e400b80060f6c001800b016d005e1f788368017019c00d81df0006005c00583ef00430fb441f40178042000c00b83ef1061005e00183ef0036005c08e848103be0154091882f01b20cf40c98309016617cc4c082ed0bba1fcc1fe8081093601f407440178036000c1dc83ef02460fbc0a283ed107e048441c8a2704d2107400b811b0769002e01d800b0c6900861a180028037003c0338828801f0fbc001c0970172018c001812500b60bd401b800f0036017a007c0970172018c00181250b4618c401d80268017169404a400385e201c405c8063012e000c023800b03ae008403c80af001e008c018804104ba0d8c1f8806b053e02d40154031812e11ec0eb80b900c60e9c02a82e30b5a195c013802b88f600c2007c021088a003a010c05b01720fc4056400b8ee60084037800b004602e40318097132a01040c985f300560ebc0518060805700844ca804105c60ee4103807f005614d4013402b812e008403784810172018c1d380551446188c015804100660d8c1b4898700c100ce02a809700de120405c829500c500ae1dc81af12fe02444a040218016003e1f88097004601e425880b900c6002403585570a62013403c85310172018c04b8557096211ec05783a700aa16b405886570c6612a4224857a8017025c005800f0037077c037400f80f201a4016819d012e11ec05780b900c60e9c1dc805503ee01fc29b800f07e201ac2a8895d0d062a5a007c4b303fe0b7c035400b8ee60674168400380e201bc0ad80b900c60e9c04b800900aa016c0ef848102aa000c03f8103001e002c0dc81bb038200ac016807905ae00cc1f8806b0aae008400d864f0ca617542f08631036e1a14345803b04c62aa408e8a1d0305008625c804912c2008a005c48103be076c0058020805708540aa80970902077c05c8063074e002402a81b903760704016807905ae29a4019803d0a52150c131806b036e155c2ec85db120e18c42d683bd13ca00ec34684f101390086081848103be018c004805b036209fc0ed85d5023a193c137890f05ae054c1f883a300d6142c2ab895d0d1a15e434e400f800601fc0818155012e12040ef80b900c600241dc805500b60c9c0578207035e01840158037001e00840d8827f0bae04742c4826f00e6024c51a890f0ac6073c1f886bd0aae01aa010c215006e00ac0aa848103be002402a81b90376012c016809305ae162401e85d714f9003e1dc8207006e06bc030802b015e0c9c001807f02aa02e40318097001e0eec02781bb005a09a401183f1032201ac2ab84b90036193c32886530b92071c2cc862d02c602340108052809f06bc030802b02aa12040ef805b0362175c0b6815f121e09a40c88022801f00dc0818009001e012e03181b9037600b416b82690066008c1f8806b0aae12e436d400f835e0184015810302aa12040ef805b036209fc2eb811d02da057c48782d7039e013c0b886b88007055404b848102b602e403183b900aa09e4007830b0bae17742d8816d016601040d78061005608640af8089015e0644011804b04920d8c0014089812e0c2c2ec89070172018c044802681370e9c19e82e308f6268c0f74097801201ea04ac03700bd023e19e8a408107278c035407d84c606e40d940458486011c332806104d201fc0bc806e80770e9c4f9403189662572007c1bf008d002605f83ef001a01e405f83df0012003c4d0807c804f0fc4035400f817e00c40048083001e0194000807100a2023c172803b004e01fc054806e804f1044022804700e601bc01381dc8063020c007803081070fa405f407d817e0d3400783e9006301941a0806100e2018c0288083024a0b94018896e801f02fc1ef80bb001a01e403e8063001e0fc405f400f874e002405f81af00c20d0401d82e500aa01ac298806f08fa26bc4d9809513c2)) (q (ReplayFast.packedGroup 5 0x102004c3df001a1594004400b8022019403c80070a62000c26480af001601bc02c847d14f21904517806680270194008c3e500210026001806b00c601ec0378009008d0046001806d00e9002e1ef80628003000400940078002192a001c02d0003000c1a48003000e01c400b800b00c60064008806100ee009402883b300720b9402b801500f201bc23e801b00ca000405484f707620cd4309807f008e193c2df8591098a13d41aa819d035a01ec0bb802280370fa400c401180de014400380710766006c02b801500f211f400e804707d201940088003002a01e40e0864107e20d54041807a803b0fa4208809900c9006e172801500f201040428029061201bc4d980e7000601041848029002a01e4042803905ca001c03880a1136626bc02386410be6180405e88fb022a06741aa8363085e031c03d8a8500fe2b340354019803a000a00ac015004e0054037800d07be018c003807100f6012400b805105ca00e40908045004500560068328800f000c1aa8006802301940008a2e800f000c1a78007001e0042003c003000e008400783df069e018c035802300a20d54037812100f5001e001800f0032001c00f8014800f000c00d802b001e0064048807f000e0d541ef802100ca01ac03d804700c614d401780af00f217ac259847b039218aa017c00300320f7c007802100d60d5400d8129007e0d3c024841d04920c840898399026611c2015c0030cf60062003c003003219ec0ce8019098a000c00d800f003201fc4ab835507be001c037805900ca01ec03c806100c6026c020401b87d2006600d80188043000c1f883550031006e1aa80028033000c007831a802f0d3c00140118602000a007c3490005002e1a98002800f108c01a897c8007020402e8073009e0b94034804d00fa016c00380210682000c008801700360e9c005802b061200a44d4800f00be015400c8a89033e17cc02980ed05d5006602c8032801701cc027803900d2013403e805b000e00841a0800300160c7c4a9804b07ee10c4187868f13a1003e039804f00d20134003802112d6012c01483090022020402e82e508f601f402d834100ae0eb41d8800f0356180401e85f3038a239a008c073009e01a402680070042002c18e8323005625ac0254007800e01a402640078006001c00886ff00160f6c00d807d00b6000c120802b067a00cc17183a7006e021c04540078016001c1a1804e800b0cf41718004800f002c0018241005601f402d833d0066001c1d383db0035000e005800307de0172001c0430016000c015814500be0064040805d01f600ea00cc0190042002c1ed806907da013400d800b0006) (ReplayFast.packedGroup 0 0x78001001e001c1ef801300160034001806300f600240378005082a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17633 : (runProg 6 (evenMask 217) (s17633,get4 s17633 0) p17633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4149 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h6 h8 h68 h70 h85 h103 h108 h112 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17633 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6909 u6 6) u70 70),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1253 u72 72) u120 120),Z2551,Z3644⟩,⟨⟨(R u65 Z437 65),(R (R Z6984 u6 6) u70 70),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1504,(R u37 Z2716 37),Z4149⟩,⟨Z698,(R Z1788 u39 39),(R u121 Z2982 121),(R Z5412 u120 120)⟩,⟨(R u91 Z973 91),(R u108 Z2159 108),Z3303,(R (R Z6031 u6 6) u70 70)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z6928 u6 6) u70 70),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1344,Z2582,Z3718⟩,⟨⟨Z478,(R (R Z7005 u6 6) u70 70),Z478,Z478⟩,Z1544,Z2807,Z4908⟩,⟨Z728,(R u108 Z1858 108),(R u121 Z3132 121),(R Z5547 u120 120)⟩,⟨Z1033,(R u112 (R u108 Z2267 108) 112),Z3384,(R (R Z6068 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z6946 u6 6) u70 70) u85 85),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z1384 91),Z2645,Z3810⟩,⟨⟨Z560,(R (R Z7028 u6 6) u70 70),Z560,Z560⟩,(R u91 Z1592 91),Z2870,Z5116⟩,⟨Z780,(R u37 Z1913 37),Z3198,(R Z5743 u120 120)⟩,⟨Z1102,(R Z2353 u48 48),Z3447,(R (R Z6098 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u103 Z345 103),(R (R (R Z6967 u6 6) u70 70) u85 85),(R u103 Z345 103),(R u103 Z345 103)⟩,(R u91 Z1429 91),Z2661,Z3833⟩,⟨⟨(R Z665 u69 69),Z7665,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1654,(R u121 Z2939 121),(R Z5218 u120 120)⟩,⟨Z906,(R (R Z2112 u97 97) u109 109),Z3262,(R Z5813 u120 120)⟩,⟨Z1180,(R u112 Z2469 112),Z3574,(R (R Z6892 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6914 u6 6) u70 70),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u57 (R u27 Z1269 27) 57),Z2558,Z3661⟩,⟨⟨(R u65 Z450 65),(R (R Z6990 u6 6) u70 70),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1508,Z2774,Z4429⟩,⟨Z704,(R u4 Z1822 4),(R u121 (R u91 Z3029 91) 121),Z5432⟩,⟨Z989,Z2181,Z3321,(R (R Z6040 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z6933 u6 6) u70 70) u85 85),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1353,Z2586,Z3746⟩,⟨⟨Z484,(R (R Z7010 u6 6) u70 70),Z484,Z484⟩,Z1548,(R Z2827 u39 39),(R Z4987 u120 120)⟩,⟨Z752,(R u37 Z1875 37),Z3158,Z5588⟩,⟨(R Z1041 u68 68),(R u37 Z2281 37),Z3405,(R (R Z6072 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z6951 u6 6) u70 70),(R u4 Z149 4),(R u4 Z149 4)⟩,Z1394,Z2649,Z3816⟩,⟨⟨Z592,(R (R Z7033 u6 6) u70 70),Z592,Z592⟩,Z1621,Z2874,Z5124⟩,⟨(R u112 Z807 112),(R u103 (R u101 Z1988 101) 103),Z3203,Z5750⟩,⟨Z1113,(R u112 Z2371 112),Z3489,(R Z6414 u85 85)⟩⟩,⟨⟨⟨(R u8 (R u4 Z359 4) 8),(R (R Z6971 u6 6) u70 70),(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,Z1456,Z2667,Z3841⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z7737,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1729,(R u57 Z2948 57),(R Z5309 u120 120)⟩,⟨Z913,Z2135,Z3266,(R Z5857 u120 120)⟩,⟨(R Z1196 u85 85),(R u112 (R u108 Z2474 108) 112),Z3604,(R (R Z6897 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z6919 u6 6) u70 70) u85 85),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u121 (R u91 Z1295 91) 121),Z2568,Z3668⟩,⟨⟨Z463,(R (R Z6995 u6 6) u70 70),Z463,Z463⟩,Z1517,Z2778,(R Z4573 u120 120)⟩,⟨Z713,Z1830,Z3052,(R Z5460 u120 120)⟩,⟨(R u4 Z1005 4),(R u112 (R u108 Z2250 108) 112),Z3327,(R (R Z6044 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6937 u6 6) u70 70),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1357,Z2600,Z3754⟩,⟨⟨Z508,(R (R Z7014 u6 6) u70 70),Z508,Z508⟩,Z1552,Z2860,(R Z5053 u120 120)⟩,⟨Z757,(R u37 Z1883 37),Z3172,(R Z5649 u120 120)⟩,⟨Z1065,(R u37 Z2290 37),Z3415,(R (R Z6084 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u4 Z161 4),(R (R Z6957 u6 6) u70 70),(R u4 Z161 4),(R u4 Z161 4)⟩,(R u27 Z1403 27),Z2653,Z3821⟩,⟨⟨(R u108 Z610 108),Z7351,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1635,Z2879,(R Z5144 u120 120)⟩,⟨(R u112 Z822 112),(R u103 (R u101 Z1998 101) 103),Z3208,(R Z5775 u120 120)⟩,⟨Z1139,Z2395,Z3496,(R (R Z6884 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u8 (R u4 Z372 4) 8),(R (R Z6976 u6 6) u70 70),(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,(R Z1494 u85 85),(R Z2694 u120 120),Z3860⟩,⟨Z675,Z1737,(R u57 Z2956 57),Z5376⟩,⟨Z931,(R u108 Z2145 108),Z3273,(R Z5865 u120 120)⟩,⟨Z1228,(R u112 (R u108 Z2480 108) 112),Z3620,(R (R Z6901 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6923 u6 6) u70 70),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1324,Z2574,Z3691⟩,⟨⟨Z471,(R (R Z7000 u6 6) u70 70),Z471,Z471⟩,Z1530,(R (R Z2801 u117 117) u120 120),(R Z4717 u120 120)⟩,⟨(R Z722 u70 70),(R u108 Z1846 108),(R u108 Z3095 108),(R Z5504 u120 120)⟩,⟨Z1022,(R u112 (R u108 Z2261 108) 112),Z3353,(R (R Z6054 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z6942 u6 6) u70 70),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u91 Z1379 91),Z2627,Z3776⟩,⟨⟨(R u27 Z518 27),(R (R Z7024 u6 6) u70 70),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1585 91),Z2864,Z5092⟩,⟨Z765,(R u37 Z1907 37),Z3181,Z5670⟩,⟨Z1095,Z2329,Z3441,(R (R Z6093 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R (R (R Z6962 u6 6) u70 70) u85 85),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,(R u91 Z1423 91),Z2657,Z3825⟩,⟨⟨Z637,Z7506,Z637,Z637⟩,Z1647,(R u121 Z2931 121),(R Z5188 u120 120)⟩,⟨(R u65 Z866 65),(R u8 Z2030 8),Z3240,(R Z5783 u120 120)⟩,⟨Z1152,(R u112 Z2465 112),Z3522,(R (R (R Z6888 u6 6) u70 70) u85 85)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z6980 u6 6) u70 70),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1500,(R Z2699 u120 120),Z3873⟩,⟨Z683,(R Z1762 u97 97),(R u121 Z2977 121),(R Z5404 u120 120)⟩,⟨Z935,(R u108 Z2154 108),Z3282,Z5872⟩,⟨(R Z1249 u120 120),(R u121 Z2529 121),Z3637,(R (R Z6905 u6 6) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6911 u6 6) u70 70),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1254,Z2553,Z3645⟩,⟨⟨(R u65 Z441 65),(R (R Z6986 u6 6) u70 70),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1505,(R u37 Z2719 37),Z4415⟩,⟨Z700,Z1818,(R u57 (R u27 Z3003 27) 57),(R Z5413 u120 120)⟩,⟨(R u91 Z977 91),Z2161,(R Z3312 u120 120),(R (R Z6032 u6 6) u70 70)⟩⟩,⟨⟨⟨Z35,(R (R Z6929 u6 6) u70 70),Z35,Z35⟩,Z1345,Z2583,Z3742⟩,⟨⟨Z480,(R (R Z7006 u6 6) u70 70),Z480,Z480⟩,Z1545,Z2808,Z4939⟩,⟨Z733,(R u108 Z1861 108),(R u121 Z3138 121),Z5550⟩,⟨Z1037,(R u112 (R u108 Z2268 108) 112),Z3386,(R (R Z6069 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),(R (R Z6947 u6 6) u70 70),(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,(R u91 Z1385 91),Z2646,Z3811⟩,⟨⟨Z565,(R (R Z7029 u6 6) u70 70),Z565,Z565⟩,(R u91 Z1597 91),Z2871,Z5117⟩,⟨Z783,(R u103 (R u101 Z1985 101) 103),Z3199,(R Z5747 u120 120)⟩,⟨Z1104,Z2354,Z3449,(R Z6298 u85 85)⟩⟩,⟨⟨⟨(R u103 Z346 103),(R (R (R Z6968 u6 6) u70 70) u85 85),(R u103 Z346 103),(R u103 Z346 103)⟩,Z1447,Z2662,Z3835⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z7674,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2941 121),Z5230⟩,⟨Z907,Z2117,Z3263,(R Z5834 u120 120)⟩,⟨Z1181,(R u112 Z2471 112),Z3593,(R (R Z6893 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6915 u6 6) u70 70),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u57 (R u27 Z1270 27) 57),Z2560,Z3663⟩,⟨⟨Z459,(R (R Z6991 u6 6) u70 70),Z459,Z459⟩,Z1511,Z2775,Z4467⟩,⟨Z707,Z1824,(R u121 (R u91 Z3038 91) 121),(R Z5439 u120 120)⟩,⟨(R u4 Z992 4),Z2188,Z3323,(R (R Z6041 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6934 u6 6) u70 70),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1354,Z2588,Z3747⟩,⟨⟨Z485,(R (R Z7011 u6 6) u70 70),Z485,Z485⟩,Z1549,(R Z2829 u39 39),Z4990⟩,⟨Z753,(R u37 Z1876 37),Z3161,(R Z5594 u120 120)⟩,⟨Z1044,(R u37 Z2284 37),Z3408,(R (R Z6078 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),(R (R Z6953 u6 6) u70 70),(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,(R u27 Z1395 27),Z2650,Z3817⟩,⟨⟨(R u108 Z598 108),(R (R Z7034 u6 6) u70 70),(R u108 Z598 108),(R u108 Z598 108)⟩,Z1622,Z2876,Z5127⟩,⟨(R u112 Z813 112),(R u103 (R u101 Z1995 101) 103),Z3204,Z5751⟩,⟨Z1132,Z2374,Z3491,Z6540⟩⟩,⟨⟨⟨(R u8 (R u4 Z360 4) 8),(R (R Z6972 u6 6) u70 70),(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,Z1470,Z2670,Z3854⟩,⟨⟨Z671,Z7744,Z671,Z671⟩,Z1734,(R u57 Z2949 57),Z5340⟩,⟨Z924,Z2137,Z3268,(R Z5859 u120 120)⟩,⟨(R Z1200 u85 85),(R u112 Z2477 112),Z3613,(R (R Z6898 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6920 u6 6) u70 70),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u121 (R u91 Z1296 91) 121),Z2570,Z3670⟩,⟨⟨Z465,(R (R Z6996 u6 6) u70 70),Z465,Z465⟩,Z1519,Z2779,(R Z4575 u120 120)⟩,⟨Z716,(R u4 Z1831 4),(R Z3073 u44 44),Z5468⟩,⟨(R u4 Z1008 4),(R u112 (R u108 Z2254 108) 112),Z3341,(R (R Z6046 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6938 u6 6) u70 70),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1358,Z2606,Z3756⟩,⟨⟨Z509,(R (R Z7015 u6 6) u70 70),Z509,Z509⟩,(R u27 Z1559 27),Z2861,Z5089⟩,⟨Z758,(R u37 Z1885 37),Z3173,Z5667⟩,⟨Z1066,(R u37 Z2291 37),Z3417,(R (R Z6086 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u4 Z165 4),(R (R (R Z6959 u6 6) u70 70) u85 85),(R u4 Z165 4),(R u4 Z165 4)⟩,(R u27 Z1404 27),Z2654,Z3822⟩,⟨⟨(R Z612 u68 68),Z7371,(R Z612 u68 68),(R Z612 u68 68)⟩,Z1640,Z2882,(R Z5153 u120 120)⟩,⟨(R Z824 u72 72),(R u103 (R u101 Z1999 101) 103),Z3210,Z5776⟩,⟨(R (R Z1145 u70 70) u85 85),(R (R Z2406 u39 39) u48 48),Z3517,(R (R Z6885 u6 6) u70 70)⟩⟩,⟨⟨⟨Z406,(R (R Z6977 u6 6) u70 70),Z406,Z406⟩,(R Z1495 u85 85),(R Z2695 u120 120),Z3861⟩,⟨Z677,(R (R Z1759 u97 97) u102 102),(R u121 Z2973 121),Z5377⟩,⟨Z932,(R u108 Z2147 108),Z3275,(R Z5869 u120 120)⟩,⟨Z1229,(R u112 Z2485 112),Z3632,(R (R Z6902 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6924 u6 6) u70 70),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1325,Z2578,Z3692⟩,⟨⟨Z472,(R (R Z7001 u6 6) u70 70),Z472,Z472⟩,Z1533,(R (R (R Z2802 u102 102) u117 117) u120 120),(R Z4719 u120 120)⟩,⟨(R Z723 u70 70),Z1847,(R u108 Z3098 108),(R Z5505 u120 120)⟩,⟨Z1026,(R u112 (R u108 Z2262 108) 112),Z3357,(R (R Z6058 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6943 u6 6) u70 70),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1380 91),Z2641,Z3786⟩,⟨⟨(R u27 Z522 27),(R (R Z7025 u6 6) u70 70),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u91 Z1586 91),Z2865,(R Z5098 u120 120)⟩,⟨Z775,(R u37 Z1908 37),Z3192,Z5671⟩,⟨Z1096,Z2349,Z3443,(R (R Z6094 u6 6) u70 70)⟩⟩,⟨⟨⟨Z300,(R (R (R Z6963 u6 6) u70 70) u85 85),Z300,Z300⟩,(R u91 Z1424 91),Z2658,Z3826⟩,⟨⟨Z640,Z7523,Z640,Z640⟩,Z1648,(R u121 Z2932 121),(R Z5189 u120 120)⟩,⟨Z883,(R (R Z2032 u39 39) u48 48),Z3251,(R Z5784 u120 120)⟩,⟨Z1161,(R u112 (R u108 Z2466 108) 112),Z3524,(R (R Z6889 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u1 Z424 1),(R (R Z6981 u6 6) u70 70),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1501,(R u37 Z2703 37),Z3875⟩,⟨Z684,(R (R Z1763 u97 97) u102 102),(R u121 Z2978 121),Z5405⟩,⟨(R u27 Z954 27),(R u108 Z2156 108),(R Z3285 u48 48),(R (R Z5879 u6 6) u70 70)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z2537 u97 97) u117 117),Z3639,(R (R Z6906 u6 6) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6912 u6 6) u70 70),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u57 (R u27 Z1258 27) 57),Z2554,Z3649⟩,⟨⟨(R u65 Z443 65),(R (R Z6987 u6 6) u70 70),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1506,(R u37 Z2720 37),Z4419⟩,⟨Z701,Z1819,(R u57 (R u27 Z3014 27) 57),(R Z5414 u120 120)⟩,⟨(R u91 Z980 91),Z2163,Z3317,(R (R Z6034 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z6930 u6 6) u70 70),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1350,Z2584,Z3743⟩,⟨⟨Z481,(R (R Z7007 u6 6) u70 70),Z481,Z481⟩,Z1546,Z2811,Z4951⟩,⟨Z739,(R Z1867 u68 68),(R u121 Z3144 121),(R Z5583 u120 120)⟩,⟨(R Z1038 u68 68),(R u108 Z2273 108),Z3390,(R (R Z6070 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),(R (R Z6949 u6 6) u70 70),(R u8 (R u4 Z147 4) 8),(R u8 (R u4 Z147 4) 8)⟩,(R u91 Z1387 91),Z2647,Z3813⟩,⟨⟨(R u4 Z576 4),(R (R Z7030 u6 6) u70 70),(R u4 Z576 4),(R u4 Z576 4)⟩,(R u91 Z1598 91),Z2872,Z5121⟩,⟨(R u8 Z791 8),(R u103 (R u101 Z1986 101) 103),Z3200,(R Z5748 u120 120)⟩,⟨Z1108,(R Z2355 u48 48),Z3472,Z6314⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R (R (R Z6969 u6 6) u70 70) u85 85),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,Z1449,Z2664,Z3839⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z7683,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2943 121),(R Z5231 u120 120)⟩,⟨Z908,Z2122,Z3264,(R Z5853 u120 120)⟩,⟨Z1182,(R u112 (R u108 Z2472 108) 112),Z3601,(R (R Z6895 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6917 u6 6) u70 70),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u121 (R u91 Z1284 91) 121),Z2561,Z3665⟩,⟨⟨Z460,(R (R Z6992 u6 6) u70 70),Z460,Z460⟩,Z1512,Z2776,Z4551⟩,⟨Z709,(R u4 Z1825 4),(R u121 (R u91 Z3040 91) 121),Z5443⟩,⟨(R u4 Z1001 4),(R Z2193 u44 44),Z3325,(R (R Z6042 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6935 u6 6) u70 70),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1355,Z2591,Z3750⟩,⟨⟨Z506,(R (R Z7012 u6 6) u70 70),Z506,Z506⟩,Z1550,(R Z2830 u39 39),Z4992⟩,⟨Z754,(R u37 Z1877 37),Z3168,(R Z5613 u120 120)⟩,⟨Z1053,(R u37 Z2285 37),Z3410,(R (R Z6080 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),(R (R Z6954 u6 6) u70 70),(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,(R u27 Z1397 27),Z2651,Z3818⟩,⟨⟨Z603,(R (R Z7035 u6 6) u70 70),Z603,Z603⟩,Z1627,Z2877,Z5128⟩,⟨(R u112 Z816 112),(R u103 (R u101 Z1996 101) 103),Z3205,Z5752⟩,⟨Z1134,(R (R Z2380 u102 102) u109 109),Z3493,Z6582⟩⟩,⟨⟨⟨(R u8 (R u4 Z370 4) 8),(R (R Z6973 u6 6) u70 70),(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,Z1476,Z2688,Z3858⟩,⟨⟨Z672,Z7771,Z672,Z672⟩,Z1735,(R u57 Z2950 57),Z5353⟩,⟨Z925,(R Z2140 u44 44),Z3269,(R Z5863 u120 120)⟩,⟨Z1201,(R u112 (R u108 Z2478 108) 112),Z3615,(R (R Z6899 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6921 u6 6) u70 70),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1307,Z2571,Z3689⟩,⟨⟨Z466,(R (R Z6997 u6 6) u70 70),Z466,Z466⟩,Z1526,Z2797,(R Z4713 u120 120)⟩,⟨(R Z719 u70 70),(R u4 Z1834 4),(R Z3076 u44 44),(R Z5499 u120 120)⟩,⟨Z1016,(R u112 (R u108 Z2256 108) 112),Z3351,(R (R (R Z6050 u6 6) u70 70) u85 85)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6940 u6 6) u70 70),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u27 Z1377 27),Z2616,Z3757⟩,⟨⟨Z510,(R (R Z7022 u6 6) u70 70),Z510,Z510⟩,(R u91 Z1580 91),Z2862,Z5090⟩,⟨Z761,(R (R u37 Z1888 37) u39 39),Z3174,(R Z5668 u120 120)⟩,⟨Z1067,(R u37 Z2294 37),Z3418,(R (R Z6088 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R (R Z6960 u6 6) u70 70) u85 85),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u91 Z1421 91),Z2655,Z3823⟩,⟨⟨Z618,Z7372,Z618,Z618⟩,Z1643,Z2885,Z5156⟩,⟨(R u1 Z836 1),(R u103 (R u101 Z2000 101) 103),Z3211,(R Z5779 u120 120)⟩,⟨(R (R Z1146 u70 70) u85 85),(R u112 Z2418 112),Z3519,(R (R Z6886 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z6978 u6 6) u70 70),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1498 u85 85),(R Z2696 u120 120),Z3866⟩,⟨Z678,(R (R Z1760 u97 97) u102 102),(R u121 Z2974 121),Z5379⟩,⟨Z933,Z2150,Z3277,(R Z5870 u120 120)⟩,⟨Z1238,(R u57 Z2490 57),Z3633,(R (R Z6903 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6926 u6 6) u70 70),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1330,Z2579,Z3694⟩,⟨⟨Z475,(R (R Z7003 u6 6) u70 70),Z475,Z475⟩,Z1535,(R (R (R Z2803 u102 102) u117 117) u120 120),Z4727⟩,⟨Z724,(R u108 Z1855 108),Z3100,(R Z5538 u120 120)⟩,⟨Z1028,(R u108 Z2264 108),Z3359,(R (R Z6062 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6944 u6 6) u70 70),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1382 91),Z2642,Z3789⟩,⟨⟨(R u27 Z528 27),(R (R Z7026 u6 6) u70 70),(R u27 Z528 27),(R u27 Z528 27)⟩,(R u91 Z1590 91),Z2867,Z5101⟩,⟨Z777,(R u37 Z1910 37),Z3193,(R Z5704 u120 120)⟩,⟨Z1099,(R Z2350 u48 48),Z3445,(R (R Z6095 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R (R (R Z6965 u6 6) u70 70) u85 85),(R u8 Z308 8),(R u8 Z308 8)⟩,(R u91 Z1427 91),Z2659,Z3828⟩,⟨⟨Z642,Z7540,Z642,Z642⟩,Z1649,(R u121 Z2934 121),Z5190⟩,⟨Z894,(R u57 Z2067 57),Z3258,(R Z5785 u120 120)⟩,⟨Z1163,(R u112 (R u108 Z2467 108) 112),Z3525,(R (R Z6890 u6 6) u70 70)⟩⟩,⟨⟨⟨Z429,(R (R Z6982 u6 6) u70 70),Z429,Z429⟩,Z1502,(R u37 Z2710 37),Z3890⟩,⟨Z687,Z1765,(R u121 Z2979 121),(R Z5408 u120 120)⟩,⟨(R u91 Z967 91),(R u108 Z2157 108),(R Z3288 u48 48),(R (R Z6029 u6 6) u70 70)⟩,⟨(R (R Z1251 u72 72) u120 120),Z2541,Z3641,(R (R Z6907 u6 6) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6913 u6 6) u70 70),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u57 (R u27 Z1267 27) 57),Z2557,Z3651⟩,⟨⟨(R u65 Z447 65),(R (R Z6988 u6 6) u70 70),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1507,Z2753,Z4423⟩,⟨Z703,Z1821,(R u57 (R u27 Z3015 27) 57),Z5431⟩,⟨Z985,Z2170,Z3319,(R (R Z6038 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z6932 u6 6) u70 70),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1352,Z2585,Z3745⟩,⟨⟨Z482,(R (R Z7008 u6 6) u70 70),Z482,Z482⟩,Z1547,Z2813,Z4965⟩,⟨Z751,(R u37 Z1874 37),(R (R Z3155 u109 109) u117 117),Z5587⟩,⟨(R Z1039 u68 68),(R u37 Z2278 37),Z3403,(R (R Z6071 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u8 (R u4 Z148 4) 8),(R (R Z6950 u6 6) u70 70),(R u8 (R u4 Z148 4) 8),(R u8 (R u4 Z148 4) 8)⟩,(R u91 Z1393 91),Z2648,Z3814⟩,⟨⟨(R Z588 u44 44),(R (R Z7032 u6 6) u70 70),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1606,Z2873,(R Z5123 u120 120)⟩,⟨(R Z800 u48 48),(R u103 (R u101 Z1987 101) 103),Z3201,(R Z5749 u120 120)⟩,⟨Z1110,(R u112 Z2367 112),Z3488,Z6342⟩⟩,⟨⟨⟨(R u8 (R u4 Z358 4) 8),(R (R (R Z6970 u6 6) u70 70) u85 85),(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,Z1455,Z2665,Z3840⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z7733,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1712,(R u121 Z2945 121),Z5234⟩,⟨Z909,Z2134,Z3265,Z5854⟩,⟨Z1183,(R u112 (R u108 Z2473 108) 112),Z3602,(R (R Z6896 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6918 u6 6) u70 70),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u121 (R u91 Z1293 91) 121),Z2562,Z3666⟩,⟨⟨Z462,(R (R Z6993 u6 6) u70 70),Z462,Z462⟩,Z1514,Z2777,Z4569⟩,⟨Z710,(R u4 Z1828 4),(R u121 (R u91 Z3041 91) 121),(R Z5450 u120 120)⟩,⟨(R u4 Z1003 4),(R u108 Z2200 108),Z3326,(R (R Z6043 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6936 u6 6) u70 70),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1356,Z2594,Z3752⟩,⟨⟨Z507,(R (R Z7013 u6 6) u70 70),Z507,Z507⟩,Z1551,(R (R Z2854 u117 117) u120 120),(R Z5051 u120 120)⟩,⟨Z755,(R u37 Z1882 37),Z3169,(R Z5621 u120 120)⟩,⟨Z1063,(R u37 Z2287 37),Z3413,(R (R Z6082 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),(R (R Z6955 u6 6) u70 70),(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,(R u27 Z1401 27),Z2652,Z3820⟩,⟨⟨(R u108 Z604 108),(R (R Z7036 u6 6) u70 70),(R u108 Z604 108),(R u108 Z604 108)⟩,Z1632,Z2878,(R Z5134 u120 120)⟩,⟨(R u112 Z819 112),(R u103 (R u101 Z1997 101) 103),Z3207,Z5774⟩,⟨Z1136,Z2382,Z3495,Z6594⟩⟩,⟨⟨⟨(R u8 (R u4 Z371 4) 8),(R (R Z6974 u6 6) u70 70),(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,Z1483,Z2689,Z3859⟩,⟨⟨Z674,Z7813,Z674,Z674⟩,Z1736,(R u57 Z2953 57),(R Z5369 u120 120)⟩,⟨Z930,(R u108 Z2144 108),Z3271,(R Z5864 u120 120)⟩,⟨Z1202,(R u112 (R u108 Z2479 108) 112),Z3616,(R (R Z6900 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6922 u6 6) u70 70),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1318,Z2573,Z3690⟩,⟨⟨Z469,(R (R Z6999 u6 6) u70 70),Z469,Z469⟩,Z1527,(R (R (R Z2800 u102 102) u117 117) u120 120),(R Z4715 u120 120)⟩,⟨(R Z721 u70 70),(R u4 Z1837 4),(R Z3077 u44 44),(R Z5503 u120 120)⟩,⟨Z1019,(R u112 (R u108 Z2260 108) 112),Z3352,(R (R (R Z6052 u6 6) u70 70) u85 85)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z6941 u6 6) u70 70),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u91 Z1378 91),Z2621,Z3763⟩,⟨⟨Z511,(R (R Z7023 u6 6) u70 70),Z511,Z511⟩,(R u91 Z1584 91),Z2863,Z5091⟩,⟨Z764,(R u37 Z1906 37),Z3178,Z5669⟩,⟨Z1068,(R u37 Z2296 37),Z3433,(R (R Z6090 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z6961 u6 6) u70 70) u85 85),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u91 Z1422 91),Z2656,Z3824⟩,⟨⟨Z621,Z7504,Z621,Z621⟩,Z1646,(R u57 Z2929 57),(R Z5187 u120 120)⟩,⟨(R u65 Z859 65),Z2011,Z3219,Z5780⟩,⟨Z1148,(R u112 (R u108 Z2462 108) 112),Z3521,(R (R Z6887 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z6979 u6 6) u70 70),(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1499 u85 85),(R Z2698 u120 120),Z3868⟩,⟨Z681,(R (R Z1761 u97 97) u102 102),(R u121 Z2976 121),Z5403⟩,⟨Z934,Z2152,Z3279,(R Z5871 u120 120)⟩,⟨(R Z1248 u72 72),(R u121 Z2516 121),Z3635,(R (R (R Z6904 u6 6) u70 70) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6927 u6 6) u70 70),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1331,Z2580,Z3713⟩,⟨⟨Z477,(R (R Z7004 u6 6) u70 70),Z477,Z477⟩,Z1539,Z2806,Z4906⟩,⟨Z727,Z1856,Z3105,Z5546⟩,⟨Z1030,(R u112 (R u108 Z2266 108) 112),Z3382,(R (R Z6066 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6945 u6 6) u70 70),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1383 91),Z2644,Z3799⟩,⟨⟨(R u91 Z557 91),(R (R Z7027 u6 6) u70 70),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1591 91),Z2868,Z5115⟩,⟨(R u8 Z779 8),(R u37 Z1911 37),Z3194,(R Z5713 u120 120)⟩,⟨Z1100,(R Z2351 u48 48),Z3446,(R (R Z6096 u6 6) u70 70)⟩⟩,⟨⟨⟨(R Z326 u39 39),(R (R (R Z6966 u6 6) u70 70) u85 85),(R Z326 u39 39),(R Z326 u39 39)⟩,(R u91 Z1428 91),Z2660,Z3830⟩,⟨⟨Z643,Z7663,Z643,Z643⟩,Z1652,(R u121 Z2935 121),Z5192⟩,⟨Z904,(R u57 Z2083 57),Z3260,Z5788⟩,⟨Z1164,(R u112 (R u108 Z2468 108) 112),Z3564,(R (R Z6891 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z6983 u6 6) u70 70),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1503,(R u37 Z2714 37),Z3891⟩,⟨Z690,(R Z1787 u39 39),(R u121 Z2981 121),Z5409⟩,⟨(R u91 Z971 91),(R u108 Z2158 108),(R Z3289 u48 48),(R (R Z6030 u6 6) u70 70)⟩,⟨(R (R Z1252 u72 72) u120 120),Z2547,Z3642,(R (R Z6908 u6 6) u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17633 ok17633)
